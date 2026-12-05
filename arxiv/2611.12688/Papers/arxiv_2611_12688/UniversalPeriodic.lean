module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12688.Defs

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2611_12688.AppendixTheta
import Papers.arxiv_2611_12688.ExactDiscreteSolutions
import Papers.arxiv_2611_12688.ExactSolutions
import Papers.arxiv_2611_12688.HyperterminantKernels
import Papers.arxiv_2611_12688.HyperterminantsAndStokes
import Papers.arxiv_2611_12688.LaplaceTable
import Papers.arxiv_2611_12688.PartialFractions
import Papers.arxiv_2611_12688.ResummationAndErrorBounds
import Papers.arxiv_2611_12688.ThetaIdentities
import Papers.arxiv_2611_12688.ThetaLogDerivAndReciprocal
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Universal $q$-Periodic Functions (§8)

This module formalizes the universal $q$-periodic functions `pUniversalD` and `pUniversalC`
of §8 (`\eqref{Pqd1}`--`\eqref{Pqc0}`) in `arXiv:2611.12688v1` ("Second-Order Linear
$q$-Difference Equations" by Daniel Meikle and Adri Olde Daalhuis):

* $q$-periodicity of `pUniversalD` and `pUniversalC`.
* Representation of `pUniversalD` via `qPeriodicP` (`\eqref{Pqd1}`).
* Integral representations of `pUniversalC` in terms of `pUniversalD` and `qPeriodicP`
  (`\eqref{Pqc0}`).
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Real Topology

/-! ### Common Helpers -/

section Helpers

private lemma q_norm_lt_one_d {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  simpa [Real.norm_of_nonneg hq0.le] using hq1

private lemma q_ne_zero_d {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

private lemma log_q_ne_zero_d {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (Real.log q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.log_neg hq0 hq1).ne

private lemma qHat_pos_d {q : ℝ} (_hq0 : 0 < q) : 0 < qHat q := by
  rw [qHat_def]; exact Real.exp_pos _

private lemma qHat_lt_one_d {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : qHat q < 1 := by
  rw [qHat_def, Real.exp_lt_one_iff]
  exact div_neg_of_pos_of_neg (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)) (Real.log_neg hq0 hq1)

private lemma log_ofReal_pos_mul_d {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) :
    Complex.log ((r : ℂ) * w) = (Real.log r : ℂ) + Complex.log w := by
  have harg : ((r : ℂ) * w).arg = w.arg := Complex.arg_real_mul w hr
  apply Complex.ext
  · simp only [Complex.log_re, Complex.add_re, Complex.ofReal_re, norm_mul,
      Complex.norm_of_nonneg hr.le, Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hw)]
  · simp only [Complex.log_im, Complex.add_im, Complex.ofReal_im, zero_add, harg]

private lemma log_div_of_arg_sub {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (harg : a.arg - b.arg ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.log (a / b) = Complex.log a - Complex.log b := by
  have hdiv : a / b = Complex.exp (Complex.log a - Complex.log b) := by
    rw [Complex.exp_sub, Complex.exp_log ha, Complex.exp_log hb]
  have him : (Complex.log a - Complex.log b).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    simpa [Complex.sub_im, Complex.log_im] using harg
  rw [hdiv, Complex.log_exp him.1 him.2]

lemma ofReal_div_slitPlane_mem {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) : (t : ℂ) / z ∈ Complex.slitPlane := by
  have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero hz)
  rw [Complex.mem_slitPlane_iff]
  rcases Complex.mem_slitPlane_iff.mp hz with h | h
  · left; simpa [Complex.div_re] using div_pos (mul_pos ht h) hns
  · right
    simp only [Complex.div_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, zero_sub]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero ht.ne' h) hns.ne')

private lemma slitPlane_mul_ofReal_pos {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) : (r : ℂ) * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rcases hz with h | h
  · left; simpa using mul_pos hr h
  · right; simpa [hr.ne'] using h

lemma slitPlane_abs_arg_lt_pi_d {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    |w.arg| < Real.pi :=
  abs_lt.mpr ⟨Complex.neg_pi_lt_arg w,
    lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.mem_slitPlane_iff_arg.mp hw).1⟩

private lemma norm_csin_le (x : ℂ) : ‖Complex.sin x‖ ≤ Real.exp |x.im| := by
  rw [Complex.sin, show (Complex.exp (-x * Complex.I) - Complex.exp (x * Complex.I)) *
      Complex.I / 2 = (Complex.exp (-x * Complex.I) - Complex.exp (x * Complex.I)) /
      (-2 * Complex.I) by field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring,
    norm_div, show ‖(-2 : ℂ) * Complex.I‖ = 2 by
      rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]]
  have h1 : ‖Complex.exp (-x * Complex.I)‖ = Real.exp x.im := by
    rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  have h3 : ‖Complex.exp (x * Complex.I)‖ = Real.exp (-x.im) := by
    rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  calc ‖Complex.exp (-x * Complex.I) - Complex.exp (x * Complex.I)‖ / 2
      ≤ (‖Complex.exp (-x * Complex.I)‖ + ‖Complex.exp (x * Complex.I)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (Real.exp |x.im| + Real.exp |x.im|) / 2 := by
        rw [h1, h3]; gcongr; exacts [le_abs_self x.im, neg_le_abs x.im]
    _ = Real.exp |x.im| := by ring

private lemma norm_ccos_le (x : ℂ) : ‖Complex.cos x‖ ≤ Real.exp |x.im| := by
  rw [Complex.cos, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have h1 : ‖Complex.exp (x * Complex.I)‖ = Real.exp (-x.im) := by
    rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  have h3 : ‖Complex.exp (-x * Complex.I)‖ = Real.exp x.im := by
    rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  calc ‖Complex.exp (x * Complex.I) + Complex.exp (-x * Complex.I)‖ / 2
      ≤ (‖Complex.exp (x * Complex.I)‖ + ‖Complex.exp (-x * Complex.I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (Real.exp |x.im| + Real.exp |x.im|) / 2 := by
        rw [h1, h3]; gcongr; exacts [neg_le_abs x.im, le_abs_self x.im]
    _ = Real.exp |x.im| := by ring

private lemma sinh_log_qHat_lb {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    let α : ℝ := 2 * Real.pi ^ 2 / (-Real.log q)
    (1 - Real.exp (-α)) / 2 * Real.exp (((n + 1 : ℕ) : ℝ) * α) ≤
      ‖Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ))‖ := by
  intro α
  have hL : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hα_pos : 0 < α := by positivity
  have hlog_qh : Real.log (qHat q) = -α := by
    rw [qHat_def, Real.log_exp]; dsimp [α]; field_simp [hL.ne']
  rw [show (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)) =
      (((-(((n + 1 : ℕ) : ℝ) * α)) : ℝ) : ℂ) by rw [hlog_qh]; push_cast; ring,
    ← Complex.ofReal_sinh, Complex.norm_real, Real.norm_eq_abs, Real.sinh_eq, abs_div, neg_neg,
    abs_of_neg (sub_neg.mpr (Real.exp_lt_exp.mpr
      (neg_lt_self (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * α)))),
    abs_of_pos two_pos]
  have hexp_inv : Real.exp (-(((n + 1 : ℕ) : ℝ) * α)) ≤
      Real.exp (-α) * Real.exp (((n + 1 : ℕ) : ℝ) * α) := by
    have h1 : α ≤ ((n + 1 : ℕ) : ℝ) * α :=
      le_mul_of_one_le_left hα_pos.le (by exact_mod_cast Nat.succ_pos n)
    calc Real.exp (-(((n + 1 : ℕ) : ℝ) * α))
        ≤ Real.exp (-α + ((n + 1 : ℕ) : ℝ) * α) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-α) * Real.exp (((n + 1 : ℕ) : ℝ) * α) := Real.exp_add _ _
  linarith [hexp_inv]

private lemma sinh_pos_mul_log_qHat_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)) ≠ 0 := by
  have hlog_neg : Real.log (qHat q) < 0 := Real.log_neg (qHat_pos_d hq0) (qHat_lt_one_d hq0 hq1)
  rw [show (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)) =
      ((((n + 1 : ℕ) : ℝ) * Real.log (qHat q) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sinh, Complex.ofReal_ne_zero, Real.sinh_eq]
  refine div_ne_zero (sub_ne_zero.mpr fun h ↦ ?_) two_ne_zero
  have h1 := Real.exp_injective h
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have h2 : ((n + 1 : ℕ) : ℝ) * Real.log (qHat q) < 0 := mul_neg_of_pos_of_neg hpos hlog_neg
  linarith

lemma qThetaFn_differentiableAt_d {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hx0 : x ≠ 0) : DifferentiableAt ℂ (qThetaFn (q : ℂ)) x := by
  have hd := TauCeti.differentiableOn_qTheta (q_norm_lt_one_d hq0 hq1)
  have hneg : DifferentiableOn ℂ (fun t : ℂ ↦ TauCeti.qTheta (q : ℂ) (-t)) {0}ᶜ :=
    hd.comp differentiable_neg.differentiableOn fun t ht ↦ by simpa using ht
  have hmul : DifferentiableOn ℂ
      (fun t : ℂ ↦ TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) * TauCeti.qTheta (q : ℂ) (-t))
      {0}ᶜ :=
    (differentiableOn_const _).mul hneg
  exact (hmul.congr fun t _ ↦ qThetaFn_def (q : ℂ) t).differentiableAt
    (isOpen_compl_singleton.mem_nhds hx0)

lemma qPeriodicP_differentiableOn_slitPlane {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    DifferentiableOn ℂ (qPeriodicP q) Complex.slitPlane := by
  intro w hw
  have hsr : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hwq : w / (Real.sqrt q : ℂ) ∈ Complex.slitPlane := by
    rw [show w / (Real.sqrt q : ℂ) = (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * w by
      push_cast; rw [div_eq_mul_inv, mul_comm]]
    exact slitPlane_mul_ofReal_pos (inv_pos.mpr hsr) hw
  have hd_log : DifferentiableAt ℂ (fun x : ℂ ↦ Complex.log (x / (Real.sqrt q : ℂ))) w :=
    (((hasDerivAt_id w).div_const (Real.sqrt q : ℂ)).clog hwq).differentiableAt
  have hd_E : DifferentiableAt ℂ (qExpKernel q) w := by
    rw [show qExpKernel q = fun x ↦ Complex.exp ((Complex.log (x / (Real.sqrt q : ℂ))) ^ 2 /
        (2 * (Real.log q : ℂ))) by ext x; exact qExpKernel_def q x]
    exact ((hd_log.pow 2).div_const _).cexp
  have hd_θ : DifferentiableAt ℂ (qThetaFn (q : ℂ)) w :=
    qThetaFn_differentiableAt_d hq0 hq1 (Complex.slitPlane_ne_zero hw)
  rw [show qPeriodicP q = fun x ↦ -(Real.log q : ℂ) * (qNormConst q : ℂ) *
      qExpKernel q x * qThetaFn (q : ℂ) x by ext x; exact qPeriodicP_def q x]
  exact (((differentiableAt_const _).mul hd_E).mul hd_θ).differentiableWithinAt

lemma qPeriodicP_ne_zero_of_slitPlane {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) : qPeriodicP q w ≠ 0 := by
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero_d hq0 hq1
  have hc_ne : -(Real.log q : ℂ) * (qNormConst q : ℂ) ≠ 0 := by
    rw [qNormConst_def]
    have hpos : 0 < -2 * Real.pi * Real.log q := by
      have hL := neg_pos.mpr (Real.log_neg hq0 hq1); nlinarith [Real.pi_pos]
    have hdiv : ((1 / Real.sqrt (-2 * Real.pi * Real.log q) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_pos.mpr hpos).ne')
    exact mul_ne_zero (neg_ne_zero.mpr hlogq) hdiv
  have hE_ne : qExpKernel q w ≠ 0 := by rw [qExpKernel_def]; exact Complex.exp_ne_zero _
  rw [qPeriodicP_def]
  exact mul_ne_zero (mul_ne_zero hc_ne hE_ne) (qThetaFn_ne_zero_of_slitPlane hq0 hq1 hw)

lemma mul_logDeriv_qThetaFn_q_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w : ℂ}
    (hw0 : w ≠ 0) (hw : ∀ k : ℤ, w ≠ -((q : ℂ) ^ k)) :
    ((q : ℂ) * w) * deriv (qThetaFn (q : ℂ)) ((q : ℂ) * w) /
        qThetaFn (q : ℂ) ((q : ℂ) * w) =
      w * deriv (qThetaFn (q : ℂ)) w / qThetaFn (q : ℂ) w - 1 := by
  have hqnorm := q_norm_lt_one_d hq0 hq1
  have hq_ne := q_ne_zero_d hq0
  have hqw0 : (q : ℂ) * w ≠ 0 := mul_ne_zero hq_ne hw0
  have hθw : qThetaFn (q : ℂ) w ≠ 0 := qThetaFn_ne_zero hqnorm hw0 hw
  have hev : (fun t : ℂ ↦ qThetaFn (q : ℂ) ((q : ℂ) * t)) =ᶠ[𝓝 w]
      (fun t : ℂ ↦ t⁻¹ * qThetaFn (q : ℂ) t) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hw0] with t ht
    exact qThetaFn_mul_q hqnorm hq_ne ht
  have hd_lhs : HasDerivAt (fun t : ℂ ↦ qThetaFn (q : ℂ) ((q : ℂ) * t))
      (deriv (qThetaFn (q : ℂ)) ((q : ℂ) * w) * (q : ℂ)) w :=
    (qThetaFn_differentiableAt_d hq0 hq1 hqw0).hasDerivAt.comp w
      (by simpa using (hasDerivAt_id w).const_mul (q : ℂ))
  have hd_rhs : HasDerivAt (fun t : ℂ ↦ t⁻¹ * qThetaFn (q : ℂ) t)
      (-(w ^ 2)⁻¹ * qThetaFn (q : ℂ) w + w⁻¹ * deriv (qThetaFn (q : ℂ)) w) w :=
    (hasDerivAt_inv hw0).mul (qThetaFn_differentiableAt_d hq0 hq1 hw0).hasDerivAt
  have hderiv_eq : deriv (qThetaFn (q : ℂ)) ((q : ℂ) * w) * (q : ℂ) =
      -(w ^ 2)⁻¹ * qThetaFn (q : ℂ) w + w⁻¹ * deriv (qThetaFn (q : ℂ)) w :=
    (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  rw [qThetaFn_mul_q hqnorm hq_ne hw0]
  calc ((q : ℂ) * w) * deriv (qThetaFn (q : ℂ)) ((q : ℂ) * w) /
        (w⁻¹ * qThetaFn (q : ℂ) w)
      = w * (deriv (qThetaFn (q : ℂ)) ((q : ℂ) * w) * (q : ℂ)) /
          (w⁻¹ * qThetaFn (q : ℂ) w) := by
          ring
    _ = w * (-(w ^ 2)⁻¹ * qThetaFn (q : ℂ) w + w⁻¹ * deriv (qThetaFn (q : ℂ)) w) /
          (w⁻¹ * qThetaFn (q : ℂ) w) := by rw [hderiv_eq]
    _ = w * deriv (qThetaFn (q : ℂ)) w / qThetaFn (q : ℂ) w - 1 := by
          field_simp [hw0, hθw]; ring

end Helpers

/-! ### Universal $q$-Periodic Functions `pUniversalD` and `pUniversalC` (§8, §1.3) -/

section UniversalPeriodic

/-- $q$-periodicity of `pUniversalD`: for $0 < q < 1$, $\lambda \ne 0$, $z \ne 0$ avoiding
$-q^k$ poles for $\lambda$ and $\lambda/z$, $P_q^{(d)}(qz; \lambda) = P_q^{(d)}(z; \lambda)$. -/
theorem pUniversalD_q_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z lam : ℂ}
    (hlam : lam ≠ 0) (hz : z ≠ 0) (_hlp : ∀ k : ℤ, lam ≠ -((q : ℂ) ^ k))
    (hlzp : ∀ k : ℤ, lam / z ≠ -((q : ℂ) ^ k)) :
    pUniversalD q ((q : ℂ) * z) lam = pUniversalD q z lam := by
  have hq_ne := q_ne_zero_d hq0
  have hlogq := log_q_ne_zero_d hq0 hq1
  have hw0 : lam / ((q : ℂ) * z) ≠ 0 := div_ne_zero hlam (mul_ne_zero hq_ne hz)
  have hwp : ∀ k : ℤ, lam / ((q : ℂ) * z) ≠ -((q : ℂ) ^ k) := fun k hk ↦ by
    apply hlzp (k + 1)
    have hq_eq : (q : ℂ) * (lam / ((q : ℂ) * z)) = lam / z := by field_simp [hq_ne]
    rw [← hq_eq, hk, mul_neg, mul_comm (q : ℂ), zpow_add_one₀ hq_ne]
  have hmul := mul_logDeriv_qThetaFn_q_mul hq0 hq1 hw0 hwp
  have hqw : (q : ℂ) * (lam / ((q : ℂ) * z)) = lam / z := by field_simp [hq_ne]
  rw [hqw] at hmul
  rw [pUniversalD_def, pUniversalD_def, log_ofReal_pos_mul_d hq0 hz]
  have h1 : lam * deriv (qThetaFn (q : ℂ)) (lam / ((q : ℂ) * z)) /
        (((q : ℂ) * z) * qThetaFn (q : ℂ) (lam / ((q : ℂ) * z))) =
      (lam / ((q : ℂ) * z)) * deriv (qThetaFn (q : ℂ)) (lam / ((q : ℂ) * z)) /
        qThetaFn (q : ℂ) (lam / ((q : ℂ) * z)) := by ring
  have h2 : lam * deriv (qThetaFn (q : ℂ)) (lam / z) / (z * qThetaFn (q : ℂ) (lam / z)) =
      (lam / z) * deriv (qThetaFn (q : ℂ)) (lam / z) / qThetaFn (q : ℂ) (lam / z) := by ring
  rw [h1, h2, show (lam / ((q : ℂ) * z)) * deriv (qThetaFn (q : ℂ)) (lam / ((q : ℂ) * z)) /
        qThetaFn (q : ℂ) (lam / ((q : ℂ) * z)) =
      (lam / z) * deriv (qThetaFn (q : ℂ)) (lam / z) / qThetaFn (q : ℂ) (lam / z) + 1 by
    linear_combination -hmul]
  field_simp [hlogq]; ring

/-- $q$-periodicity of `pUniversalC`: for $0 < q < 1$ and $z \ne 0$,
$P_q^{(c)}(qz) = P_q^{(c)}(z)$. -/
theorem pUniversalC_q_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ≠ 0) :
    pUniversalC q ((q : ℂ) * z) = pUniversalC q z := by
  have hlogq := log_q_ne_zero_d hq0 hq1
  rw [pUniversalC_def, pUniversalC_def, log_ofReal_pos_mul_d hq0 hz]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have harg : 2 * Real.pi * (n + 1 : ℂ) *
        (((Real.log q : ℂ) + Complex.log z) / (Real.log q : ℂ)) =
      2 * Real.pi * (n + 1 : ℂ) * (Complex.log z / (Real.log q : ℂ)) +
        ((n + 1 : ℕ) : ℂ) * (2 * Real.pi) := by
    push_cast; field_simp [hlogq]; ring
  rw [harg, Complex.sin_add_nat_mul_two_pi]

lemma deriv_qPeriodicP_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {τ : ℂ}
    (hτ : τ ∈ Complex.slitPlane) :
    τ * deriv (qPeriodicP q) τ / qPeriodicP q τ =
      (-2 * Real.pi / (Real.log q : ℂ)) *
        ∑' n : ℕ,
          Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) *
              (Complex.log τ / (Real.log q : ℂ))) /
            Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)) := by
  have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero_d hq0 hq1
  have hL : 0 < -Real.log q := neg_pos.mpr hlogq_neg
  have hτ0 : τ ≠ 0 := Complex.slitPlane_ne_zero hτ
  have hqh_norm : ‖(qHat q : ℂ)‖ < 1 := by
    rw [Complex.norm_of_nonneg (qHat_pos_d hq0).le]; exact qHat_lt_one_d hq0 hq1
  let α : ℝ := 2 * Real.pi ^ 2 / (-Real.log q)
  have hα_pos : 0 < α := by positivity
  have hc_pos : 0 < (1 - Real.exp (-α)) / 2 :=
    div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα_pos))) two_pos
  let θ : ℝ := (|τ.arg| + Real.pi) / 2
  have hτ_arg : |τ.arg| < θ := by dsimp [θ]; linarith [slitPlane_abs_arg_lt_pi_d hτ]
  have hθ_lt : θ < Real.pi := by dsimp [θ]; linarith [slitPlane_abs_arg_lt_pi_d hτ]
  have hnhds : (Complex.slitPlane ∩ {w : ℂ | |(Complex.log w).im| < θ}) ∈ 𝓝 τ :=
    Filter.inter_mem (Complex.isOpen_slitPlane.mem_nhds hτ)
      ((continuous_abs.continuousAt.comp (Complex.continuous_im.continuousAt.comp
        ((hasDerivAt_id τ).clog hτ).continuousAt)).preimage_mem_nhds
        (isOpen_Iio.mem_nhds (by simpa [Complex.log_im] using hτ_arg)))
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let r : ℝ := min r₁ (‖τ‖ / 2)
  have hr_pos : 0 < r := lt_min hr₁ (half_pos (norm_pos_iff.mpr hτ0))
  have hr_sub : ∀ w ∈ Metric.ball τ r,
      w ∈ Complex.slitPlane ∧ |w.arg| < θ ∧ ‖τ‖ / 2 ≤ ‖w‖ := fun w hw ↦ by
    have hmem := hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hw)
    have hw2 : ‖w - τ‖ < ‖τ‖ / 2 := by
      simpa [Complex.dist_eq] using (Metric.mem_ball.mp hw).trans_le (min_le_right _ _)
    have := norm_sub_norm_le τ w; rw [norm_sub_rev] at this
    exact ⟨hmem.1, by simpa [Complex.log_im] using hmem.2, by linarith⟩
  let f : ℕ → ℂ → ℂ := fun n w ↦
    Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (Complex.log w / (Real.log q : ℂ))) /
      (((n + 1 : ℕ) : ℂ) * Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)))
  let f' : ℕ → ℂ → ℂ := fun n w ↦
    -2 * Real.pi *
      Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (Complex.log w / (Real.log q : ℂ))) /
      (w * (Real.log q : ℂ) * Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)))
  have hf_deriv : ∀ n w, w ∈ Metric.ball τ r → HasDerivAt (f n) (f' n w) w := fun n w hw ↦ by
    obtain ⟨hw_slit, _, _⟩ := hr_sub w hw
    have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw_slit
    have hn_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hd_arg : HasDerivAt
        (fun x : ℂ ↦ 2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (Complex.log x / (Real.log q : ℂ)))
        (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (w⁻¹ / (Real.log q : ℂ))) w := by
      simpa using (((hasDerivAt_id w).clog hw_slit).div_const (Real.log q : ℂ)).const_mul _
    exact (((Complex.hasDerivAt_cos _).comp w hd_arg).div_const _).congr_deriv (by
      dsimp [f']; field_simp [hw0, hlogq, hn_ne, sinh_pos_mul_log_qHat_ne_zero hq0 hq1 n])
  let r₀ : ℝ := Real.exp (-2 * Real.pi * (Real.pi - θ) / (-Real.log q))
  have hr₀_lt : r₀ < 1 := Real.exp_lt_one_iff.mpr <| div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hθ_lt)) hL
  let C_maj : ℝ := 2 * Real.pi / ((‖τ‖ / 2) * (-Real.log q) * ((1 - Real.exp (-α)) / 2))
  let u : ℕ → ℝ := fun n ↦ C_maj * r₀ ^ (n + 1)
  have hu_sum : Summable u :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr₀_lt).comp_injective
      Nat.succ_injective).mul_left C_maj
  have him_bd : ∀ w : ℂ, |w.arg| ≤ θ → ∀ n : ℕ,
      |(2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (Complex.log w / (Real.log q : ℂ))).im| ≤
        2 * Real.pi * ((n + 1 : ℕ) : ℝ) * θ / (-Real.log q) := fun w hwa n ↦ by
    rw [show (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (Complex.log w / (Real.log q : ℂ))) =
        ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) / Real.log q : ℝ) : ℂ) * Complex.log w by
      push_cast; ring, Complex.im_ofReal_mul, Complex.log_im, abs_mul, abs_div, abs_mul, abs_mul,
      abs_two, abs_of_pos Real.pi_pos, abs_of_nonneg (Nat.cast_nonneg (n + 1)),
      abs_of_neg hlogq_neg]
    calc 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (-Real.log q) * |w.arg|
        ≤ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / (-Real.log q) * θ := by gcongr
      _ = _ := by ring
  have hratio : ∀ n : ℕ,
      Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * θ / (-Real.log q)) /
        Real.exp (((n + 1 : ℕ) : ℝ) * α) = r₀ ^ (n + 1) := fun n ↦ by
    rw [← Real.exp_sub, ← Real.exp_nat_mul]; congr 1; dsimp [α, r₀]; ring
  have hf_bd : ∀ n w, w ∈ Metric.ball τ r → ‖f' n w‖ ≤ u n := fun n w hw ↦ by
    obtain ⟨_, hw_arg, hw_norm⟩ := hr_sub w hw
    have hnum : ‖-2 * Real.pi *
        Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (Complex.log w / (Real.log q : ℂ)))‖ ≤
        2 * Real.pi * Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * θ / (-Real.log q)) := by
      rw [norm_mul, show ‖(-2 : ℂ) * Real.pi‖ = 2 * Real.pi by
        rw [show (-2 : ℂ) * Real.pi = ((-2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, neg_mul, abs_neg, abs_mul, abs_two,
          abs_of_pos Real.pi_pos]]
      exact mul_le_mul_of_nonneg_left
        ((norm_csin_le _).trans (Real.exp_le_exp.mpr (him_bd w hw_arg.le n))) (by positivity)
    have hden : (‖τ‖ / 2) * (-Real.log q) *
        ((1 - Real.exp (-α)) / 2 * Real.exp (((n + 1 : ℕ) : ℝ) * α)) ≤
        ‖w * (Real.log q : ℂ) * Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ))‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hlogq_neg]
      exact mul_le_mul (mul_le_mul hw_norm le_rfl hL.le (by positivity))
        (sinh_log_qHat_lb hq0 hq1 n) (by positivity) (by positivity)
    dsimp [f', u]; rw [norm_div]
    refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq ?_
    rw [← hratio n]; dsimp [C_maj]
    field_simp [(half_pos (norm_pos_iff.mpr hτ0)).ne', hL.ne', hc_pos.ne', (Real.exp_pos _).ne']
  have hf_sum0 : Summable fun n : ℕ ↦ f n τ := by
    refine (((summable_geometric_of_lt_one (Real.exp_pos _).le hr₀_lt).comp_injective
      Nat.succ_injective).mul_left ((1 - Real.exp (-α)) / 2)⁻¹).of_norm_bounded fun n ↦ ?_
    have hden : (1 - Real.exp (-α)) / 2 * Real.exp (((n + 1 : ℕ) : ℝ) * α) ≤
        ‖((n + 1 : ℕ) : ℂ) * Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ))‖ := by
      rw [norm_mul, Complex.norm_natCast]
      exact (sinh_log_qHat_lb hq0 hq1 n).trans (le_mul_of_one_le_left (norm_nonneg _)
        (by exact_mod_cast Nat.succ_pos n))
    dsimp [f]; rw [norm_div]
    refine (div_le_div₀ (by positivity) ((norm_ccos_le _).trans (Real.exp_le_exp.mpr
      (him_bd τ hτ_arg.le n))) (by positivity) hden).trans_eq ?_
    rw [← hratio n]; field_simp [hc_pos.ne', (Real.exp_pos _).ne']
  have hderiv_tsum : HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, f n w) (∑' n : ℕ, f' n τ) τ :=
    hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball (convex_ball τ r).isPreconnected
      hf_deriv hf_bd (Metric.mem_ball_self hr_pos) hf_sum0 (Metric.mem_ball_self hr_pos)
  let c₀ : ℂ := TauCeti.qPochhammerInf ((qHat q : ℂ) ^ 2) ((qHat q : ℂ) ^ 2)
  have hq2_lt : ‖(qHat q : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqh_norm two_ne_zero
  have hc₀_ne : c₀ ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2_lt hq2_lt
  have hd_P : HasDerivAt (qPeriodicP q)
      (c₀ * (Complex.exp (∑' n : ℕ, f n τ) * ∑' n : ℕ, f' n τ)) τ :=
    (hderiv_tsum.cexp.const_mul c₀).congr_of_eventuallyEq <| by
      filter_upwards [Metric.ball_mem_nhds τ hr_pos] with w hw
      exact qPeriodicP_eq_qPochhammerInf_mul_exp hq0 hq1 (hr_sub w hw).1
  rw [hd_P.deriv, qPeriodicP_eq_qPochhammerInf_mul_exp hq0 hq1 hτ]
  have hexp_ne : Complex.exp (∑' n : ℕ, f n τ) ≠ 0 := Complex.exp_ne_zero _
  calc τ * (c₀ * (Complex.exp (∑' n : ℕ, f n τ) * ∑' n : ℕ, f' n τ)) /
        (c₀ * Complex.exp (∑' n : ℕ, f n τ))
      = τ * ∑' n : ℕ, f' n τ := by field_simp [hc₀_ne, hexp_ne]
    _ = ∑' n : ℕ, τ * f' n τ := tsum_mul_left.symm
    _ = ∑' n : ℕ, (-2 * Real.pi / (Real.log q : ℂ)) *
          (Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (Complex.log τ / (Real.log q : ℂ))) /
            Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ))) := by
        refine tsum_congr fun n ↦ ?_
        dsimp [f']; field_simp [hτ0, hlogq, sinh_pos_mul_log_qHat_ne_zero hq0 hq1 n]
    _ = _ := tsum_mul_left

private lemma logDeriv_qPeriodicP_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {τ : ℂ}
    (hτ : τ ∈ Complex.slitPlane) :
    τ * deriv (qPeriodicP q) τ / qPeriodicP q τ =
      Complex.log τ / (Real.log q : ℂ) - 1 / 2 +
        τ * deriv (qThetaFn (q : ℂ)) τ / qThetaFn (q : ℂ) τ := by
  have hlogq := log_q_ne_zero_d hq0 hq1
  have hτ0 : τ ≠ 0 := Complex.slitPlane_ne_zero hτ
  have hsr : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hθ_ne : qThetaFn (q : ℂ) τ ≠ 0 := qThetaFn_ne_zero_of_slitPlane hq0 hq1 hτ
  have hE_ne : qExpKernel q τ ≠ 0 := by rw [qExpKernel_def]; exact Complex.exp_ne_zero _
  have hqnc_ne : (qNormConst q : ℂ) ≠ 0 := by
    rw [qNormConst_def]
    have hpos : 0 < -2 * Real.pi * Real.log q := by
      have hL := neg_pos.mpr (Real.log_neg hq0 hq1); nlinarith [Real.pi_pos]
    exact Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_pos.mpr hpos).ne')
  have hc_ne : -(Real.log q : ℂ) * (qNormConst q : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hlogq) hqnc_ne
  have hd_log :
      HasDerivAt (fun w : ℂ ↦ Complex.log (w / (Real.sqrt q : ℂ))) τ⁻¹ τ := by
    have hτq : τ / (Real.sqrt q : ℂ) ∈ Complex.slitPlane := by
      rw [show τ / (Real.sqrt q : ℂ) = (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * τ by
        push_cast; rw [div_eq_mul_inv, mul_comm]]
      exact slitPlane_mul_ofReal_pos (inv_pos.mpr hsr) hτ
    have hd := (HasDerivAt.clog (hasDerivAt_id _) hτq).comp τ
      ((hasDerivAt_id τ).div_const (Real.sqrt q : ℂ))
    convert hd using 1
    · ext x; simp
    · simp only [id_eq]; field_simp [hτ0, Complex.ofReal_ne_zero.mpr hsr.ne']
  have hlog_eq : Complex.log (τ / (Real.sqrt q : ℂ)) =
      Complex.log τ - (Real.log q : ℂ) / 2 := by
    have h1 : Complex.log (τ / (Real.sqrt q : ℂ)) =
        Complex.log τ - Complex.log (Real.sqrt q : ℂ) :=
      log_div_of_arg_sub hτ0 (Complex.ofReal_ne_zero.mpr hsr.ne') (by
        rw [Complex.arg_ofReal_of_nonneg hsr.le, sub_zero]
        have ha := slitPlane_abs_arg_lt_pi_d hτ
        exact ⟨(abs_lt.mp ha).1, (abs_lt.mp ha).2.le⟩)
    rw [h1, ← Complex.ofReal_log hsr.le, Real.log_sqrt hq0.le, Complex.ofReal_div,
      Complex.ofReal_ofNat]
  have hd_exp : HasDerivAt (qExpKernel q)
      (qExpKernel q τ *
        ((Complex.log τ - (Real.log q : ℂ) / 2) / (τ * (Real.log q : ℂ)))) τ := by
    have hd := ((hd_log.pow 2).div_const (2 * (Real.log q : ℂ))).cexp
    convert hd using 1
    · ext w; exact qExpKernel_def q w
    · simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      rw [← qExpKernel_def, hlog_eq]; field_simp [hτ0, hlogq]
  have hd_P : HasDerivAt (qPeriodicP q)
      (-(Real.log q : ℂ) * (qNormConst q : ℂ) *
        ((qExpKernel q τ *
            ((Complex.log τ - (Real.log q : ℂ) / 2) / (τ * (Real.log q : ℂ)))) *
          qThetaFn (q : ℂ) τ +
        qExpKernel q τ * deriv (qThetaFn (q : ℂ)) τ)) τ := by
    have hd := ((hd_exp.mul (qThetaFn_differentiableAt_d hq0 hq1 hτ0).hasDerivAt).const_mul
      (-(Real.log q : ℂ) * (qNormConst q : ℂ)))
    convert hd using 1
    ext w; simp only [Pi.mul_apply, qPeriodicP_def]; ring
  rw [hd_P.deriv, qPeriodicP_def]
  field_simp [hqnc_ne, hc_ne, hE_ne, hθ_ne, hτ0, hlogq]

/-- Alternative representation `\eqref{Pqd1}` of `pUniversalD` on the slit plane when
$\arg\lambda - \arg z \in (-\pi, \pi]$:
$P_q^{(d)}(z; \lambda) = \frac{\lambda \mathcal{P}_q'(\lambda)}{\mathcal{P}_q(\lambda)} -
\frac{\lambda \mathcal{P}_q'(\lambda/z)}{z \mathcal{P}_q(\lambda/z)}$. -/
theorem pUniversalD_eq_qPeriodicP {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z lam : ℂ}
    (hz : z ∈ Complex.slitPlane) (hlam : lam ∈ Complex.slitPlane)
    (hlz : lam / z ∈ Complex.slitPlane)
    (harg : lam.arg - z.arg ∈ Set.Ioc (-Real.pi) Real.pi) :
    pUniversalD q z lam =
      lam * deriv (qPeriodicP q) lam / qPeriodicP q lam -
        lam * deriv (qPeriodicP q) (lam / z) / (z * qPeriodicP q (lam / z)) := by
  have hlogq := log_q_ne_zero_d hq0 hq1
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hlam0 : lam ≠ 0 := Complex.slitPlane_ne_zero hlam
  have h1 := logDeriv_qPeriodicP_eq hq0 hq1 hlam
  have h2 := logDeriv_qPeriodicP_eq hq0 hq1 hlz
  have hlog : Complex.log (lam / z) = Complex.log lam - Complex.log z :=
    log_div_of_arg_sub hlam0 hz0 harg
  rw [show lam * deriv (qPeriodicP q) (lam / z) / (z * qPeriodicP q (lam / z)) =
      (lam / z) * deriv (qPeriodicP q) (lam / z) / qPeriodicP q (lam / z) by ring,
    h1, h2, hlog, pUniversalD_def]
  have h3 : lam * deriv (qThetaFn (q : ℂ)) (lam / z) / (z * qThetaFn (q : ℂ) (lam / z)) =
      (lam / z) * deriv (qThetaFn (q : ℂ)) (lam / z) / qThetaFn (q : ℂ) (lam / z) := by ring
  rw [h3]
  field_simp [hlogq]; ring

/-- Specialization of `\eqref{Pqd1}` for real $\lambda > 0$ and $z \in \mathbb{C} \setminus
(-\infty, 0]$. -/
theorem pUniversalD_ofReal_eq_qPeriodicP {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    pUniversalD q z (lam : ℂ) =
      (lam : ℂ) * deriv (qPeriodicP q) (lam : ℂ) / qPeriodicP q (lam : ℂ) -
        (lam : ℂ) * deriv (qPeriodicP q) ((lam : ℂ) / z) /
          (z * qPeriodicP q ((lam : ℂ) / z)) := by
  have hlam_slit : (lam : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hlam)
  have hlz_slit : (lam : ℂ) / z ∈ Complex.slitPlane := ofReal_div_slitPlane_mem hlam hz
  have harg : (lam : ℂ).arg - z.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hlam.le, zero_sub]
    have ha := abs_lt.mp (slitPlane_abs_arg_lt_pi_d hz)
    exact ⟨by linarith, by linarith⟩
  exact pUniversalD_eq_qPeriodicP hq0 hq1 hz hlam_slit hlz_slit harg

lemma integral_Ioc_q_one_change_var {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (F : ℝ → ℂ) :
    (-1 / (Real.log q : ℂ)) * ∫ t in Set.Ioc q 1, F t / (t : ℂ) =
      ∫ u in Set.Ioc (0 : ℝ) 1, F (q ^ u) := by
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero_d hq0 hq1
  have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  let φ : ℝ → ℝ := fun u ↦ Real.exp (u * Real.log q)
  have hφ_eq : ∀ u : ℝ, φ u = q ^ u := fun u ↦ by
    dsimp [φ]; rw [Real.rpow_def_of_pos hq0, mul_comm]
  have hφ_deriv : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivWithinAt φ (Real.log q * φ u) (Set.Ioc 0 1) u := fun u _ ↦
    ((by simpa [φ, mul_comm] using ((hasDerivAt_id u).mul_const (Real.log q)).exp :
      HasDerivAt φ (Real.log q * φ u) u)).hasDerivWithinAt
  have hφ_inj : Set.InjOn φ (Set.Ioc 0 1) := fun a _ b _ hab ↦
    mul_right_cancel₀ hlogq_neg.ne (Real.exp_injective hab)
  have hφ_img : φ '' Set.Ioc (0 : ℝ) 1 = Set.Ico q 1 := by
    ext τ; simp only [Set.mem_image, Set.mem_Ioc, Set.mem_Ico, φ]
    refine ⟨?_, fun ⟨hqτ, hτ1⟩ ↦ ?_⟩
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [← Real.exp_log hq0]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonpos_right hu1 hlogq_neg.le])
      · rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (mul_neg_of_pos_of_neg hu0 hlogq_neg)
    · have hτ0 : 0 < τ := hq0.trans_le hqτ
      exact ⟨Real.log τ / Real.log q,
        ⟨div_pos_of_neg_of_neg (Real.log_neg hτ0 hτ1) hlogq_neg,
          (div_le_one_of_neg hlogq_neg).mpr (Real.log_le_log hq0 hqτ)⟩,
        by rw [div_mul_cancel₀ _ hlogq_neg.ne, Real.exp_log hτ0]⟩
  rw [integral_Ioc_eq_integral_Ioo.trans integral_Ico_eq_integral_Ioo.symm, ← hφ_img,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hφ_deriv hφ_inj]
  have hcon : ∫ u in Set.Ioc (0 : ℝ) 1, |Real.log q * φ u| • (F (φ u) / (φ u : ℂ)) =
      (-Real.log q : ℂ) * ∫ u in Set.Ioc (0 : ℝ) 1, F (q ^ u) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    have hφ_pos : 0 < φ u := Real.exp_pos _
    have hqu_ne : ((q ^ u : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq0 u).ne'
    rw [abs_mul, abs_of_neg hlogq_neg, abs_of_pos hφ_pos, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_neg, hφ_eq u]
    field_simp [hqu_ne]
  rw [hcon, ← mul_assoc, show (-1 / (Real.log q : ℂ)) * (-Real.log q : ℂ) = 1 by field_simp [hlogq],
    one_mul]

private lemma intervalIntegral_trig_two_pi_int (k : ℤ) :
    ∫ u in (0 : ℝ)..1, Real.sin (2 * Real.pi * (k : ℝ) * u) = 0 ∧
    ∫ u in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * u) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hc : 2 * Real.pi * (k : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
    refine ⟨?_, ?_⟩
    · have hprim : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ -Real.cos (2 * Real.pi * (k : ℝ) * x) /
            (2 * Real.pi * (k : ℝ))) (Real.sin (2 * Real.pi * (k : ℝ) * u)) u := fun u _ ↦ by
        convert ((hasDerivAt_id u).const_mul (2 * Real.pi * (k : ℝ))).cos.neg.div_const
          (2 * Real.pi * (k : ℝ)) using 1
        · ext x; simp [neg_div]
        · simp only [id_eq]; field_simp [hc]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp [show 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) by ring,
        Real.cos_int_mul_two_pi]
    · simp only [hk, ↓reduceIte]
      have hprim : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * x) /
            (2 * Real.pi * (k : ℝ))) (Real.cos (2 * Real.pi * (k : ℝ) * u)) u := fun u _ ↦ by
        convert ((hasDerivAt_id u).const_mul (2 * Real.pi * (k : ℝ))).sin.div_const
          (2 * Real.pi * (k : ℝ)) using 1
        · ext x; simp
        · simp only [id_eq]; field_simp [hc]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [mul_one, mul_zero, Real.sin_zero, zero_div, sub_zero]
      rw [show 2 * Real.pi * (k : ℝ) = 0 + (k : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi]
      simp

private lemma integral_Ioc_zero_one_ofReal (f : ℝ → ℝ) :
    ∫ u in Set.Ioc (0 : ℝ) 1, (f u : ℂ) = ((∫ u in (0 : ℝ)..1, f u : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_ofReal]

private lemma integral_Ioc_zero_one_cos_mul_sin (m n : ℕ) :
    ∫ u in Set.Ioc (0 : ℝ) 1,
      Complex.cos (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (u : ℂ)) *
        Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ)) = 0 := by
  rw [show (fun u : ℝ ↦ Complex.cos (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (u : ℂ)) *
      Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ))) = fun u : ℝ ↦
      ((Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u) *
        Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u) : ℝ) : ℂ) by ext u; push_cast; rfl,
    integral_Ioc_zero_one_ofReal]
  have htrig : ∀ u : ℝ, Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u) *
      Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u) =
      (Real.sin (2 * Real.pi * (((m + n + 2 : ℕ) : ℤ) : ℝ) * u) +
        Real.sin (2 * Real.pi * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * u)) / 2 := fun u ↦ by
    have h1 := Real.sin_add (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u)
      (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u)
    have h2 := Real.sin_sub (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u)
      (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u)
    rw [show 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u + 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u =
        2 * Real.pi * (((m + n + 2 : ℕ) : ℤ) : ℝ) * u by push_cast; ring] at h1
    rw [show 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u - 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u =
        2 * Real.pi * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * u by push_cast; ring] at h2
    linarith
  simp_rw [htrig, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    (intervalIntegral_trig_two_pi_int ((m + n + 2 : ℕ) : ℤ)).1,
    (intervalIntegral_trig_two_pi_int ((n : ℤ) - (m : ℤ))).1]
  norm_num

private lemma integral_Ioc_zero_one_sin_cos_mul (s : Bool) (m n : ℕ) :
    ∫ u in Set.Ioc (0 : ℝ) 1,
      (if s then Complex.sin (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (u : ℂ)) *
          Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ))
        else Complex.cos (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (u : ℂ)) *
          Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ))) =
      if m = n then (1 / 2 : ℂ) else 0 := by
  have htrig : ∀ u : ℝ,
      (if s then Real.sin (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u) *
          Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u)
        else Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u) *
          Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u)) =
      (Real.cos (2 * Real.pi * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * u) +
        (if s then -1 else 1) * Real.cos (2 * Real.pi * (((m + n + 2 : ℕ) : ℤ) : ℝ) * u)) / 2 :=
    fun u ↦ by
    have h1 := Real.cos_sub (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u)
      (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u)
    have h2 := Real.cos_add (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u)
      (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u)
    rw [show 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u - 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u =
        2 * Real.pi * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * u by push_cast; ring] at h1
    rw [show 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u + 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u =
        2 * Real.pi * (((m + n + 2 : ℕ) : ℤ) : ℝ) * u by push_cast; ring] at h2
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] <;> linarith
  have hrew : (fun u : ℝ ↦ if s then Complex.sin (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (u : ℂ)) *
        Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ))
      else Complex.cos (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (u : ℂ)) *
        Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ))) = fun u : ℝ ↦
      ((if s then Real.sin (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u) *
          Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u)
        else Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u) *
          Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u) : ℝ) : ℂ) := by
    ext u; cases s <;> simp
  rw [hrew, integral_Ioc_zero_one_ofReal]
  have hreal : ∫ u in (0 : ℝ)..1, (if s then Real.sin (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u) *
        Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u)
      else Real.cos (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * u) *
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u)) =
      if m = n then (1 / 2 : ℝ) else 0 := by
    simp_rw [htrig, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by cases s <;> fun_prop) _ _),
      intervalIntegral.integral_const_mul,
      (intervalIntegral_trig_two_pi_int ((n : ℤ) - (m : ℤ))).2,
      (intervalIntegral_trig_two_pi_int ((m + n + 2 : ℕ) : ℤ)).2]
    have hiff : ((n : ℤ) - (m : ℤ) = 0) ↔ m = n := by omega
    have hne : ((m + n + 2 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [hiff, hne, ↓reduceIte, mul_zero, add_zero]; split_ifs <;> norm_num
  rw [hreal]; split_ifs <;> simp

private lemma integral_Ioc_zero_one_sin_cos_eq_zero (n : ℕ) :
    ∫ u in Set.Ioc (0 : ℝ) 1,
        Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ)) = 0 ∧
    ∫ u in Set.Ioc (0 : ℝ) 1,
        Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ)) = 0 := by
  have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
  constructor
  · rw [show (fun u : ℝ ↦ Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ))) =
        fun u : ℝ ↦ ((Real.sin (2 * Real.pi * (((n + 1 : ℕ) : ℤ) : ℝ) * u) : ℝ) : ℂ) by
          ext u; push_cast; rfl,
      integral_Ioc_zero_one_ofReal, (intervalIntegral_trig_two_pi_int ((n + 1 : ℕ) : ℤ)).1,
      Complex.ofReal_zero]
  · rw [show (fun u : ℝ ↦ Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ))) =
        fun u : ℝ ↦ ((Real.cos (2 * Real.pi * (((n + 1 : ℕ) : ℤ) : ℝ) * u) : ℝ) : ℂ) by
          ext u; push_cast; rfl,
      integral_Ioc_zero_one_ofReal, (intervalIntegral_trig_two_pi_int ((n + 1 : ℕ) : ℤ)).2]
    simp only [hne, ↓reduceIte, Complex.ofReal_zero]

lemma w_im_lt_alpha {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    2 * Real.pi * |(Complex.log z / (Real.log q : ℂ)).im| < 2 * Real.pi ^ 2 / (-Real.log q) := by
  have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  have hL : 0 < -Real.log q := neg_pos.mpr hlogq_neg
  have him : |(Complex.log z / (Real.log q : ℂ)).im| = |z.arg| / (-Real.log q) := by
    rw [show Complex.log z / (Real.log q : ℂ) = (((Real.log q)⁻¹ : ℝ) : ℂ) * Complex.log z by
        push_cast; rw [div_eq_mul_inv, mul_comm],
      Complex.im_ofReal_mul, Complex.log_im, abs_mul, abs_inv, abs_of_neg hlogq_neg, inv_mul_eq_div]
  rw [him, show 2 * Real.pi * (|z.arg| / (-Real.log q)) =
      2 * Real.pi * |z.arg| / (-Real.log q) by ring]
  exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos, slitPlane_abs_arg_lt_pi_d hz]) hL

lemma qpow_sub_clog_div_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) (u : ℝ) :
    (q : ℂ) ^ ((u : ℂ) - Complex.log z / (Real.log q : ℂ)) = ((q ^ u : ℝ) : ℂ) / z ∧
    Complex.log (((q ^ u : ℝ) : ℂ) / z) / (Real.log q : ℂ) =
      (u : ℂ) - Complex.log z / (Real.log q : ℂ) := by
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero_d hq0 hq1
  have hqu_pos : 0 < q ^ u := Real.rpow_pos_of_pos hq0 u
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  refine ⟨?_, ?_⟩
  · rw [Complex.cpow_def_of_ne_zero (q_ne_zero_d hq0), ← Complex.ofReal_log hq0.le, mul_sub,
      Complex.exp_sub, mul_div_cancel₀ _ hlogq, Complex.exp_log hz0, Real.rpow_def_of_pos hq0,
      Complex.ofReal_exp, Complex.ofReal_mul, mul_comm]
  · have harg : ((q ^ u : ℝ) : ℂ).arg - z.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hqu_pos.le, zero_sub]
      have ha := abs_lt.mp (slitPlane_abs_arg_lt_pi_d hz); exact ⟨by linarith, by linarith⟩
    rw [log_div_of_arg_sub (Complex.ofReal_ne_zero.mpr hqu_pos.ne') hz0 harg,
      ← Complex.ofReal_log hqu_pos.le, Real.log_rpow hq0, Complex.ofReal_mul]
    field_simp [hlogq]

lemma integral_Ioc_zero_one_sin_sub_eq_zero (n : ℕ) (w : ℂ) :
    ∫ u in Set.Ioc (0 : ℝ) 1, Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w)) =
      0 := by
  let ioc : ∀ f : ℝ → ℂ, Continuous f → IntegrableOn f (Set.Ioc 0 1) :=
    fun _ hf ↦ hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsin : ∀ u : ℝ, Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w)) =
      Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ)) *
        Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w) -
      Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ)) *
        Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w) := fun u ↦ by
    rw [show 2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w) =
        2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ) -
          2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w by ring, Complex.sin_sub]
  simp_rw [hsin]
  rw [integral_sub (ioc _ (by fun_prop)) (ioc _ (by fun_prop)),
    integral_mul_const, (integral_Ioc_zero_one_sin_cos_eq_zero n).1, zero_mul, zero_sub,
    integral_mul_const, (integral_Ioc_zero_one_sin_cos_eq_zero n).2, zero_mul, neg_zero]

lemma lintegral_mul_sin_div_sinh_ne_top {q M : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 ≤ M) (f : ℝ → ℂ) (hf : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ‖f u‖ ≤ M) {w : ℂ}
    (hw : 2 * Real.pi * |w.im| < 2 * Real.pi ^ 2 / (-Real.log q)) :
    (∑' n : ℕ, ∫⁻ u in Set.Ioc (0 : ℝ) 1,
      ‖f u * (Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w)) /
        Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)))‖ₑ) ≠ ⊤ := by
  let α : ℝ := 2 * Real.pi ^ 2 / (-Real.log q)
  have hL : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hα_pos : 0 < α := by positivity
  have hc_pos : 0 < (1 - Real.exp (-α)) / 2 :=
    div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα_pos))) two_pos
  let r_n : ℝ := Real.exp (2 * Real.pi * |w.im| - α)
  have hrn_lt : r_n < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hw)
  have hsum_maj : Summable fun n : ℕ ↦ (M / ((1 - Real.exp (-α)) / 2)) * r_n ^ (n + 1) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hrn_lt).comp_injective
      Nat.succ_injective).mul_left _
  have hle : ∀ n : ℕ, ∫⁻ u in Set.Ioc (0 : ℝ) 1,
      ‖f u * (Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w)) /
        Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)))‖ₑ ≤
      ENNReal.ofReal ((M / ((1 - Real.exp (-α)) / 2)) * r_n ^ (n + 1)) := fun n ↦ by
    calc ∫⁻ u in Set.Ioc (0 : ℝ) 1, _
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal ((M / ((1 - Real.exp (-α)) / 2)) * r_n ^ (n + 1)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_
          rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul, norm_div]
          have hsin_le : ‖Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w))‖ ≤
              Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * |w.im|) := by
            refine (norm_csin_le _).trans (Real.exp_le_exp.mpr ?_)
            rw [show (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w)) =
                ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ((u : ℂ) - w) by push_cast; ring,
              Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, zero_sub, abs_mul, abs_neg,
              abs_of_pos (by positivity : 0 < 2 * Real.pi * ((n + 1 : ℕ) : ℝ))]
          refine (mul_le_mul (hf u hu) (div_le_div₀ (by positivity) hsin_le
            (mul_pos hc_pos (Real.exp_pos _)) (sinh_log_qHat_lb hq0 hq1 n))
            (by positivity) hM).trans_eq ?_
          rw [show r_n ^ (n + 1) = Real.exp (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * |w.im|) /
              Real.exp (((n + 1 : ℕ) : ℝ) * α) by
            dsimp [r_n]; rw [← Real.exp_sub, ← Real.exp_nat_mul]; congr 1; ring]
          dsimp [α]; field_simp [hc_pos.ne', (Real.exp_pos _).ne', hL.ne']
      _ = ENNReal.ofReal ((M / ((1 - Real.exp (-α)) / 2)) * r_n ^ (n + 1)) := by
          simp [Real.volume_Ioc]
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_maj]; exact ENNReal.ofReal_ne_top

private lemma pUniversalC_integral_kernel_general {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {z₁ : ℂ} (hz₁ : z₁ ∈ Complex.slitPlane) {w₂ : ℂ}
    (hw₂ : 2 * Real.pi * |w₂.im| < 2 * Real.pi ^ 2 / (-Real.log q)) :
    let w₁ : ℂ := Complex.log z₁ / (Real.log q : ℂ)
    (∫ u in Set.Ioc (0 : ℝ) 1,
      qPeriodicP q ((q : ℂ) ^ ((u : ℂ) - w₁)) *
        ∑' n : ℕ, Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w₂)) /
          Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ))) =
      ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * (qHat q : ℂ) ^ ((n + 1) ^ 2) *
        Complex.sin (2 * Real.pi * (n + 1 : ℂ) * (w₁ - w₂)) /
        Complex.sinh ((n + 1 : ℂ) * (Real.log (qHat q) : ℂ)) := by
  intro w₁
  have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  have hL : 0 < -Real.log q := neg_pos.mpr hlogq_neg
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero_d hq0 hq1
  have hqh_pos : 0 < qHat q := qHat_pos_d hq0
  have him_uw : ∀ u : ℝ, |((((u : ℂ) - w₁) * (Real.log q : ℂ))).im| < Real.pi := fun u ↦ by
    rw [show (((u : ℂ) - w₁) * (Real.log q : ℂ)) = (u : ℂ) * (Real.log q : ℂ) - Complex.log z₁
        by dsimp [w₁]; field_simp [hlogq],
      Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im, mul_zero, zero_sub,
      Complex.log_im, abs_neg]
    exact slitPlane_abs_arg_lt_pi_d hz₁
  have hP_exp : ∀ u : ℝ, qPeriodicP q ((q : ℂ) ^ ((u : ℂ) - w₁)) =
      1 + 2 * ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * (qHat q : ℂ) ^ ((m + 1) ^ 2) *
        Complex.cos (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * ((u : ℂ) - w₁)) := fun u ↦ by
    simpa only [mul_assoc, mul_left_comm] using qPeriodicP_qpow_eq_tsum_cos hq0 hq1 (him_uw u)
  have hP_cont : Continuous (fun u : ℝ ↦ qPeriodicP q ((q : ℂ) ^ ((u : ℂ) - w₁))) := by
    have hpow : ∀ u : ℝ, (q : ℂ) ^ ((u : ℂ) - w₁) = ((q ^ u : ℝ) : ℂ) / z₁ :=
      fun u ↦ (qpow_sub_clog_div_eq hq0 hq1 hz₁ u).1
    refine (qPeriodicP_differentiableOn_slitPlane hq0 hq1).continuousOn.comp_continuous ?_ ?_
    · simp_rw [hpow]
      exact (Complex.continuous_ofReal.comp (Real.continuous_const_rpow hq0.ne')).div_const z₁
    · intro u; rw [hpow]; exact ofReal_div_slitPlane_mem (Real.rpow_pos_of_pos hq0 u) hz₁
  obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ hP_cont.norm.continuousOn
  have hg_lint := lintegral_mul_sin_div_sinh_ne_top hq0 hq1 (norm_nonneg _)
    (fun u ↦ qPeriodicP q ((q : ℂ) ^ ((u : ℂ) - w₁)))
    (fun _ hu ↦ hu₀ (Set.Ioc_subset_Icc_self hu)) hw₂
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun u : ℝ ↦ qPeriodicP q ((q : ℂ) ^ ((u : ℂ) - w₁)) *
        (Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w₂)) /
          Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ))))
      (volume.restrict (Set.Ioc 0 1)) :=
    fun n ↦ (hP_cont.mul (by fun_prop)).aestronglyMeasurable
  rw [show (fun u : ℝ ↦ qPeriodicP q ((q : ℂ) ^ ((u : ℂ) - w₁)) *
      ∑' n : ℕ, Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w₂)) /
        Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ))) =
      fun u : ℝ ↦ ∑' n : ℕ, qPeriodicP q ((q : ℂ) ^ ((u : ℂ) - w₁)) *
        (Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w₂)) /
          Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ))) by
    ext u; rw [tsum_mul_left],
    MeasureTheory.integral_tsum hg_meas hg_lint]
  refine tsum_congr fun n ↦ ?_
  rw [show (fun u : ℝ ↦ qPeriodicP q ((q : ℂ) ^ ((u : ℂ) - w₁)) *
      (Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w₂)) /
        Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)))) =
      fun u : ℝ ↦ (qPeriodicP q ((q : ℂ) ^ ((u : ℂ) - w₁)) *
        Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w₂))) /
        Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)) by ext u; ring,
    integral_div]
  congr 1
  · have hsin_exp : ∀ u : ℝ, Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w₂)) =
        Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ)) *
          Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂) -
        Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ)) *
          Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂) := fun u ↦ by
      rw [show 2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w₂) =
          2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ) -
            2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂ by ring, Complex.sin_sub]
    let h_term : ℕ → ℝ → ℂ := fun m u ↦
      2 * (-1 : ℂ) ^ (m + 1) * (qHat q : ℂ) ^ ((m + 1) ^ 2) *
        (Complex.cos (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (u : ℂ)) *
          Complex.cos (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w₁) +
        Complex.sin (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (u : ℂ)) *
          Complex.sin (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w₁)) *
        (Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ)) *
          Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂) -
        Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ)) *
          Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂))
    have hcs : ∀ u : ℝ, qPeriodicP q ((q : ℂ) ^ ((u : ℂ) - w₁)) *
        Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w₂)) =
        Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w₂)) +
          ∑' m : ℕ, h_term m u := fun u ↦ by
      rw [hP_exp u, add_mul, one_mul, mul_assoc, ← tsum_mul_left, ← tsum_mul_right]
      congr 1; refine tsum_congr fun m ↦ ?_; dsimp [h_term]
      rw [show 2 * Real.pi * ((m + 1 : ℕ) : ℂ) * ((u : ℂ) - w₁) =
          2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (u : ℂ) -
            2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w₁ by ring, Complex.cos_sub,
        ← mul_assoc (2 * (Real.pi : ℂ)) ((n + 1 : ℕ) : ℂ) ((u : ℂ) - w₂), hsin_exp u]; ring
    let C_n : ℝ := 4 * (‖Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂)‖ +
      ‖Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂)‖)
    let r_w : ℝ := Real.exp (-2 * Real.pi * (Real.pi - |z₁.arg|) / (-Real.log q))
    have hrw_lt : r_w < 1 := Real.exp_lt_one_iff.mpr <| div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) Real.pi_pos)
        (sub_pos.mpr (slitPlane_abs_arg_lt_pi_d hz₁))) hL
    have hsum_maj : Summable fun m : ℕ ↦ C_n * r_w ^ (m + 1) :=
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hrw_lt).comp_injective
        Nat.succ_injective).mul_left C_n
    have hh_norm : ∀ (m : ℕ) (u : ℝ), ‖h_term m u‖ ≤ C_n * r_w ^ (m + 1) := fun m u ↦ by
      have him : |(2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w₁).im| =
          2 * Real.pi * ((m + 1 : ℕ) : ℝ) * |z₁.arg| / (-Real.log q) := by
        rw [show 2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w₁ =
            ((2 * Real.pi * ((m + 1 : ℕ) : ℝ) / Real.log q : ℝ) : ℂ) * Complex.log z₁ by
          dsimp [w₁]; push_cast; field_simp [hlogq],
          Complex.im_ofReal_mul, Complex.log_im, abs_mul, abs_div, abs_mul, abs_mul, abs_two,
          abs_of_pos Real.pi_pos, abs_of_nonneg (Nat.cast_nonneg (m + 1)), abs_of_neg hlogq_neg]
        ring
      have htrig_le : ∀ k : ℕ,
          ‖Complex.cos (2 * Real.pi * ((k + 1 : ℕ) : ℂ) * (u : ℂ))‖ ≤ 1 ∧
          ‖Complex.sin (2 * Real.pi * ((k + 1 : ℕ) : ℂ) * (u : ℂ))‖ ≤ 1 := fun k ↦ by
        rw [show 2 * Real.pi * ((k + 1 : ℕ) : ℂ) * (u : ℂ) =
            ((2 * Real.pi * ((k + 1 : ℕ) : ℝ) * u : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        exact ⟨Real.abs_cos_le_one _, Real.abs_sin_le_one _⟩
      have hqh_pow : ‖(qHat q : ℂ) ^ ((m + 1) ^ 2)‖ =
          Real.exp (-2 * Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / (-Real.log q)) := by
        rw [norm_pow, Complex.norm_of_nonneg hqh_pos.le, qHat_def, ← Real.exp_nat_mul]
        congr 1; push_cast; field_simp [hL.ne']
      have hexp_le : Real.exp (-2 * Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / (-Real.log q)) *
          Real.exp (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * |z₁.arg| / (-Real.log q)) ≤
          r_w ^ (m + 1) := by
        rw [← Real.exp_add]; dsimp [r_w]; rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hm1 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        have hnum : -2 * Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 +
            2 * Real.pi * ((m + 1 : ℕ) : ℝ) * |z₁.arg| ≤
            ((m + 1 : ℕ) : ℝ) * (-2 * Real.pi * (Real.pi - |z₁.arg|)) := by
          nlinarith [sq_pos_of_pos Real.pi_pos]
        calc _ = (-2 * Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 +
              2 * Real.pi * ((m + 1 : ℕ) : ℝ) * |z₁.arg|) / (-Real.log q) := by ring
          _ ≤ (((m + 1 : ℕ) : ℝ) * (-2 * Real.pi * (Real.pi - |z₁.arg|))) / (-Real.log q) :=
              div_le_div_of_nonneg_right hnum hL.le
          _ = _ := by ring
      have hsum_trig1 : ‖Complex.cos (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (u : ℂ)) *
            Complex.cos (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w₁) +
          Complex.sin (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (u : ℂ)) *
            Complex.sin (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w₁)‖ ≤
          2 * Real.exp (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * |z₁.arg| / (-Real.log q)) := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
        have h1 : ‖Complex.cos (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (u : ℂ))‖ *
              ‖Complex.cos (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w₁)‖ ≤
            1 * Real.exp (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * |z₁.arg| / (-Real.log q)) := by
          gcongr; exacts [(htrig_le m).1, (norm_ccos_le _).trans_eq (by rw [him])]
        have h2 : ‖Complex.sin (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (u : ℂ))‖ *
              ‖Complex.sin (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w₁)‖ ≤
            1 * Real.exp (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * |z₁.arg| / (-Real.log q)) := by
          gcongr; exacts [(htrig_le m).2, (norm_csin_le _).trans_eq (by rw [him])]
        linarith
      have hsum_trig2 : ‖Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ)) *
            Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂) -
          Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ)) *
            Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂)‖ ≤
          ‖Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂)‖ +
            ‖Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂)‖ := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
        have h1 : ‖Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ))‖ *
              ‖Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂)‖ ≤
            1 * ‖Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂)‖ := by
          gcongr; exact (htrig_le n).2
        have h2 : ‖Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ))‖ *
              ‖Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂)‖ ≤
            1 * ‖Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂)‖ := by
          gcongr; exact (htrig_le n).1
        linarith
      dsimp [h_term]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num, hqh_pow]
      calc 2 * Real.exp (-2 * Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / (-Real.log q)) * ‖_‖ * ‖_‖
          ≤ 2 * Real.exp (-2 * Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / (-Real.log q)) *
              (2 * Real.exp (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * |z₁.arg| / (-Real.log q))) *
              (‖Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂)‖ +
                ‖Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂)‖) := by gcongr
        _ = C_n * (Real.exp (-2 * Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / (-Real.log q)) *
              Real.exp (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * |z₁.arg| / (-Real.log q))) := by
              dsimp [C_n]; ring
        _ ≤ C_n * r_w ^ (m + 1) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hh_lint : (∑' m : ℕ, ∫⁻ u in Set.Ioc (0 : ℝ) 1, ‖h_term m u‖ₑ) ≠ ⊤ := by
      have hle : ∀ m : ℕ, ∫⁻ u in Set.Ioc (0 : ℝ) 1, ‖h_term m u‖ₑ ≤
          ENNReal.ofReal (C_n * r_w ^ (m + 1)) := fun m ↦ by
        calc ∫⁻ u in Set.Ioc (0 : ℝ) 1, ‖h_term m u‖ₑ
            ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (C_n * r_w ^ (m + 1)) := by
              refine setLIntegral_mono' measurableSet_Ioc fun u _ ↦ ?_
              rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
              exact ENNReal.ofReal_le_ofReal (hh_norm m u)
          _ = ENNReal.ofReal (C_n * r_w ^ (m + 1)) := by simp [Real.volume_Ioc]
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_maj]
      exact ENNReal.ofReal_ne_top
    let ioc : ∀ f : ℝ → ℂ, Continuous f → IntegrableOn f (Set.Ioc 0 1) :=
      fun _ hf ↦ hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    simp_rw [hcs]
    rw [integral_add (ioc _ (by fun_prop))
        (ioc _ (continuous_tsum (fun m ↦ by fun_prop) hsum_maj hh_norm)),
      integral_Ioc_zero_one_sin_sub_eq_zero n w₂, zero_add,
      MeasureTheory.integral_tsum
        (fun m ↦ (Continuous.aestronglyMeasurable (by fun_prop))) hh_lint]
    have hterm_eval : ∀ m : ℕ, ∫ u in Set.Ioc (0 : ℝ) 1, h_term m u =
        if m = n then
          (-1 : ℂ) ^ (n + 1) * (qHat q : ℂ) ^ ((n + 1) ^ 2) *
            Complex.sin (2 * Real.pi * (n + 1 : ℂ) * (w₁ - w₂))
        else 0 := fun m ↦ by
      let c₀ : ℂ := 2 * (-1 : ℂ) ^ (m + 1) * (qHat q : ℂ) ^ ((m + 1) ^ 2)
      let cw₁ : ℂ := Complex.cos (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w₁)
      let sw₁ : ℂ := Complex.sin (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w₁)
      let cw₂ : ℂ := Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂)
      let sw₂ : ℂ := Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂)
      have hrew : (fun u : ℝ ↦ h_term m u) = fun u : ℝ ↦
          ((c₀ * cw₁ * cw₂) * (Complex.cos (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (u : ℂ)) *
              Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ))) -
            (c₀ * cw₁ * sw₂) * (Complex.cos (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (u : ℂ)) *
              Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ)))) +
          ((c₀ * sw₁ * cw₂) * (Complex.sin (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (u : ℂ)) *
              Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ))) -
            (c₀ * sw₁ * sw₂) * (Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ)) *
              Complex.sin (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (u : ℂ)))) := by
        ext u; dsimp [h_term, c₀, cw₁, sw₁, cw₂, sw₂]; ring
      have hcc := integral_Ioc_zero_one_sin_cos_mul false m n
      have hss := integral_Ioc_zero_one_sin_cos_mul true m n
      simp only [Bool.false_eq_true, ↓reduceIte] at hcc hss
      rw [hrew, integral_add (ioc _ (by fun_prop)) (ioc _ (by fun_prop)),
        integral_sub (ioc _ (by fun_prop)) (ioc _ (by fun_prop)),
        integral_sub (ioc _ (by fun_prop)) (ioc _ (by fun_prop)),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_Ioc_zero_one_cos_mul_sin m n, hcc, hss,
        integral_Ioc_zero_one_cos_mul_sin n m]
      split_ifs with hmn
      · have hsin_sub : sw₁ * cw₂ - cw₁ * sw₂ =
            Complex.sin (2 * Real.pi * (n + 1 : ℂ) * (w₁ - w₂)) := by
          dsimp [cw₁, sw₁, cw₂, sw₂]
          rw [hmn, show 2 * Real.pi * (n + 1 : ℂ) * (w₁ - w₂) =
              2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₁ -
                2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w₂ by push_cast; ring, Complex.sin_sub]
        dsimp [c₀]; rw [hmn, ← hsin_sub]; ring
      · simp
    simp_rw [hterm_eval]; simp
  · push_cast; rfl

/-- Integral representations `\eqref{Pqc0}` of `pUniversalC`: for $0 < q < 1$ and
$z \in \mathbb{C} \setminus (-\infty, 0]$,
$$P_q^{(c)}(z) = -\frac{1}{\ln q} \int_q^1 \mathcal{P}_q(t/z) P_q^{(d)}(z; t) \frac{dt}{t}
= \frac{1}{z \ln q} \int_q^1
  \frac{\mathcal{P}_q(t) \mathcal{P}_q'(t/z)}{\mathcal{P}_q(t/z)}\, dt.$$ -/
theorem pUniversalC_eq_integral_pUniversalD {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    pUniversalC q z =
      (-1 / (Real.log q : ℂ)) *
        ∫ t in Set.Ioc q 1,
          qPeriodicP q ((t : ℂ) / z) * pUniversalD q z (t : ℂ) / (t : ℂ) ∧
    pUniversalC q z =
      (1 / (z * (Real.log q : ℂ))) *
        ∫ t in Set.Ioc q 1,
          qPeriodicP q (t : ℂ) * deriv (qPeriodicP q) ((t : ℂ) / z) /
            qPeriodicP q ((t : ℂ) / z) := by
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero_d hq0 hq1
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  let w : ℂ := Complex.log z / (Real.log q : ℂ)
  have hw_im : 2 * Real.pi * |w.im| < 2 * Real.pi ^ 2 / (-Real.log q) := w_im_lt_alpha hq0 hq1 hz
  have hsecond : pUniversalC q z =
      (1 / (z * (Real.log q : ℂ))) *
        ∫ t in Set.Ioc q 1,
          qPeriodicP q (t : ℂ) * deriv (qPeriodicP q) ((t : ℂ) / z) /
            qPeriodicP q ((t : ℂ) / z) := by
    have hcon : ∫ t in Set.Ioc q 1,
        (qPeriodicP q (t : ℂ) *
          (((t : ℂ) / z) * deriv (qPeriodicP q) ((t : ℂ) / z) /
            qPeriodicP q ((t : ℂ) / z))) / (t : ℂ) =
        z⁻¹ * ∫ t in Set.Ioc q 1,
          qPeriodicP q (t : ℂ) * deriv (qPeriodicP q) ((t : ℂ) / z) /
            qPeriodicP q ((t : ℂ) / z) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      field_simp [Complex.ofReal_ne_zero.mpr (hq0.trans ht.1).ne', hz0]
    rw [show (1 / (z * (Real.log q : ℂ))) *
        ∫ t in Set.Ioc q 1, qPeriodicP q (t : ℂ) * deriv (qPeriodicP q) ((t : ℂ) / z) /
          qPeriodicP q ((t : ℂ) / z) =
        -((-1 / (Real.log q : ℂ)) * ∫ t in Set.Ioc q 1,
          (qPeriodicP q (t : ℂ) *
            (((t : ℂ) / z) * deriv (qPeriodicP q) ((t : ℂ) / z) /
              qPeriodicP q ((t : ℂ) / z))) / (t : ℂ)) by
        rw [hcon, ← mul_assoc, ← neg_mul]; congr 1; field_simp [hz0, hlogq],
      integral_Ioc_q_one_change_var hq0 hq1]
    have hcon_u : ∫ u in Set.Ioc (0 : ℝ) 1,
        qPeriodicP q ((q ^ u : ℝ) : ℂ) *
          ((((q ^ u : ℝ) : ℂ) / z) * deriv (qPeriodicP q) (((q ^ u : ℝ) : ℂ) / z) /
            qPeriodicP q (((q ^ u : ℝ) : ℂ) / z)) =
        (-2 * Real.pi / (Real.log q : ℂ)) *
          ∫ u in Set.Ioc (0 : ℝ) 1, qPeriodicP q ((q : ℂ) ^ ((u : ℂ) - 0)) *
            ∑' n : ℕ, Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((u : ℂ) - w)) /
              Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      have hqu_pos : 0 < q ^ u := Real.rpow_pos_of_pos hq0 u
      rw [deriv_qPeriodicP_div hq0 hq1 (ofReal_div_slitPlane_mem hqu_pos hz),
        (qpow_sub_clog_div_eq hq0 hq1 hz u).2]
      have hpow_u : (q : ℂ) ^ ((u : ℂ) - 0) = ((q ^ u : ℝ) : ℂ) := by
        simpa using
          (qpow_sub_clog_div_eq hq0 hq1 (Or.inl zero_lt_one : (1 : ℂ) ∈ Complex.slitPlane) u).1
      rw [hpow_u]; ring
    have hker := pUniversalC_integral_kernel_general hq0 hq1
      (Or.inl zero_lt_one : (1 : ℂ) ∈ Complex.slitPlane) hw_im
    simp only [Complex.log_one, zero_div, zero_sub] at hker
    rw [hcon_u, hker, pUniversalC_def, ← mul_neg, ← tsum_neg]
    dsimp only [w]; congr 1; refine tsum_congr fun n ↦ ?_; rw [mul_neg, Complex.sin_neg]; ring
  refine ⟨?_, hsecond⟩
  have hP_diffOn := qPeriodicP_differentiableOn_slitPlane hq0 hq1
  have hcont1 := hP_diffOn.continuousOn
  have hcont2 := (hP_diffOn.deriv Complex.isOpen_slitPlane).continuousOn
  have hcon_d : (fun t : ℝ ↦ qPeriodicP q ((t : ℂ) / z) * pUniversalD q z (t : ℂ) / (t : ℂ)) =ᶠ[
      ae (volume.restrict (Set.Ioc q 1))]
      fun t : ℝ ↦ qPeriodicP q ((t : ℂ) / z) * deriv (qPeriodicP q) (t : ℂ) /
          qPeriodicP q (t : ℂ) - deriv (qPeriodicP q) ((t : ℂ) / z) / z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_pos : 0 < t := hq0.trans ht.1
    rw [pUniversalD_ofReal_eq_qPeriodicP hq0 hq1 ht_pos hz]
    field_simp [Complex.ofReal_ne_zero.mpr ht_pos.ne', hz0,
      qPeriodicP_ne_zero_of_slitPlane hq0 hq1 (ofReal_div_slitPlane_mem ht_pos hz)]
  have h_deriv_tz : ∫ t in Set.Ioc q 1, deriv (qPeriodicP q) ((t : ℂ) / z) / z = 0 := by
    have hdiff_on : ∀ t ∈ Set.uIcc q 1,
        HasDerivAt (fun x : ℝ ↦ qPeriodicP q ((x : ℂ) / z))
          (deriv (qPeriodicP q) ((t : ℂ) / z) / z) t := fun t ht ↦ by
      have ht_pos : 0 < t := by rw [Set.uIcc_of_le hq1.le] at ht; exact hq0.trans_le ht.1
      have hcomp := (hP_diffOn.differentiableAt (Complex.isOpen_slitPlane.mem_nhds
        (ofReal_div_slitPlane_mem ht_pos hz))).hasDerivAt.comp t
          (by simpa [← div_eq_mul_inv] using (Complex.ofRealCLM.hasDerivAt (x := t)).div_const z)
      exact hcomp.congr_deriv (by ring)
    have hcont_d : ContinuousOn (fun t : ℝ ↦ deriv (qPeriodicP q) ((t : ℂ) / z) / z)
        (Set.Icc q 1) :=
      (hcont2.comp (Complex.continuous_ofReal.div_const z).continuousOn
        fun t (ht : t ∈ Set.Icc q 1) ↦ ofReal_div_slitPlane_mem (hq0.trans_le ht.1) hz).div_const z
    rw [← intervalIntegral.integral_of_le hq1.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff_on
        (hcont_d.intervalIntegrable_of_Icc hq1.le)]
    have hper : qPeriodicP q ((q : ℂ) / z) = qPeriodicP q ((1 : ℂ) / z) := by
      rw [show (q : ℂ) / z = (q : ℂ) ^ (1 : ℤ) * ((1 : ℂ) / z) by rw [zpow_one]; ring,
        qPeriodicP_qpow_mul hq0 hq1 1 (one_div_ne_zero hz0)]
    rw [Complex.ofReal_one, hper, sub_self]
  have hint_P1 : IntegrableOn (fun t : ℝ ↦ qPeriodicP q ((t : ℂ) / z) *
      deriv (qPeriodicP q) (t : ℂ) / qPeriodicP q (t : ℂ)) (Set.Ioc q 1) :=
    (((hcont1.comp (Complex.continuous_ofReal.div_const z).continuousOn
      fun t (ht : t ∈ Set.Icc q 1) ↦ ofReal_div_slitPlane_mem (hq0.trans_le ht.1) hz).mul
      (hcont2.comp Complex.continuous_ofReal.continuousOn fun t (ht : t ∈ Set.Icc q 1) ↦
        Or.inl (by simpa using hq0.trans_le ht.1))).div
      (hcont1.comp Complex.continuous_ofReal.continuousOn fun t (ht : t ∈ Set.Icc q 1) ↦
        Or.inl (by simpa using hq0.trans_le ht.1)) fun t (ht : t ∈ Set.Icc q 1) ↦
      qPeriodicP_ne_zero_of_slitPlane hq0 hq1 (Or.inl (by simpa using hq0.trans_le ht.1))
        ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_P2 : IntegrableOn (fun t : ℝ ↦ deriv (qPeriodicP q) ((t : ℂ) / z) / z)
      (Set.Ioc q 1) :=
    ((hcont2.comp (Complex.continuous_ofReal.div_const z).continuousOn
      fun t (ht : t ∈ Set.Icc q 1) ↦
        ofReal_div_slitPlane_mem (hq0.trans_le ht.1) hz).div_const z
        ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [integral_congr_ae hcon_d, integral_sub hint_P1 hint_P2, h_deriv_tz, sub_zero,
    show (-1 / (Real.log q : ℂ)) * ∫ t in Set.Ioc q 1, qPeriodicP q ((t : ℂ) / z) *
        deriv (qPeriodicP q) (t : ℂ) / qPeriodicP q (t : ℂ) =
      (-1 / (Real.log q : ℂ)) * ∫ t in Set.Ioc q 1, (qPeriodicP q ((t : ℂ) / z) *
        ((t : ℂ) * deriv (qPeriodicP q) (t : ℂ) / qPeriodicP q (t : ℂ))) / (t : ℂ) by
      congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      field_simp [Complex.ofReal_ne_zero.mpr (hq0.trans ht.1).ne'],
    integral_Ioc_q_one_change_var hq0 hq1]
  have hcon_u : ∫ u in Set.Ioc (0 : ℝ) 1,
      qPeriodicP q (((q ^ u : ℝ) : ℂ) / z) *
        (((q ^ u : ℝ) : ℂ) * deriv (qPeriodicP q) ((q ^ u : ℝ) : ℂ) /
          qPeriodicP q ((q ^ u : ℝ) : ℂ)) =
      (-2 * Real.pi / (Real.log q : ℂ)) *
        ∫ u in Set.Ioc (0 : ℝ) 1, qPeriodicP q ((q : ℂ) ^ ((u : ℂ) - w)) *
          ∑' n : ℕ, Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (u : ℂ)) /
            Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    have hqu_pos : 0 < q ^ u := Real.rpow_pos_of_pos hq0 u
    rw [deriv_qPeriodicP_div hq0 hq1 (Or.inl (by simpa using hqu_pos)),
      (qpow_sub_clog_div_eq hq0 hq1 hz u).1]
    have hlog_u : Complex.log ((q ^ u : ℝ) : ℂ) / (Real.log q : ℂ) = (u : ℂ) := by
      rw [← Complex.ofReal_log hqu_pos.le, Real.log_rpow hq0, Complex.ofReal_mul]
      field_simp [hlogq]
    simp_rw [hlog_u]; ring
  have hL : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hker := pUniversalC_integral_kernel_general hq0 hq1 hz
    (by simp only [Complex.zero_im, abs_zero, mul_zero]; positivity :
      2 * Real.pi * |(0 : ℂ).im| < 2 * Real.pi ^ 2 / (-Real.log q))
  simp only [sub_zero] at hker; dsimp only [w] at hcon_u; rw [hcon_u, hker, pUniversalC_def]

end UniversalPeriodic

end Papers.arxiv_2611_12688
