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

public import Papers.arxiv_2611_12688.AppendixTheta
public import Papers.arxiv_2611_12688.ResummationAndErrorBounds

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Kernel Bounds and Ray-Rotation Integral Helpers for $q$-Hyperterminants

Auxiliary kernel estimates, slit-plane holomorphicity, integrability, and Cauchy ray-rotation
identities for $\kappa_E$ and $\kappa_\theta$ in `arXiv:2611.12688v1`, factored out to keep
`HyperterminantsAndStokes.lean` modular.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Real Topology

/-! ### Helper Bounds and Integral Representations for $\kappa_E$, $\kappa_\theta$, $v_{n,e}$ -/

section KernelAndRayHelpers

/-- Integer division identity for $n(n - (2k+1))/2$. -/
lemma int_mul_sub_odd_div_two (n k : ℤ) :
    n * (n - (2 * k + 1)) / 2 = n * (n - 1) / 2 - k * n := by
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  have h1 : n * (n - 1) / 2 = m := by omega
  have h2 : n * (n - (2 * k + 1)) = 2 * (m - k * n) := by linarith
  omega

private lemma qNormConst_pos' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < qNormConst q := by
  rw [qNormConst_def]
  have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (by nlinarith [Real.pi_pos]))

private lemma qHat_pos' {q : ℝ} (_hq0 : 0 < q) : 0 < qHat q := by
  rw [qHat_def]; exact Real.exp_pos _

private lemma qHat_lt_one' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : qHat q < 1 := by
  rw [qHat_def, Real.exp_lt_one_iff]
  exact div_neg_of_pos_of_neg (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)) (Real.log_neg hq0 hq1)

private lemma log_ofReal_div_sqrt_q {q t : ℝ} (hq0 : 0 < q) (ht : 0 < t) :
    Complex.log ((t : ℂ) / (Real.sqrt q : ℂ)) = (Real.log (t / Real.sqrt q) : ℂ) := by
  have hsr : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  rw [← Complex.ofReal_div, Complex.ofReal_log (div_pos ht hsr).le]

private lemma kappaE_ofReal_pos_eq {q t : ℝ} (hq0 : 0 < q) (_hq1 : q < 1) (ht : 0 < t) :
    kappaE q (t : ℂ) =
      ((qNormConst q * Real.exp ((Real.log (t / Real.sqrt q)) ^ 2 / (2 * Real.log q)) : ℝ) :
        ℂ) := by
  rw [kappaE_def, qExpKernel_def, log_ofReal_div_sqrt_q hq0 ht]
  push_cast; rfl

/-- On $(0, \infty)$, $\kappa_E$ is real and non-negative. -/
lemma kappaE_ofReal_pos_re_nonneg {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    0 ≤ (kappaE q (t : ℂ)).re ∧ (kappaE q (t : ℂ)).im = 0 := by
  rw [kappaE_ofReal_pos_eq hq0 hq1 ht, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_nonneg (qNormConst_pos' hq0 hq1).le (Real.exp_pos _).le, rfl⟩

private lemma hasProd_ofReal_tprod {f : ℕ → ℝ} (hf : Multipliable f) :
    (∏' n : ℕ, (f n : ℂ)) = ((∏' n : ℕ, f n : ℝ) : ℂ) :=
  (hf.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq

private lemma qThetaFn_ofReal_pos_eq {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ qThetaFn (q : ℂ) (t : ℂ) = (r : ℂ) := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hqnorm_r : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hm1 : Multipliable fun n : ℕ ↦ 1 + q ^ (n + 1) * t := by
    refine multipliable_one_add_of_summable ?_
    have hs : Summable fun n : ℕ ↦ q ^ (n + 1) * t :=
      ((summable_geometric_of_lt_one hq0.le hq1).comp_injective Nat.succ_injective).mul_right t
    exact hs.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm
  have hm2 : Multipliable fun n : ℕ ↦ 1 + q ^ (n + 1) / t := by
    refine multipliable_one_add_of_summable ?_
    have hs : Summable fun n : ℕ ↦ q ^ (n + 1) / t :=
      ((summable_geometric_of_lt_one hq0.le hq1).comp_injective Nat.succ_injective).div_const t
    exact hs.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm
  have hp1 : 0 < ∏' n : ℕ, (1 + q ^ (n + 1) * t) := by
    have hge : 1 ≤ ∏' n : ℕ, (1 + q ^ (n + 1) * t) := by
      refine ge_of_tendsto hm1.hasProd.tendsto_prod_nat (Eventually.of_forall fun N ↦ ?_)
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.prod_range_succ]
        exact one_le_mul_of_one_le_of_one_le ih (by linarith [mul_pos (pow_pos hq0 (N + 1)) ht])
    linarith
  have hp2 : 0 < ∏' n : ℕ, (1 + q ^ (n + 1) / t) := by
    have hge : 1 ≤ ∏' n : ℕ, (1 + q ^ (n + 1) / t) := by
      refine ge_of_tendsto hm2.hasProd.tendsto_prod_nat (Eventually.of_forall fun N ↦ ?_)
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.prod_range_succ]
        exact one_le_mul_of_one_le_of_one_le ih (by linarith [div_pos (pow_pos hq0 (N + 1)) ht])
    linarith
  have hpi_pos : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_self_pos hq0.le hq1
  have hpi_c : TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) =
      ((TauCeti.qPochhammerInf q q : ℝ) : ℂ) := by
    have hm_q : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) * q :=
      TauCeti.multipliable_one_sub_pow_mul hqnorm_r q
    rw [TauCeti.qPochhammerInf_def, TauCeti.qPochhammerInf_def, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one, ← hasProd_ofReal_tprod hm_q]
    push_cast; rfl
  have hc1 : (∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * -(t : ℂ))) =
      ((∏' n : ℕ, (1 + q ^ (n + 1) * t) : ℝ) : ℂ) := by
    rw [← hasProd_ofReal_tprod hm1]
    refine tprod_congr fun n ↦ ?_; push_cast; ring
  have hc2 : (∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * (-(t : ℂ))⁻¹)) =
      ((∏' n : ℕ, (1 + q ^ (n + 1) / t) : ℝ) : ℂ) := by
    rw [← hasProd_ofReal_tprod hm2]
    refine tprod_congr fun n ↦ ?_; push_cast; ring
  refine ⟨TauCeti.qPochhammerInf q q * ((1 + t) * (∏' n : ℕ, (1 + q ^ (n + 1) * t)) *
      (∏' n : ℕ, (1 + q ^ (n + 1) / t))), by positivity, ?_⟩
  rw [qThetaFn_def, TauCeti.qTheta_eq_mul_tprod_mul_tprod hqnorm (-(t : ℂ)), hpi_c, hc1, hc2]
  push_cast; ring

/-- On $(0, \infty)$, $\kappa_\theta$ is real and non-negative. -/
lemma kappaTheta_ofReal_pos_re_nonneg {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    0 ≤ (kappaTheta q (t : ℂ)).re ∧ (kappaTheta q (t : ℂ)).im = 0 := by
  obtain ⟨r, hr_pos, hr_eq⟩ := qThetaFn_ofReal_pos_eq hq0 hq1 ht
  have hlog : 0 < -1 / Real.log q := div_pos_of_neg_of_neg (by norm_num) (Real.log_neg hq0 hq1)
  have hval : kappaTheta q (t : ℂ) = (((-1 / Real.log q) / r : ℝ) : ℂ) := by
    rw [kappaTheta_def, hr_eq]; push_cast; rfl
  rw [hval, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨(div_pos hlog hr_pos).le, rfl⟩

/-- Modulus of $\kappa_E(t e^{i\alpha})$ for $t > 0$ and $|\alpha| < \pi$. -/
lemma norm_kappaE_mul_exp_I_of_pos {q t α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : 0 < t) (hα : |α| < Real.pi) :
    ‖kappaE q (Complex.exp ((α : ℂ) * Complex.I) * (t : ℂ))‖ =
      Real.exp (-(α ^ 2) / (2 * Real.log q)) * (kappaE q (t : ℂ)).re := by
  have hsr : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have htr : 0 < t / Real.sqrt q := div_pos ht hsr
  have harg_mem : α ∈ Set.Ioc (-Real.pi) Real.pi := by
    obtain ⟨h1, h2⟩ := abs_lt.mp hα; exact ⟨h1, h2.le⟩
  have hdiv_eq : Complex.exp ((α : ℂ) * Complex.I) * (t : ℂ) / (Real.sqrt q : ℂ) =
      Complex.exp ((Real.log (t / Real.sqrt q) : ℂ) + (α : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log htr]
    push_cast; ring
  have him : ((Real.log (t / Real.sqrt q) : ℂ) + (α : ℂ) * Complex.I).im ∈
      Set.Ioc (-Real.pi) Real.pi := by
    simpa [Complex.add_im, Complex.mul_im] using harg_mem
  have hlog : Complex.log (Complex.exp ((α : ℂ) * Complex.I) * (t : ℂ) / (Real.sqrt q : ℂ)) =
      (Real.log (t / Real.sqrt q) : ℂ) + (α : ℂ) * Complex.I := by
    rw [hdiv_eq, Complex.log_exp him.1 him.2]
  have hre : (((Real.log (t / Real.sqrt q) : ℂ) + (α : ℂ) * Complex.I) ^ 2 /
        (2 * (Real.log q : ℂ))).re =
      (Real.log (t / Real.sqrt q)) ^ 2 / (2 * Real.log q) - α ^ 2 / (2 * Real.log q) := by
    have hsq : ((Real.log (t / Real.sqrt q) : ℂ) + (α : ℂ) * Complex.I) ^ 2 =
        (((Real.log (t / Real.sqrt q)) ^ 2 - α ^ 2 : ℝ) : ℂ) +
          ((2 * Real.log (t / Real.sqrt q) * α : ℝ) : ℂ) * Complex.I := by
      push_cast; rw [add_sq, mul_pow, Complex.I_sq]; ring
    rw [hsq, show (2 * (Real.log q : ℂ)) = ((2 * Real.log q : ℝ) : ℂ) by push_cast; rfl,
      add_div, ← Complex.ofReal_div, mul_div_right_comm, ← Complex.ofReal_div,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]
    ring
  rw [kappaE_def, qExpKernel_def, hlog, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (qNormConst_pos' hq0 hq1).le, Complex.norm_exp, hre,
    sub_eq_add_neg, Real.exp_add, kappaE_ofReal_pos_eq hq0 hq1 ht, Complex.ofReal_re]
  ring

/-- Sectorial quadratic-decay bound for $w^k \kappa_E(w)$ on open sectors. -/
lemma kappaE_superpoly_bound {q θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (_hθ0 : 0 ≤ θ)
    (hθ : θ < Real.pi) (k : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Complex.openSector θ,
      ‖w ^ k * kappaE q w‖ ≤ C / (1 + ‖w‖) ^ 2 := by
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have ha_pos : 0 < -1 / (2 * Real.log q) := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  let a : ℝ := -1 / (2 * Real.log q)
  have hexp_max : ∀ c u : ℝ,
      Real.exp (c * u + u ^ 2 / (2 * Real.log q)) ≤ Real.exp (c ^ 2 / (4 * a)) := by
    intro c u
    rw [Real.exp_le_exp]
    have hsub :
        c * u + u ^ 2 / (2 * Real.log q) = c ^ 2 / (4 * a) - a * (u - c / (2 * a)) ^ 2 := by
      have ha_ne : a ≠ 0 := ha_pos.ne'
      have ha_eq : u ^ 2 / (2 * Real.log q) = -a * u ^ 2 := by dsimp [a]; ring
      rw [ha_eq]
      field_simp [ha_ne]
      ring
    rw [hsub]
    linarith [mul_nonneg ha_pos.le (sq_nonneg (u - c / (2 * a)))]
  let C₀ : ℝ := qNormConst q * Real.exp (-(θ ^ 2) / (2 * Real.log q))
  have hC₀ : 0 ≤ C₀ := mul_nonneg (qNormConst_pos' hq0 hq1).le (Real.exp_pos _).le
  let M : ℝ := C₀ * 2 * (Real.sqrt q) ^ k *
    (Real.exp ((k : ℝ) ^ 2 / (4 * a)) + q * Real.exp (((k : ℝ) + 2) ^ 2 / (4 * a)))
  refine ⟨M, by positivity, fun w hw ↦ ?_⟩
  obtain ⟨hw0, harg⟩ := Complex.mem_openSector_iff.mp hw
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hsr : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  let u : ℝ := Real.log (‖w‖ / Real.sqrt q)
  have hw_eq : w = Complex.exp ((w.arg : ℂ) * Complex.I) * (‖w‖ : ℂ) := by
    rw [mul_comm, Complex.norm_mul_exp_arg_mul_I]
  have hw_norm : ‖kappaE q w‖ ≤ C₀ * Real.exp (u ^ 2 / (2 * Real.log q)) := by
    have hnorm_e := norm_kappaE_mul_exp_I_of_pos hq0 hq1 hr (lt_trans harg hθ)
    rw [← hw_eq] at hnorm_e
    rw [hnorm_e, kappaE_ofReal_pos_eq hq0 hq1 hr, Complex.ofReal_re]
    have harg_sq : -(w.arg ^ 2) / (2 * Real.log q) ≤ -(θ ^ 2) / (2 * Real.log q) := by
      have harg_bd := abs_lt.mp harg
      have hsq : w.arg ^ 2 ≤ θ ^ 2 := sq_le_sq' (by linarith) harg_bd.2.le
      exact div_le_div_of_nonpos_of_le (by linarith) (by linarith)
    calc Real.exp (-(w.arg ^ 2) / (2 * Real.log q)) *
          (qNormConst q * Real.exp (u ^ 2 / (2 * Real.log q)))
        ≤ Real.exp (-(θ ^ 2) / (2 * Real.log q)) *
            (qNormConst q * Real.exp (u ^ 2 / (2 * Real.log q))) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg_sq)
            (mul_nonneg (qNormConst_pos' hq0 hq1).le (Real.exp_pos _).le)
      _ = C₀ * Real.exp (u ^ 2 / (2 * Real.log q)) := by dsimp [C₀]; ring
  have hnorm_r : ‖w‖ = Real.sqrt q * Real.exp u := by
    dsimp [u]; rw [Real.exp_log (div_pos hr hsr), mul_div_cancel₀ _ hsr.ne']
  have h1r_sq : (1 + ‖w‖) ^ 2 ≤ 2 + 2 * q * Real.exp (2 * u) := by
    have hq_sq : (Real.sqrt q * Real.exp u) ^ 2 = q * Real.exp (2 * u) := by
      rw [mul_pow, Real.sq_sqrt hq0.le, ← Real.exp_nat_mul]; push_cast; ring
    nlinarith [sq_nonneg (1 - ‖w‖), hq_sq, hnorm_r]
  have hrk : ‖w‖ ^ k = (Real.sqrt q) ^ k * Real.exp ((k : ℝ) * u) := by
    rw [hnorm_r, mul_zpow, ← Real.rpow_intCast (Real.exp u) k, ← Real.exp_mul, mul_comm u (k : ℝ)]
  have hprod_le : (1 + ‖w‖) ^ 2 * (‖w‖ ^ k * Real.exp (u ^ 2 / (2 * Real.log q))) ≤
      2 * (Real.sqrt q) ^ k *
        (Real.exp ((k : ℝ) ^ 2 / (4 * a)) + q * Real.exp (((k : ℝ) + 2) ^ 2 / (4 * a))) := by
    have h1 := hexp_max (k : ℝ) u
    have h2 := hexp_max ((k : ℝ) + 2) u
    have hexp_2u :
        Real.exp (2 * u) * Real.exp ((k : ℝ) * u) * Real.exp (u ^ 2 / (2 * Real.log q)) =
        Real.exp (((k : ℝ) + 2) * u + u ^ 2 / (2 * Real.log q)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexp_ku : Real.exp ((k : ℝ) * u) * Real.exp (u ^ 2 / (2 * Real.log q)) =
        Real.exp ((k : ℝ) * u + u ^ 2 / (2 * Real.log q)) := (Real.exp_add _ _).symm
    calc (1 + ‖w‖) ^ 2 * (‖w‖ ^ k * Real.exp (u ^ 2 / (2 * Real.log q)))
        ≤ (2 + 2 * q * Real.exp (2 * u)) *
            ((Real.sqrt q) ^ k * Real.exp ((k : ℝ) * u) *
              Real.exp (u ^ 2 / (2 * Real.log q))) := by
          rw [hrk]; gcongr
      _ = 2 * (Real.sqrt q) ^ k *
            (Real.exp ((k : ℝ) * u + u ^ 2 / (2 * Real.log q)) +
              q * Real.exp (((k : ℝ) + 2) * u + u ^ 2 / (2 * Real.log q))) := by
          rw [← hexp_2u, ← hexp_ku]; ring
      _ ≤ 2 * (Real.sqrt q) ^ k *
            (Real.exp ((k : ℝ) ^ 2 / (4 * a)) + q * Real.exp (((k : ℝ) + 2) ^ 2 / (4 * a))) := by
          gcongr
  have h1w_pos : 0 < (1 + ‖w‖) ^ 2 := by positivity
  rw [norm_mul, norm_zpow, le_div_iff₀ h1w_pos]
  calc ‖w‖ ^ k * ‖kappaE q w‖ * (1 + ‖w‖) ^ 2
      ≤ ‖w‖ ^ k * (C₀ * Real.exp (u ^ 2 / (2 * Real.log q))) * (1 + ‖w‖) ^ 2 := by gcongr
    _ = C₀ * ((1 + ‖w‖) ^ 2 * (‖w‖ ^ k * Real.exp (u ^ 2 / (2 * Real.log q)))) := by ring
    _ ≤ C₀ * (2 * (Real.sqrt q) ^ k *
          (Real.exp ((k : ℝ) ^ 2 / (4 * a)) + q * Real.exp (((k : ℝ) + 2) ^ 2 / (4 * a)))) := by
        gcongr
    _ = M := by dsimp [M]; ring

private lemma inv_qPeriodicP_bound_openSector {q θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (_hθ0 : 0 < θ) (hθ : θ < Real.pi) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ Complex.openSector θ,
      qPeriodicP q w ≠ 0 ∧ ‖(qPeriodicP q w)⁻¹‖ ≤ C := by
  have hlogq_neg : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hqh_pos : 0 < qHat q := qHat_pos' hq0
  have hqh_lt : qHat q < 1 := qHat_lt_one' hq0 hq1
  let r : ℝ := Real.exp (-2 * Real.pi * (Real.pi - θ) / (-Real.log q))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num [Real.pi_pos])
      (sub_pos.mpr hθ)) hlogq_neg
  have hq2_lt : qHat q ^ 2 < 1 := pow_lt_one₀ hqh_pos.le hqh_lt two_ne_zero
  let S_max : ℝ := (2 / (1 - qHat q ^ 2)) * (r / (1 - r))
  have hqp_pos : 0 < TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) :=
    qPochhammerInf_self_pos (sq_nonneg _) hq2_lt
  have hqp_c : TauCeti.qPochhammerInf ((qHat q : ℂ) ^ 2) ((qHat q : ℂ) ^ 2) =
      ((TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) : ℝ) : ℂ) := by
    have hq2_norm : ‖qHat q ^ 2‖ < 1 := by rwa [Real.norm_of_nonneg (sq_nonneg _)]
    have hm := TauCeti.multipliable_one_sub_pow_mul hq2_norm (qHat q ^ 2)
    rw [TauCeti.qPochhammerInf_def, TauCeti.qPochhammerInf_def, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_one, ← hasProd_ofReal_tprod hm]
    push_cast; rfl
  refine ⟨(TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2))⁻¹ * Real.exp S_max,
    by positivity, fun w hw ↦ ?_⟩
  obtain ⟨_, hw_arg⟩ := Complex.mem_openSector_iff.mp hw
  have hw_slit : w ∈ Complex.slitPlane := Complex.openSector_subset_slitPlane hθ.le hw
  have hP := qPeriodicP_eq_qPochhammerInf_mul_exp hq0 hq1 hw_slit
  have hne : qPeriodicP q w ≠ 0 := by
    rw [hP, hqp_c]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hqp_pos.ne') (Complex.exp_ne_zero _)
  refine ⟨hne, ?_⟩
  have hcos_le : ∀ n : ℕ,
      ‖Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (Complex.log w / (Real.log q : ℂ)))‖ ≤
        Real.exp ((2 * Real.pi * θ / (-Real.log q)) * (n + 1 : ℝ)) := fun n ↦ by
    set z := 2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (Complex.log w / (Real.log q : ℂ))
    have him : |z.im| ≤ (2 * Real.pi * θ / (-Real.log q)) * (n + 1 : ℝ) := by
      have hz_im : z.im = 2 * Real.pi * (n + 1 : ℝ) * (w.arg / Real.log q) := by
        dsimp [z]
        rw [show 2 * (Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ) = ((2 * Real.pi * (n + 1 : ℝ) : ℝ) : ℂ) by
          push_cast; ring, Complex.im_ofReal_mul, Complex.div_ofReal_im, Complex.log_im]
      rw [hz_im, abs_mul, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos),
        abs_of_pos (by positivity : (0 : ℝ) < n + 1), abs_div, abs_of_neg (Real.log_neg hq0 hq1)]
      have harg_le : |w.arg| ≤ θ := hw_arg.le
      calc 2 * Real.pi * (n + 1 : ℝ) * (|w.arg| / -Real.log q)
          ≤ 2 * Real.pi * (n + 1 : ℝ) * (θ / -Real.log q) := by gcongr
        _ = (2 * Real.pi * θ / (-Real.log q)) * (n + 1 : ℝ) := by ring
    have hcos_bd : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
      rw [Complex.cos]
      have h1 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      have h2 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      calc ‖(Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2‖
          ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 := by
            rw [norm_div, Complex.norm_ofNat]
            exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
        _ = (Real.exp (-z.im) + Real.exp z.im) / 2 := by rw [h1, h2]
        _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by
            gcongr
            · exact neg_le_abs z.im
            · exact le_abs_self z.im
        _ = Real.exp |z.im| := by ring
    exact hcos_bd.trans (Real.exp_le_exp.mpr him)
  have hsinh_ge : ∀ n : ℕ,
      (1 - qHat q ^ 2) / 2 * Real.exp ((2 * Real.pi ^ 2 / (-Real.log q)) * (n + 1 : ℝ)) ≤
        ‖((n + 1 : ℕ) : ℂ) * Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ))‖ := by
    intro n
    have hsinh_eq :
        Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)) =
          ((Real.sinh ((n + 1 : ℝ) * Real.log (qHat q)) : ℝ) : ℂ) := by
      rw [show (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)) =
          (((n + 1 : ℝ) * Real.log (qHat q) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_sinh]
    have hsinh_neg : Real.sinh ((n + 1 : ℝ) * Real.log (qHat q)) < 0 := by
      rw [Real.sinh_eq]
      have hx_neg : (n + 1 : ℝ) * Real.log (qHat q) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (Real.log_neg hqh_pos hqh_lt)
      linarith [Real.exp_lt_exp.mpr (by linarith : (n + 1 : ℝ) * Real.log (qHat q) <
        -((n + 1 : ℝ) * Real.log (qHat q)))]
    have hnorm_sinh :
        ‖Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ))‖ =
          ((qHat q) ^ (-((n + 1 : ℕ) : ℤ)) - (qHat q) ^ (n + 1)) / 2 := by
      rw [hsinh_eq, Complex.norm_real, Real.norm_of_nonpos hsinh_neg.le,
        Real.sinh_eq, ← neg_div, neg_sub]
      have hexp1 : Real.exp (-((n + 1 : ℝ) * Real.log (qHat q))) =
          (qHat q) ^ (-((n + 1 : ℕ) : ℤ)) := by
        rw [← neg_mul, mul_comm, ← Real.rpow_def_of_pos hqh_pos,
          show -((n : ℝ) + 1) = ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) by push_cast; ring,
          Real.rpow_intCast]
      have hexp2 : Real.exp ((n + 1 : ℝ) * Real.log (qHat q)) = (qHat q) ^ (n + 1) := by
        rw [mul_comm, ← Real.rpow_def_of_pos hqh_pos, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by
          push_cast; ring, Real.rpow_natCast]
      rw [hexp1, hexp2]
    have hq_inv : (qHat q) ^ (-((n + 1 : ℕ) : ℤ)) =
        Real.exp ((2 * Real.pi ^ 2 / (-Real.log q)) * (n + 1 : ℝ)) := by
      rw [zpow_neg, zpow_natCast, qHat_def, ← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1; push_cast; ring
    have hq_diff : (1 - qHat q ^ 2) * (qHat q) ^ (-((n + 1 : ℕ) : ℤ)) ≤
        (qHat q) ^ (-((n + 1 : ℕ) : ℤ)) - (qHat q) ^ (n + 1) := by
      have hsub_le : (qHat q) ^ (n + 1) ≤ qHat q ^ 2 * (qHat q) ^ (-((n + 1 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hqh_pos (n + 1)),
          ← pow_add]
        exact pow_le_pow_of_le_one hqh_pos.le hqh_lt.le (by omega)
      linarith
    have h1n : (1 : ℝ) ≤ ‖((n + 1 : ℕ) : ℂ)‖ := by
      rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos n
    rw [norm_mul, hnorm_sinh]
    calc (1 - qHat q ^ 2) / 2 * Real.exp ((2 * Real.pi ^ 2 / (-Real.log q)) * (n + 1 : ℝ))
        = 1 * (((1 - qHat q ^ 2) * (qHat q) ^ (-((n + 1 : ℕ) : ℤ))) / 2) := by rw [hq_inv]; ring
      _ ≤ ‖((n + 1 : ℕ) : ℂ)‖ *
            (((qHat q) ^ (-((n + 1 : ℕ) : ℤ)) - (qHat q) ^ (n + 1)) / 2) := by gcongr
  have hterm_le : ∀ n : ℕ,
      ‖Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (Complex.log w / (Real.log q : ℂ))) /
          (((n + 1 : ℕ) : ℂ) * Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)))‖ ≤
        (2 / (1 - qHat q ^ 2)) * r ^ (n + 1) := fun n ↦ by
    have hden_pos : 0 < (1 - qHat q ^ 2) / 2 *
        Real.exp ((2 * Real.pi ^ 2 / (-Real.log q)) * (n + 1 : ℝ)) := by positivity
    rw [norm_div]
    calc ‖Complex.cos _‖ / ‖((n + 1 : ℕ) : ℂ) * Complex.sinh _‖
        ≤ Real.exp ((2 * Real.pi * θ / (-Real.log q)) * (n + 1 : ℝ)) /
            ((1 - qHat q ^ 2) / 2 * Real.exp ((2 * Real.pi ^ 2 / (-Real.log q)) * (n + 1 : ℝ))) :=
          div_le_div₀ (Real.exp_pos _).le (hcos_le n) hden_pos (hsinh_ge n)
      _ = (2 / (1 - qHat q ^ 2)) * r ^ (n + 1) := by
          dsimp [r]
          have h1q : 1 - qHat q ^ 2 ≠ 0 := sub_ne_zero.mpr hq2_lt.ne'
          have hexp_ne : Real.exp ((2 * Real.pi ^ 2 / (-Real.log q)) * (n + 1 : ℝ)) ≠ 0 :=
            (Real.exp_pos _).ne'
          calc Real.exp ((2 * Real.pi * θ / (-Real.log q)) * (n + 1 : ℝ)) /
                ((1 - qHat q ^ 2) / 2 *
                  Real.exp ((2 * Real.pi ^ 2 / (-Real.log q)) * (n + 1 : ℝ)))
              = (2 / (1 - qHat q ^ 2)) *
                  (Real.exp ((2 * Real.pi * θ / (-Real.log q)) * (n + 1 : ℝ)) /
                    Real.exp ((2 * Real.pi ^ 2 / (-Real.log q)) * (n + 1 : ℝ))) := by
                field_simp
            _ = (2 / (1 - qHat q ^ 2)) *
                  Real.exp (-2 * Real.pi * (Real.pi - θ) / (-Real.log q) *
                    ((n + 1 : ℕ) : ℝ)) := by
                rw [← Real.exp_sub]; congr 2; push_cast; ring
            _ = (2 / (1 - qHat q ^ 2)) *
                  (Real.exp (-2 * Real.pi * (Real.pi - θ) / (-Real.log q))) ^ (n + 1) := by
                rw [← Real.exp_nat_mul]; congr 2; ring
  have hgeom : HasSum (fun n : ℕ ↦ (2 / (1 - qHat q ^ 2)) * r ^ (n + 1)) S_max := by
    have hg := ((hasSum_geometric_of_lt_one hr_pos.le hr_lt).mul_left r).mul_left
      (2 / (1 - qHat q ^ 2))
    refine hg.congr_fun fun n ↦ by ring
  have hsum_norm : Summable fun n : ℕ ↦
      ‖Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (Complex.log w / (Real.log q : ℂ))) /
          (((n + 1 : ℕ) : ℂ) * Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)))‖ :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have hS_bound : ‖∑' n : ℕ,
      Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (Complex.log w / (Real.log q : ℂ))) /
          (((n + 1 : ℕ) : ℂ) * Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)))‖ ≤
      S_max := by
    calc ‖∑' n : ℕ, _‖ ≤ ∑' n : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, (2 / (1 - qHat q ^ 2)) * r ^ (n + 1) :=
          hsum_norm.tsum_le_tsum hterm_le hgeom.summable
      _ = S_max := hgeom.tsum_eq
  rw [hP, hqp_c, mul_inv, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hqp_pos.le,
    ← Complex.exp_neg, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hqp_pos.le)
  rw [Real.exp_le_exp]
  exact ((Complex.re_le_norm _).trans (by rw [norm_neg]; exact hS_bound))

/-- Sectorial quadratic-decay bound for $w^k \kappa_\theta(w)$ on open sectors. -/
lemma kappaTheta_superpoly_bound {q θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hθ0 : 0 < θ)
    (hθ : θ < Real.pi) (k : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Complex.openSector θ,
      ‖w ^ k * kappaTheta q w‖ ≤ C / (1 + ‖w‖) ^ 2 := by
  obtain ⟨C₁, hC₁, hE⟩ := kappaE_superpoly_bound hq0 hq1 hθ0.le hθ k
  obtain ⟨C₂, hC₂, hP⟩ := inv_qPeriodicP_bound_openSector hq0 hq1 hθ0 hθ
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂.le, fun w hw ↦ ?_⟩
  have hw_slit : w ∈ Complex.slitPlane := Complex.openSector_subset_slitPlane hθ.le hw
  have hth_ne : qThetaFn (q : ℂ) w ≠ 0 := qThetaFn_ne_zero_of_slitPlane hq0 hq1 hw_slit
  have hbridge := kappaE_eq_kappaTheta_mul_qPeriodicP hq0 hq1
    (Complex.slitPlane_ne_zero hw_slit) hth_ne
  obtain ⟨hP_ne, hP_bd⟩ := hP w hw
  have hth_eq : kappaTheta q w = kappaE q w * (qPeriodicP q w)⁻¹ := by
    rw [hbridge, mul_assoc, mul_inv_cancel₀ hP_ne, mul_one]
  rw [hth_eq, ← mul_assoc, norm_mul, norm_inv]
  calc ‖w ^ k * kappaE q w‖ * ‖qPeriodicP q w‖⁻¹
      ≤ (C₁ / (1 + ‖w‖) ^ 2) * C₂ := by
        gcongr
        · exact hE w hw
        · simpa [norm_inv] using hP_bd
    _ = (C₁ * C₂) / (1 + ‖w‖) ^ 2 := by ring

/-- Lower bound $|1 + u| \ge \sin(\delta/2)$ on the open sector of half-angle $\pi - \delta$. -/
lemma one_add_mul_lower_bound_of_mem_openSector {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < Real.pi) {u : ℂ} (hu : u ∈ Complex.openSector (Real.pi - δ)) :
    Real.sin (δ / 2) ≤ ‖1 + u‖ := by
  obtain ⟨hu0, harg⟩ := Complex.mem_openSector_iff.mp hu
  have hpi_le : Real.pi - δ < Real.pi := by linarith
  have hsin_pos : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_eq : Real.cos ((Real.pi - δ) / 2) = Real.sin (δ / 2) := by
    rw [show (Real.pi - δ) / 2 = Real.pi / 2 - δ / 2 by ring, Real.cos_pi_div_two_sub]
  have hcos_le : Real.cos (Real.pi - δ) ≤ Real.cos u.arg := by
    rw [← Real.cos_abs u.arg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hpi_le.le harg.le
  have hsq : Real.sin (δ / 2) ^ 2 ≤ ‖1 + u‖ ^ 2 := by
    have hnorm_sq : ‖1 + u‖ ^ 2 = 1 + 2 * u.re + ‖u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, zero_add, Complex.sq_norm, Complex.normSq_apply]; ring
    have hhalf : Real.sin (δ / 2) ^ 2 = (1 + Real.cos (Real.pi - δ)) / 2 := by
      rw [← hcos_eq]
      have h := Real.cos_two_mul ((Real.pi - δ) / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at h
      linarith
    have hcos_bound : (1 + Real.cos (Real.pi - δ)) / 2 * (1 + ‖u‖) ^ 2 ≤
        1 + 2 * (‖u‖ * Real.cos u.arg) + ‖u‖ ^ 2 := by
      have h1 : 0 ≤ 2 * ‖u‖ * (Real.cos u.arg - Real.cos (Real.pi - δ)) :=
        mul_nonneg (mul_nonneg two_pos.le (norm_nonneg u)) (sub_nonneg.mpr hcos_le)
      have h2 : 0 ≤ (1 - Real.cos (Real.pi - δ)) / 2 * (1 - ‖u‖) ^ 2 :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) two_pos.le) (sq_nonneg _)
      nlinarith
    have h1u_sq : (1 : ℝ) ≤ (1 + ‖u‖) ^ 2 := by nlinarith [norm_nonneg u]
    have hhalf_nn : 0 ≤ (1 + Real.cos (Real.pi - δ)) / 2 := by
      rw [← hhalf]; exact sq_nonneg _
    rw [hnorm_sq, ← Complex.norm_mul_cos_arg u, hhalf]
    nlinarith
  nlinarith [norm_nonneg (1 + u)]

/-- Holomorphicity of $\kappa_E$ on the slit plane. -/
lemma differentiableOn_kappaE_slitPlane {q : ℝ} (hq0 : 0 < q) (_hq1 : q < 1) :
    DifferentiableOn ℂ (kappaE q) Complex.slitPlane := by
  intro w hw
  have hsr : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hdiv_slit : w / (Real.sqrt q : ℂ) ∈ Complex.slitPlane := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm]
    rcases hw with h | h
    · left; simpa using mul_pos (inv_pos.mpr hsr) h
    · right; simpa [hsr.ne'] using h
  have hd_log : DifferentiableAt ℂ (fun u ↦ Complex.log (u / (Real.sqrt q : ℂ))) w := by
    change DifferentiableAt ℂ (Complex.log ∘ fun u ↦ u / (Real.sqrt q : ℂ)) w
    exact (Complex.hasDerivAt_log hdiv_slit).differentiableAt.comp w
      ((differentiableAt_fun_id : DifferentiableAt ℂ (fun u : ℂ ↦ u) w).div_const
        (Real.sqrt q : ℂ))
  have hd_ker : DifferentiableAt ℂ (qExpKernel q) w := by
    have heq : qExpKernel q = fun u ↦ Complex.exp ((Complex.log (u / (Real.sqrt q : ℂ))) ^ 2 /
        (2 * (Real.log q : ℂ))) := funext (qExpKernel_def q)
    rw [heq]
    exact (((hd_log.pow 2).div_const (2 * (Real.log q : ℂ))).cexp)
  have heq_k : kappaE q = fun u ↦ (qNormConst q : ℂ) * qExpKernel q u := funext (kappaE_def q)
  rw [heq_k]
  exact (hd_ker.const_mul (qNormConst q : ℂ)).differentiableWithinAt

/-- Holomorphicity of $\kappa_\theta$ on the slit plane. -/
lemma differentiableOn_kappaTheta_slitPlane {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    DifferentiableOn ℂ (kappaTheta q) Complex.slitPlane := by
  intro w hw
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hth_ne : qThetaFn (q : ℂ) w ≠ 0 := qThetaFn_ne_zero_of_slitPlane hq0 hq1 hw
  have hd_th : DifferentiableAt ℂ (qThetaFn (q : ℂ)) w := by
    have h1 : DifferentiableAt ℂ (fun t : ℂ ↦ TauCeti.qTheta (q : ℂ) (-t)) w :=
      ((TauCeti.differentiableOn_qTheta hqnorm (-w) (neg_ne_zero.mpr hw0)).differentiableAt
        (isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr hw0))).comp w
          (differentiableAt_fun_id : DifferentiableAt ℂ (fun u : ℂ ↦ u) w).neg
    have heq : qThetaFn (q : ℂ) = fun u ↦ TauCeti.qPochhammerInf (q : ℂ) q *
        TauCeti.qTheta (q : ℂ) (-u) := funext (qThetaFn_def (q : ℂ))
    rw [heq]
    exact h1.const_mul _
  have heq_k : kappaTheta q = fun u ↦ (-1 / (Real.log q : ℂ)) / qThetaFn (q : ℂ) u :=
    funext (kappaTheta_def q)
  rw [heq_k]
  exact ((differentiableAt_const _).div hd_th hth_ne).differentiableWithinAt

/-- Cauchy ray-rotation identity for $\int_0^\infty t^{n-1} \kappa(t/(qz))/(1+t)\,dt$. -/
lemma zpow_mul_kappa_div_one_add_eq {q : ℝ} (hq0 : 0 < q) {κ : ℂ → ℂ}
    (hκ_diff : DifferentiableOn ℂ κ Complex.slitPlane)
    (hκ_bd : ∀ {θ : ℝ}, 0 < θ → θ < Real.pi → ∀ k : ℤ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Complex.openSector θ, ‖w ^ k * κ w‖ ≤ C / (1 + ‖w‖) ^ 2)
    (n : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
        (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((n : ℤ) - 1) * κ ((t : ℂ) / ((q : ℂ) * z)) /
          (1 + (t : ℂ))) =
      (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 3)) / 2) * z ^ n *
        ∫ τ in Set.Ioi (0 : ℝ),
          (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hqz_slit : (q : ℂ) * z ∈ Complex.slitPlane := by
    rcases hz with h | h
    · left; simpa using mul_pos hq0 h
    · right; simpa [hq0.ne'] using h
  have hinv_slit : ((q : ℂ) * z)⁻¹ ∈ Complex.slitPlane := by
    rcases hqz_slit with h | h
    · left; rw [Complex.inv_re]; exact div_pos h (Complex.normSq_pos.mpr (mul_ne_zero hq_ne hz0))
    · right; rw [Complex.inv_im]
      exact div_ne_zero (neg_ne_zero.mpr h) (Complex.normSq_pos.mpr (mul_ne_zero hq_ne hz0)).ne'
  have harg_inv : |(((q : ℂ) * z)⁻¹).arg| < Real.pi := by
    rw [Complex.mem_slitPlane_iff_arg] at hinv_slit
    refine lt_of_le_of_ne (Complex.abs_arg_le_pi _) fun h ↦ ?_
    rcases abs_eq Real.pi_pos.le |>.mp h with h1 | h1
    · exact hinv_slit.1 h1
    · linarith [Complex.neg_pi_lt_arg (((q : ℂ) * z)⁻¹)]
  set a : ℝ := (((q : ℂ) * z)⁻¹).arg
  have ha_abs : |a| < Real.pi := harg_inv
  have hqz_arg : ((q : ℂ) * z).arg = -a := by
    have h := Complex.arg_inv ((q : ℂ) * z)
    split_ifs at h with hpi
    · exfalso; dsimp [a] at ha_abs
      rw [h, abs_of_pos Real.pi_pos] at ha_abs; exact lt_irrefl _ ha_abs
    · exact (neg_eq_iff_eq_neg.mpr h).symm
  let u₀ : ℂ := Complex.exp (((a / 2 : ℝ) : ℂ) * Complex.I)
  let w₁ : ℂ := Complex.exp (((-(a / 2) : ℝ) : ℂ) * Complex.I)
  let w₂ : ℂ := Complex.exp (((a / 2 : ℝ) : ℂ) * Complex.I)
  set θ : ℝ := |a| / 2 + (Real.pi - |a|) / 4
  have hθ0 : 0 < θ := by dsimp [θ]; linarith [abs_nonneg a]
  have hθ : θ < Real.pi := by dsimp [θ]; linarith [abs_nonneg a]
  set θ_big : ℝ := (Real.pi + 3 * |a|) / 4
  have hθ_big_pos : 0 < θ_big := by dsimp [θ_big]; linarith [abs_nonneg a, Real.pi_pos]
  have hθ_big_lt : θ_big < Real.pi := by dsimp [θ_big]; linarith
  have hu₀_arg : u₀.arg = a / 2 := by
    have hmem : a / 2 ∈ Set.Ioc (-Real.pi) Real.pi := by
      obtain ⟨h1, h2⟩ := abs_lt.mp ha_abs
      exact ⟨by linarith, by linarith⟩
    dsimp [u₀]; rw [Complex.exp_mul_I]; exact Complex.arg_cos_add_sin_mul_I hmem
  have hw₁_mem : w₁ ∈ Complex.openSector θ :=
    Complex.exp_mul_I_mem_openSector (by
      dsimp [θ]; rw [abs_neg, abs_div, abs_two]; linarith)
  have hw₂_mem : w₂ ∈ Complex.openSector θ :=
    Complex.exp_mul_I_mem_openSector (by
      dsimp [θ]; rw [abs_div, abs_two]; linarith)
  have hu₀w_mem : ∀ w ∈ Complex.openSector θ, u₀ * w ∈ Complex.openSector θ_big := fun w hw ↦ by
    obtain ⟨hw0, hw_arg⟩ := Complex.mem_openSector_iff.mp hw
    have hsum : |u₀.arg + w.arg| < θ_big := by
      rw [hu₀_arg]
      calc |a / 2 + w.arg| ≤ |a / 2| + |w.arg| := abs_add_le _ _
        _ < |a| / 2 + θ := by rw [abs_div, abs_two]; linarith
        _ = θ_big := by dsimp [θ, θ_big]; ring
    have h' := abs_lt.mp (lt_trans hsum hθ_big_lt)
    refine Complex.mem_openSector_iff.mpr ⟨mul_ne_zero (Complex.exp_ne_zero _) hw0, ?_⟩
    rwa [Complex.arg_mul (Complex.exp_ne_zero _) hw0 ⟨h'.1, h'.2.le⟩]
  have hqz_mul_mem : ∀ w ∈ Complex.openSector θ,
      (q : ℂ) * z * (u₀ * w) ∈ Complex.openSector θ_big := fun w hw ↦ by
    obtain ⟨hw0, hw_arg⟩ := Complex.mem_openSector_iff.mp hw
    have huw_mem := hu₀w_mem w hw
    obtain ⟨huw0, _⟩ := Complex.mem_openSector_iff.mp huw_mem
    have huw_arg : (u₀ * w).arg = a / 2 + w.arg := by
      have hsum : |a / 2 + w.arg| < Real.pi := by
        calc |a / 2 + w.arg| ≤ |a / 2| + |w.arg| := abs_add_le _ _
          _ < |a| / 2 + θ := by rw [abs_div, abs_two]; linarith
          _ = θ_big := by dsimp [θ, θ_big]; ring
          _ < Real.pi := hθ_big_lt
      have h' := abs_lt.mp hsum
      rw [← hu₀_arg] at h' ⊢
      exact Complex.arg_mul (Complex.exp_ne_zero _) hw0 ⟨h'.1, h'.2.le⟩
    have hsum : |((q : ℂ) * z).arg + (u₀ * w).arg| < θ_big := by
      rw [hqz_arg, huw_arg, show -a + (a / 2 + w.arg) = -(a / 2) + w.arg by ring]
      calc |-(a / 2) + w.arg| ≤ |-(a / 2)| + |w.arg| := abs_add_le _ _
        _ < |a| / 2 + θ := by rw [abs_neg, abs_div, abs_two]; linarith
        _ = θ_big := by dsimp [θ, θ_big]; ring
    have h' := abs_lt.mp (lt_trans hsum hθ_big_lt)
    refine Complex.mem_openSector_iff.mpr ⟨mul_ne_zero (mul_ne_zero hq_ne hz0) huw0, ?_⟩
    rwa [Complex.arg_mul (mul_ne_zero hq_ne hz0) huw0 ⟨h'.1, h'.2.le⟩]
  let f : ℂ → ℂ := fun w ↦ w ^ ((n : ℤ) - 1) * κ w / (1 + (q : ℂ) * z * w)
  let g : ℂ → ℂ := fun w ↦ f (u₀ * w)
  set δ : ℝ := Real.pi - θ_big
  have hδ0 : 0 < δ := sub_pos.mpr hθ_big_lt
  have hδ_lt : δ < Real.pi := by dsimp [δ]; linarith
  have hsin_pos : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hmem_δ : ∀ w ∈ Complex.openSector θ,
      (q : ℂ) * z * (u₀ * w) ∈ Complex.openSector (Real.pi - δ) := fun w hw ↦ by
    rw [show Real.pi - δ = θ_big by dsimp [δ]; ring]
    exact hqz_mul_mem w hw
  have hg_diff : DifferentiableOn ℂ g (Complex.openSector θ) := by
    intro w hw
    have huw_mem := hu₀w_mem w hw
    have huw_slit : u₀ * w ∈ Complex.slitPlane :=
      Complex.openSector_subset_slitPlane hθ_big_lt.le huw_mem
    have huw0 : u₀ * w ≠ 0 := Complex.slitPlane_ne_zero huw_slit
    have hd_mul : DifferentiableAt ℂ (fun x : ℂ ↦ u₀ * x) w :=
      (differentiableAt_fun_id : DifferentiableAt ℂ (fun u : ℂ ↦ u) w).const_mul u₀
    have hpow : DifferentiableAt ℂ (fun x : ℂ ↦ (u₀ * x) ^ ((n : ℤ) - 1)) w :=
      hd_mul.zpow (Or.inl huw0)
    have hkap : DifferentiableAt ℂ (fun x : ℂ ↦ κ (u₀ * x)) w :=
      (hκ_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds huw_slit)).comp w hd_mul
    have hden_ne : 1 + (q : ℂ) * z * (u₀ * w) ≠ 0 := by
      have hlow := one_add_mul_lower_bound_of_mem_openSector hδ0 hδ_lt (hmem_δ w hw)
      intro h0; rw [h0, norm_zero] at hlow; linarith
    have hden : DifferentiableAt ℂ (fun x : ℂ ↦ 1 + (q : ℂ) * z * (u₀ * x)) w :=
      (hd_mul.const_mul ((q : ℂ) * z)).const_add 1
    exact ((hpow.mul hkap).div hden hden_ne).differentiableWithinAt
  have hg_bd : ∃ C : ℝ, ∀ w ∈ Complex.openSector θ, ‖g w‖ ≤ C / (1 + ‖w‖) ^ 2 := by
    obtain ⟨C₁, _, hK⟩ := hκ_bd hθ_big_pos hθ_big_lt ((n : ℤ) - 1)
    refine ⟨C₁ / Real.sin (δ / 2), fun w hw ↦ ?_⟩
    have hlow := one_add_mul_lower_bound_of_mem_openSector hδ0 hδ_lt (hmem_δ w hw)
    have hnorm_uw : ‖u₀ * w‖ = ‖w‖ := by
      rw [norm_mul]; dsimp [u₀]; rw [Complex.norm_exp_ofReal_mul_I, one_mul]
    dsimp [g, f]; rw [norm_div]
    calc ‖(u₀ * w) ^ ((n : ℤ) - 1) * κ (u₀ * w)‖ / ‖1 + (q : ℂ) * z * (u₀ * w)‖
        ≤ (C₁ / (1 + ‖u₀ * w‖) ^ 2) / Real.sin (δ / 2) :=
          div_le_div₀ (by positivity) (hK (u₀ * w) (hu₀w_mem w hw)) hsin_pos hlow
      _ = C₁ / Real.sin (δ / 2) / (1 + ‖w‖) ^ 2 := by rw [hnorm_uw]; ring
  have hc1 := Complex.setIntegral_Ioi_mul_eq_inv_mul hθ0 hg_diff hg_bd hw₁_mem
  have hc2 := Complex.setIntegral_Ioi_mul_eq_inv_mul hθ0 hg_diff hg_bd hw₂_mem
  have hu₀w₁ : u₀ * w₁ = 1 := by
    dsimp [u₀, w₁]; rw [← Complex.exp_add]
    rw [show (((a / 2 : ℝ) : ℂ) * Complex.I + ((-(a / 2) : ℝ) : ℂ) * Complex.I) = 0 by
      push_cast; ring, Complex.exp_zero]
  have hu₀w₂ : u₀ * w₂ = Complex.exp ((a : ℂ) * Complex.I) := by
    dsimp [u₀, w₂]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hray : ‖((q : ℂ) * z)⁻¹‖ * Complex.exp ((a : ℂ) * Complex.I) = ((q : ℂ) * z)⁻¹ := by
    dsimp [a]; exact Complex.norm_mul_exp_arg_mul_I (((q : ℂ) * z)⁻¹)
  have hr_pos_inv : 0 < ‖((q : ℂ) * z)⁻¹‖ :=
    norm_pos_iff.mpr (inv_ne_zero (mul_ne_zero hq_ne hz0))
  have hlhs1 : (∫ t in Set.Ioi (0 : ℝ), g (w₁ * (t : ℂ))) =
      ∫ τ in Set.Ioi (0 : ℝ),
        (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    dsimp [g, f]; rw [← mul_assoc, hu₀w₁, one_mul]; ring
  have hlhs2 : (∫ r in Set.Ioi (0 : ℝ), g (w₂ * (r : ℂ))) =
      ‖((q : ℂ) * z)⁻¹‖ * ∫ t in Set.Ioi (0 : ℝ), f (((q : ℂ) * z)⁻¹ * (t : ℂ)) := by
    have hcomp : (∫ t in Set.Ioi (0 : ℝ), f (((q : ℂ) * z)⁻¹ * (t : ℂ))) =
        (‖((q : ℂ) * z)⁻¹‖)⁻¹ *
          ∫ r in Set.Ioi (0 : ℝ), f (Complex.exp ((a : ℂ) * Complex.I) * (r : ℂ)) := by
      have hsc := MeasureTheory.integral_comp_mul_left_Ioi (g := fun r : ℝ ↦
        f (Complex.exp ((a : ℂ) * Complex.I) * (r : ℂ))) (a := 0) (b := ‖((q : ℂ) * z)⁻¹‖)
        hr_pos_inv
      have hcongr : (∫ r in Set.Ioi (0 : ℝ),
          f (Complex.exp ((a : ℂ) * Complex.I) * ((‖((q : ℂ) * z)⁻¹‖ * r : ℝ) : ℂ))) =
          ∫ t in Set.Ioi (0 : ℝ), f (((q : ℂ) * z)⁻¹ * (t : ℂ)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        congr 1; push_cast
        calc Complex.exp ((a : ℂ) * Complex.I) * (‖((q : ℂ) * z)⁻¹‖ * (t : ℂ))
            = (‖((q : ℂ) * z)⁻¹‖ * Complex.exp ((a : ℂ) * Complex.I)) * (t : ℂ) := by ring
          _ = ((q : ℂ) * z)⁻¹ * (t : ℂ) := by rw [hray]
      rw [mul_zero] at hsc
      rw [← hcongr, hsc, Complex.real_smul]
    rw [hcomp, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos_inv.ne',
      Complex.ofReal_one, one_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    dsimp [g]; rw [← mul_assoc, hu₀w₂]
  have hleft_eq : (∫ t in Set.Ioi (0 : ℝ), f (((q : ℂ) * z)⁻¹ * (t : ℂ))) =
      ((q : ℂ) * z) ^ (-((n : ℤ) - 1)) *
        ∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ ((n : ℤ) - 1) * κ ((t : ℂ) / ((q : ℂ) * z)) / (1 + (t : ℂ)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp [f]
    rw [mul_zpow, inv_zpow, ← zpow_neg, inv_mul_eq_div, mul_div_cancel₀ _ (mul_ne_zero hq_ne hz0)]
    ring
  have hnorm_prod : w₁⁻¹ * w₂ * (‖((q : ℂ) * z)⁻¹‖ : ℂ) = ((q : ℂ) * z)⁻¹ := by
    have hw_prod : w₁⁻¹ * w₂ = Complex.exp ((a : ℂ) * Complex.I) := by
      dsimp [w₁, w₂]; rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hw_prod, mul_comm, hray]
  have h_g_eq : (∫ x in Set.Ioi (0 : ℝ), g (x : ℂ)) =
      w₂ * ∫ r in Set.Ioi (0 : ℝ), g (w₂ * (r : ℂ)) := by
    rw [hc2, ← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
  have hcauchy : (∫ t in Set.Ioi (0 : ℝ), f (((q : ℂ) * z)⁻¹ * (t : ℂ))) =
      ((q : ℂ) * z) *
        ∫ τ in Set.Ioi (0 : ℝ),
          (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z) := by
    have h1 : (∫ τ in Set.Ioi (0 : ℝ),
        (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z)) =
        ((q : ℂ) * z)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), f (((q : ℂ) * z)⁻¹ * (t : ℂ)) := by
      calc _ = w₁⁻¹ * ∫ x in Set.Ioi (0 : ℝ), g (x : ℂ) := by rw [← hlhs1, hc1]
        _ = (w₁⁻¹ * w₂ * (‖((q : ℂ) * z)⁻¹‖ : ℂ)) *
              ∫ t in Set.Ioi (0 : ℝ), f (((q : ℂ) * z)⁻¹ * (t : ℂ)) := by
              rw [h_g_eq, hlhs2]; ring
        _ = ((q : ℂ) * z)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), f (((q : ℂ) * z)⁻¹ * (t : ℂ)) := by
              rw [hnorm_prod]
    rw [h1, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hq_ne hz0), one_mul]
  rw [hleft_eq] at hcauchy
  have hint_eq : (∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ ((n : ℤ) - 1) * κ ((t : ℂ) / ((q : ℂ) * z)) / (1 + (t : ℂ))) =
      ((q : ℂ) * z) ^ ((n : ℤ) - 1) * ((q : ℂ) * z) *
        ∫ τ in Set.Ioi (0 : ℝ),
          (τ : ℂ) ^ ((n : ℤ) - 1) * κ (τ : ℂ) / (1 + (τ : ℂ) * (q : ℂ) * z) := by
    have hc2' := congrArg (((q : ℂ) * z) ^ ((n : ℤ) - 1) * ·) hcauchy
    rw [← mul_assoc, ← zpow_add₀ (mul_ne_zero hq_ne hz0), add_neg_cancel, zpow_zero, one_mul]
      at hc2'
    rw [hc2']; ring
  rw [hint_eq]
  have hexp : (((n : ℤ) * ((n : ℤ) - 5)) / 2 : ℤ) + ((n : ℤ) - 1) + 1 =
      ((n : ℤ) * ((n : ℤ) - 3)) / 2 := by
    rw [show ((n : ℤ) - 5) = (n : ℤ) - (2 * 2 + 1) by ring,
      show ((n : ℤ) - 3) = (n : ℤ) - (2 * 1 + 1) by ring,
      int_mul_sub_odd_div_two, int_mul_sub_odd_div_two]
    ring
  rw [mul_zpow, ← zpow_natCast z n, ← mul_assoc, ← mul_assoc]
  have hmul : (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
      ((q : ℂ) ^ ((n : ℤ) - 1) * z ^ ((n : ℤ) - 1)) * ((q : ℂ) * z) =
      ((q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) * (q : ℂ) ^ ((n : ℤ) - 1) * (q : ℂ)) *
        (z ^ ((n : ℤ) - 1) * z) := by ring
  congr 1
  rw [hmul, mul_assoc ((q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2)), ← zpow_add_one₀ hq_ne,
    ← zpow_add₀ hq_ne, ← add_assoc, hexp, ← zpow_add_one₀ hz0, sub_add_cancel]

/-- Integrability of $t^k \kappa(t)$ on $(0, \infty)$ under sectorial quadratic decay. -/
lemma integrableOn_Ioi_zpow_kappa {κ : ℂ → ℂ} {k : ℤ}
    (hκ_diff : DifferentiableOn ℂ κ Complex.slitPlane)
    (hκ_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Complex.openSector (Real.pi / 2),
      ‖w ^ k * κ w‖ ≤ C / (1 + ‖w‖) ^ 2) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ k * κ (t : ℂ)) (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, _, hbd⟩ := hκ_bd
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ k * κ (t : ℂ))
      (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ k * κ (t : ℂ)) (Set.Ioi 0) := by
      intro t ht
      have ht_slit : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using Set.mem_Ioi.mp ht)
      have ht0 : (t : ℂ) ≠ 0 := Complex.slitPlane_ne_zero ht_slit
      have hd_pow : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ k) (t : ℂ) :=
        (differentiableAt_fun_id : DifferentiableAt ℂ (fun u : ℂ ↦ u) (t : ℂ)).zpow (m := k)
          (Or.inl ht0)
      have hd_kap : DifferentiableAt ℂ κ (t : ℂ) :=
        hκ_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds ht_slit)
      exact (hd_pow.mul hd_kap).continuousAt.comp_continuousWithinAt
        Complex.continuous_ofReal.continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hmaj : IntegrableOn (fun t : ℝ ↦ C / (1 + t) ^ 2) (Set.Ioi (0 : ℝ)) := by
    have h0 : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
    have hpre : (fun t : ℝ ↦ t + 1) ⁻¹' Set.Ioi 1 = Set.Ioi 0 := by ext t; simp [Set.mem_Ioi]
    have hmp := (measurePreserving_add_right volume (1 : ℝ)).integrableOn_comp_preimage
      (measurableEmbedding_addRight (1 : ℝ)) (f := fun u : ℝ ↦ u ^ (-2 : ℝ)) (s := Set.Ioi 1)
    rw [hpre] at hmp
    have h1' : IntegrableOn (fun t : ℝ ↦ (t + 1) ^ (-2 : ℝ)) (Set.Ioi (0 : ℝ)) := hmp.mpr h0
    have h1 : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-2 : ℝ)) (Set.Ioi (0 : ℝ)) :=
      h1'.congr_fun (fun t _ ↦ by rw [add_comm]) measurableSet_Ioi
    exact (h1.const_mul C).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      have ht1 : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
      dsimp only
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht1.le, Real.rpow_natCast,
        div_eq_mul_inv])
  refine hmaj.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  simpa [Real.norm_of_nonneg ht_pos.le] using
    hbd (t : ℂ) (Complex.ofReal_mem_openSector ht_pos (by positivity))

/-- Integrability of $t^k \kappa(t)/(1 + t q z)$ on $(0, \infty)$ for $z$ in the slit plane. -/
lemma integrableOn_Ioi_zpow_kappa_div_one_add {q : ℝ} (hq0 : 0 < q) {κ : ℂ → ℂ} {k : ℤ}
    (hκ_diff : DifferentiableOn ℂ κ Complex.slitPlane)
    (hκ_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ Complex.openSector (Real.pi / 2),
      ‖w ^ k * κ w‖ ≤ C / (1 + ‖w‖) ^ 2)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ k * κ (t : ℂ) / (1 + (t : ℂ) * (q : ℂ) * z))
      (Set.Ioi (0 : ℝ)) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hqz_slit : (q : ℂ) * z ∈ Complex.slitPlane := by
    rcases hz with h | h
    · left; simpa using mul_pos hq0 h
    · right; simpa [hq0.ne'] using h
  have harg : |((q : ℂ) * z).arg| < Real.pi := by
    rw [Complex.mem_slitPlane_iff_arg] at hqz_slit
    refine lt_of_le_of_ne (Complex.abs_arg_le_pi _) fun h ↦ ?_
    rcases abs_eq Real.pi_pos.le |>.mp h with h1 | h1
    · exact hqz_slit.1 h1
    · linarith [Complex.neg_pi_lt_arg ((q : ℂ) * z)]
  set δ : ℝ := (Real.pi - |((q : ℂ) * z).arg|) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ : δ < Real.pi := by dsimp [δ]; linarith [abs_nonneg ((q : ℂ) * z).arg]
  have hsin_pos : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hbase : IntegrableOn (fun t : ℝ ↦ ‖(t : ℂ) ^ k * κ (t : ℂ)‖) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_zpow_kappa hκ_diff hκ_bd).norm
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ k * κ (t : ℂ) / (1 + (t : ℂ) * (q : ℂ) * z))
      (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn
        (fun t : ℝ ↦ (t : ℂ) ^ k * κ (t : ℂ) / (1 + (t : ℂ) * (q : ℂ) * z))
        (Set.Ioi 0) := by
      intro t ht
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      have ht_slit : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using ht_pos)
      have ht0 : (t : ℂ) ≠ 0 := Complex.slitPlane_ne_zero ht_slit
      have hd_pow : DifferentiableAt ℂ (fun u : ℂ ↦ u ^ k) (t : ℂ) :=
        (differentiableAt_fun_id : DifferentiableAt ℂ (fun u : ℂ ↦ u) (t : ℂ)).zpow (m := k)
          (Or.inl ht0)
      have hd_kap : DifferentiableAt ℂ κ (t : ℂ) :=
        hκ_diff.differentiableAt (Complex.isOpen_slitPlane.mem_nhds ht_slit)
      have hden_ne : 1 + (t : ℂ) * (q : ℂ) * z ≠ 0 := by
        have hmem : (t : ℂ) * (q : ℂ) * z ∈ Complex.openSector (Real.pi - δ) := by
          rw [mul_assoc, Complex.ofReal_mul_mem_openSector_iff ht_pos]
          exact Complex.mem_openSector_iff.mpr ⟨mul_ne_zero hq_ne hz0, by dsimp [δ]; linarith⟩
        have hlow := one_add_mul_lower_bound_of_mem_openSector hδ0 hδ hmem
        intro h0; rw [h0, norm_zero] at hlow; linarith
      exact ((hd_pow.mul hd_kap).div
        ((differentiableAt_const (1 : ℂ)).add
          (((differentiableAt_fun_id : DifferentiableAt ℂ (fun u : ℂ ↦ u) (t : ℂ)).mul_const
            (q : ℂ)).mul_const z))
        hden_ne).continuousAt.comp_continuousWithinAt
        Complex.continuous_ofReal.continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine (hbase.const_mul (Real.sin (δ / 2))⁻¹).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  have hmem : (t : ℂ) * (q : ℂ) * z ∈ Complex.openSector (Real.pi - δ) := by
    rw [mul_assoc, Complex.ofReal_mul_mem_openSector_iff ht_pos]
    exact Complex.mem_openSector_iff.mpr ⟨mul_ne_zero hq_ne hz0, by dsimp [δ]; linarith⟩
  have hlow := one_add_mul_lower_bound_of_mem_openSector hδ0 hδ hmem
  rw [norm_div, div_eq_mul_inv, mul_comm _ ‖1 + (t : ℂ) * (q : ℂ) * z‖⁻¹]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hsin_pos hlow) (norm_nonneg _)

end KernelAndRayHelpers


end Papers.arxiv_2611_12688
