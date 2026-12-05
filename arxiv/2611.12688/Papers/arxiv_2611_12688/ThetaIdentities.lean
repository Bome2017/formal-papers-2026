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

import PaperLib.NumberTheory.ModularForms.JacobiTheta.TripleProduct
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Theta Function, Kernel, and $\mathcal{P}_q$ Identities

Formalizes the analytic identities `\eqref{Eq}`, `\eqref{Thetaq}`, `\eqref{Fprop}`,
`\eqref{Eqab}`, `\eqref{defPq}`, and `\eqref{Pq}` monodromy for $\mathrm{E}_q$, $\theta_q$,
$\kappa_E$, $\kappa_\theta$, and $\mathcal{P}_q$ in `arXiv:2611.12688v1` (§1.1, §2.1, App. A).
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Set
open scoped Real

/-! ### Core Kernels, $\theta_q$ Functional Equations, and Weight Moments (§1.1, §2.1) -/

section CoreKernels

private lemma log_div_ofReal_pos {t : ℂ} (ht : t ≠ 0) {r : ℝ} (hr : 0 < r) :
    Complex.log (t / (r : ℂ)) = Complex.log t - (Real.log r : ℂ) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have harg : (t / (r : ℂ)).arg = t.arg := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.arg_real_mul t (inv_pos.mpr hr)]
  apply Complex.ext
  · simp only [Complex.log_re, Complex.sub_re, Complex.ofReal_re, norm_div,
      Complex.norm_of_nonneg hr.le, Real.log_div (norm_ne_zero_iff.mpr ht) hr.ne']
  · simp only [Complex.log_im, Complex.sub_im, Complex.ofReal_im, sub_zero, harg]

private lemma log_ofReal_pos_mul {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : t ≠ 0) :
    Complex.log ((r : ℂ) * t) = (Real.log r : ℂ) + Complex.log t := by
  have h := log_div_ofReal_pos ht (inv_pos.mpr hr)
  rw [Complex.ofReal_inv, div_inv_eq_mul, mul_comm] at h
  rw [h, Real.log_inv, Complex.ofReal_neg, sub_neg_eq_add, add_comm]

private lemma log_sqrt_of_pos {q : ℝ} (hq : 0 < q) :
    Complex.log (Real.sqrt q : ℂ) = (Real.log q : ℂ) / 2 := by
  rw [← Complex.ofReal_log (Real.sqrt_nonneg q), Real.sqrt_eq_rpow,
    Real.log_rpow hq, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

private lemma log_q_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    (Real.log q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hq0 hq1)

private lemma int_mul_pred_div_two_cast (n : ℤ) :
    ((n * (n - 1) / 2 : ℤ) : ℂ) * 2 = (n : ℂ) * ((n : ℂ) - 1) := by
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  have hdiv : n * (n - 1) / 2 = m := by omega
  have hc : ((n * (n - 1) : ℤ) : ℂ) = ((m + m : ℤ) : ℂ) := congrArg Int.cast hm
  rw [hdiv]; push_cast at hc ⊢; linear_combination -hc

/-- Alternative form `\eqref{Eq}`: for $0 < q \ne 1$ and $t \ne 0$,
$\mathrm{E}_q(t) = q^{1/8} t^{-1/2} \exp((\ln t)^2 / (2 \ln q))$. -/
theorem qExpKernel_eq_inv_sqrt {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {t : ℂ} (ht : t ≠ 0) :
    qExpKernel q t =
      (q : ℂ) ^ (1 / 8 : ℂ) * t ^ (-1 / 2 : ℂ) *
        Complex.exp (Complex.log t ^ 2 / (2 * (Real.log q : ℂ))) := by
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero hq0 hq1
  rw [qExpKernel_def, log_div_ofReal_pos ht (Real.sqrt_pos.mpr hq0), Real.log_sqrt hq0.le,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  have halg : (Complex.log t - (Real.log q : ℂ) / 2) ^ 2 / (2 * (Real.log q : ℂ)) =
      (1 / 8 : ℂ) * (Real.log q : ℂ) + (-1 / 2 : ℂ) * Complex.log t +
        Complex.log t ^ 2 / (2 * (Real.log q : ℂ)) := by
    field_simp [hlogq]; ring
  rw [halg, Complex.exp_add, Complex.exp_add, Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr hq0.ne'), Complex.cpow_def_of_ne_zero ht,
    ← Complex.ofReal_log hq0.le]
  ring_nf

/-- Reflection `\eqref{Fprop}` for $\mathrm{E}_q$: $\mathrm{E}_q(t^{-1}) = t\,\mathrm{E}_q(t)$
on the slit plane. -/
theorem qExpKernel_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {t : ℂ}
    (ht : t ∈ Complex.slitPlane) :
    qExpKernel q t⁻¹ = t * qExpKernel q t := by
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero hq0 hq1
  have ht0 : t ≠ 0 := Complex.slitPlane_ne_zero ht
  have hsr : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  rw [qExpKernel_def, qExpKernel_def, log_div_ofReal_pos (inv_ne_zero ht0) hsr,
    log_div_ofReal_pos ht0 hsr, Complex.log_inv _ (Complex.mem_slitPlane_iff_arg.mp ht).1,
    Real.log_sqrt hq0.le, Complex.ofReal_div, Complex.ofReal_ofNat]
  have halg : (-Complex.log t - (Real.log q : ℂ) / 2) ^ 2 / (2 * (Real.log q : ℂ)) =
      Complex.log t + (Complex.log t - (Real.log q : ℂ) / 2) ^ 2 / (2 * (Real.log q : ℂ)) := by
    field_simp [hlogq]; ring
  rw [halg, Complex.exp_add, Complex.exp_log ht0]

/-- Shift relation `\eqref{Fprop}` for $\mathrm{E}_q$: for $0 < q \ne 1$, $n \in \mathbb{Z}$, and
$t \ne 0$, $\mathrm{E}_q(q^n t) = t^n q^{n(n-1)/2} \mathrm{E}_q(t)$. -/
theorem qExpKernel_qpow_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℤ)
    {t : ℂ} (ht : t ≠ 0) :
    qExpKernel q ((q : ℂ) ^ n * t) =
      t ^ n * (q : ℂ) ^ (n * (n - 1) / 2) * qExpKernel q t := by
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero hq0 hq1
  have hsr : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hqn : 0 < q ^ n := zpow_pos hq0 n
  have hmul : (q : ℂ) ^ n * t / (Real.sqrt q : ℂ) =
      ((q ^ n : ℝ) : ℂ) * (t / (Real.sqrt q : ℂ)) := by
    push_cast; ring
  rw [qExpKernel_def, qExpKernel_def, hmul,
    log_ofReal_pos_mul hqn (div_ne_zero ht (Complex.ofReal_ne_zero.mpr hsr.ne')),
    Real.log_zpow, Complex.ofReal_mul, Complex.ofReal_intCast,
    log_div_ofReal_pos ht hsr, Real.log_sqrt hq0.le, Complex.ofReal_div, Complex.ofReal_ofNat]
  have halg : ((n : ℂ) * (Real.log q : ℂ) + (Complex.log t - (Real.log q : ℂ) / 2)) ^ 2 /
        (2 * (Real.log q : ℂ)) =
      (n : ℂ) * Complex.log t + ((n * (n - 1) / 2 : ℤ) : ℂ) * (Real.log q : ℂ) +
        (Complex.log t - (Real.log q : ℂ) / 2) ^ 2 / (2 * (Real.log q : ℂ)) := by
    have hcast : ((n * (n - 1) / 2 : ℤ) : ℂ) = (n : ℂ) * ((n : ℂ) - 1) / 2 := by
      rw [← int_mul_pred_div_two_cast n]; ring
    rw [hcast]
    field_simp [hlogq]
    ring
  rw [halg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_log ht,
    Complex.exp_int_mul, ← Complex.ofReal_exp, Real.exp_log hq0]

/-- Inversion symmetry $\mathrm{E}_q(q / w) = \mathrm{E}_q(w)$ on the slit plane. -/
theorem qExpKernel_q_div {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {w : ℂ}
    (hw : w ∈ Complex.slitPlane) :
    qExpKernel q ((q : ℂ) / w) = qExpKernel q w := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hqw : (q : ℂ) / w = ((q : ℂ) ^ (-1 : ℤ) * w)⁻¹ := by
    rw [zpow_neg_one]; field_simp [Complex.ofReal_ne_zero.mpr hq0.ne', hw0]
  have hqw_slit : ((q : ℂ) ^ (-1 : ℤ) * w) ∈ Complex.slitPlane := by
    rw [zpow_neg_one, ← Complex.ofReal_inv]
    rcases hw with h | h
    · left; simpa using mul_pos (inv_pos.mpr hq0) h
    · right; simpa [hq0.ne'] using h
  rw [hqw, qExpKernel_inv hq0 hq1 hqw_slit, qExpKernel_qpow_mul hq0 hq1 (-1) hw0]
  have hexp : ((-1 : ℤ) * ((-1 : ℤ) - 1) / 2 : ℤ) = 1 := by norm_num
  rw [zpow_neg_one, hexp, zpow_one]
  field_simp [Complex.ofReal_ne_zero.mpr hq0.ne', hw0]

/-- Logarithmic-cover product ratio identity `\eqref{Eqab}` unconditionally on $\mathbb{C}$. -/
theorem qExpKernelLog_ratio {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (wa wb wt : ℂ) :
    qExpKernelLog q (wa + wt) * qExpKernelLog q (wb + wt) /
        (qExpKernelLog q wt * qExpKernelLog q (wa + wb + wt)) =
      Complex.exp (-wa * wb / (Real.log q : ℂ)) := by
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero hq0 hq1
  rw [qExpKernelLog_def, qExpKernelLog_def, qExpKernelLog_def, qExpKernelLog_def,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  field_simp [hlogq]
  ring

/-- Product ratio `\eqref{Eqab}` for $\mathrm{E}_q$: for $0 < q \ne 1$, $a, b > 0$, and $t \ne 0$,
$\frac{\mathrm{E}_q(a t)\mathrm{E}_q(b t)}{\mathrm{E}_q(t)\mathrm{E}_q(a b t)} =
\exp(-\ln a \ln b / \ln q)$. -/
theorem qExpKernel_ratio {q a b : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (ha : 0 < a) (hb : 0 < b)
    {t : ℂ} (ht : t ≠ 0) :
    qExpKernel q ((a : ℂ) * t) * qExpKernel q ((b : ℂ) * t) /
        (qExpKernel q t * qExpKernel q ((a : ℂ) * (b : ℂ) * t)) =
      Complex.exp (-(Real.log a : ℂ) * (Real.log b : ℂ) / (Real.log q : ℂ)) := by
  have hsr : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hts : t / (Real.sqrt q : ℂ) ≠ 0 := div_ne_zero ht (Complex.ofReal_ne_zero.mpr hsr.ne')
  have h1 : (a : ℂ) * t / (Real.sqrt q : ℂ) = (a : ℂ) * (t / (Real.sqrt q : ℂ)) := by ring
  have h2 : (b : ℂ) * t / (Real.sqrt q : ℂ) = (b : ℂ) * (t / (Real.sqrt q : ℂ)) := by ring
  have h3 : (a : ℂ) * (b : ℂ) * t / (Real.sqrt q : ℂ) =
      ((a * b : ℝ) : ℂ) * (t / (Real.sqrt q : ℂ)) := by push_cast; ring
  have hlog : ∀ u : ℂ, qExpKernel q u =
      Complex.exp ((Complex.log (u / (Real.sqrt q : ℂ))) ^ 2 / (2 * (Real.log q : ℂ))) :=
    fun u ↦ qExpKernel_def q u
  rw [hlog, hlog, hlog, hlog, h1, h2, h3, log_ofReal_pos_mul ha hts, log_ofReal_pos_mul hb hts,
    log_ofReal_pos_mul (mul_pos ha hb) hts, Real.log_mul ha.ne' hb.ne', Complex.ofReal_add]
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero hq0 hq1
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  field_simp [hlogq]
  ring

/-- Logarithmic-cover reflection `qExpKernelLog q (-w) = exp w * qExpKernelLog q w`. -/
theorem qExpKernelLog_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (w : ℂ) :
    qExpKernelLog q (-w) = Complex.exp w * qExpKernelLog q w := by
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero hq0 hq1
  rw [qExpKernelLog_def, qExpKernelLog_def, log_sqrt_of_pos hq0, ← Complex.exp_add]
  congr 1
  field_simp [hlogq]; ring

/-- Logarithmic-cover shift by `n * log q`. -/
theorem qExpKernelLog_add_int_mul_log {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (n : ℤ) (w : ℂ) :
    qExpKernelLog q (w + (n : ℂ) * (Real.log q : ℂ)) =
      Complex.exp ((n : ℂ) * w) * (q : ℂ) ^ (n * (n - 1) / 2) * qExpKernelLog q w := by
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero hq0 hq1
  rw [qExpKernelLog_def, qExpKernelLog_def, log_sqrt_of_pos hq0]
  have halg : (w + (n : ℂ) * (Real.log q : ℂ) - (Real.log q : ℂ) / 2) ^ 2 /
        (2 * (Real.log q : ℂ)) =
      (n : ℂ) * w + ((n * (n - 1) / 2 : ℤ) : ℂ) * (Real.log q : ℂ) +
        (w - (Real.log q : ℂ) / 2) ^ 2 / (2 * (Real.log q : ℂ)) := by
    have hcast : ((n * (n - 1) / 2 : ℤ) : ℂ) = (n : ℂ) * ((n : ℂ) - 1) / 2 := by
      rw [← int_mul_pred_div_two_cast n]; ring
    rw [hcast]
    field_simp [hlogq]
    ring
  rw [halg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul,
    ← Complex.ofReal_exp, Real.exp_log hq0]

/-- Monodromy Eq. (1276) for `qExpKernelLog`:
$\mathrm{E}_q(e^{w + 2\pi i}) / \mathrm{E}_q(e^w) = -\hat{q}^{-1} e^{2\pi i w / \ln q}$. -/
theorem qExpKernelLog_monodromy {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (w : ℂ) :
    qExpKernelLog q (w + 2 * Real.pi * Complex.I) / qExpKernelLog q w =
      -(qHat q : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * w / (Real.log q : ℂ)) := by
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero hq0 hq1
  rw [qExpKernelLog_def, qExpKernelLog_def, log_sqrt_of_pos hq0, ← Complex.exp_sub, qHat_def,
    Complex.ofReal_exp, ← Complex.exp_neg]
  have hpi : -(1 : ℂ) = Complex.exp (-(Real.pi * Complex.I)) := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [show -(Complex.exp (-((2 * Real.pi ^ 2 / Real.log q : ℝ) : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * w / (Real.log q : ℂ)) =
      Complex.exp (-(Real.pi * Complex.I)) *
        Complex.exp (-((2 * Real.pi ^ 2 / Real.log q : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * w / (Real.log q : ℂ)) by
      rw [← hpi]; ring,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hlogq]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination 16 * (Real.pi : ℂ) ^ 2 * hI

/-- Jacobi triple product series `\eqref{Thetaq}` for `qThetaFn`: for $\lVert q \rVert < 1$ and
$t \ne 0$, $\theta_q(t) = \sum_{n \in \mathbb{Z}} q^{n(n-1)/2} t^n$. -/
theorem qThetaFn_eq_tsum {q t : ℂ} (hq : ‖q‖ < 1) (ht : t ≠ 0) :
    qThetaFn q t = ∑' n : ℤ, q ^ (n * (n - 1) / 2) * t ^ n := by
  rw [qThetaFn_def]
  rcases eq_or_ne q 0 with rfl | hq0
  · simp only [TauCeti.qPochhammerInf_zero_left, one_mul,
      TauCeti.qTheta_eq_mul_tprod_mul_tprod (by norm_num : ‖(0 : ℂ)‖ < 1) (-t),
      zero_pow (Nat.succ_ne_zero _), zero_mul, sub_zero, tprod_one, mul_one, sub_neg_eq_add]
    have hsum : (∑' n : ℤ, (0 : ℂ) ^ (n * (n - 1) / 2) * t ^ n) =
        ∑ n ∈ ({0, 1} : Finset ℤ), (0 : ℂ) ^ (n * (n - 1) / 2) * t ^ n := by
      refine tsum_eq_sum fun n hn ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hne : n * (n - 1) / 2 ≠ 0 := by
        obtain ⟨hn0, hn1⟩ := hn
        rcases le_or_gt n (-1) with h | h
        · have : n * (n - 1) ≥ 2 := by nlinarith
          omega
        · have : n ≥ 2 := by omega
          have : n * (n - 1) ≥ 2 := by nlinarith
          omega
      rw [zero_zpow _ hne, zero_mul]
    rw [hsum, Finset.sum_pair (by decide)]
    simp
  · set x : ℂ := Complex.exp (Complex.log q / 2)
    set y : ℂ := Complex.exp ((Complex.log t + Complex.log q / 2) / 2)
    have hx2 : x ^ 2 = q := by
      dsimp [x]; rw [← Complex.exp_nat_mul]
      simp only [Nat.cast_ofNat]
      rw [mul_div_cancel₀ _ (by norm_num), Complex.exp_log hq0]
    have hy2 : y ^ 2 = x * t := by
      dsimp [x, y]; rw [← Complex.exp_nat_mul]
      simp only [Nat.cast_ofNat]
      rw [show (2 : ℂ) * ((Complex.log t + Complex.log q / 2) / 2) =
          Complex.log q / 2 + Complex.log t by ring, Complex.exp_add, Complex.exp_log ht]
    have hxnorm : ‖x‖ < 1 := by
      have : ‖x‖ ^ 2 < 1 := by rw [← norm_pow, hx2]; exact hq
      nlinarith [norm_nonneg x]
    have hy0 : y ≠ 0 := Complex.exp_ne_zero _
    have htp := Complex.jacobi_triple_product hxnorm hy0
    have hprod : TauCeti.qPochhammerInf q q * TauCeti.qTheta q (-t) =
        t * ∏' m : ℕ, (1 - x ^ (2 * (m + 1))) * (1 + x ^ (2 * m + 1) * y ^ 2) *
          (1 + x ^ (2 * m + 1) / y ^ 2) := by
      have hx0 : x ≠ 0 := Complex.exp_ne_zero _
      have h1 : ∀ m : ℕ, 1 - x ^ (2 * (m + 1)) = 1 - q ^ (m + 1) := fun m ↦ by
        rw [pow_mul, hx2]
      have h2 : ∀ m : ℕ, 1 + x ^ (2 * m + 1) * y ^ 2 = 1 - q ^ (m + 1) * (-t) := fun m ↦ by
        rw [pow_add, pow_mul, hx2, pow_one, hy2]
        calc 1 + q ^ m * x * (x * t) = 1 + q ^ m * (x ^ 2) * t := by ring
          _ = 1 - q ^ (m + 1) * (-t) := by rw [hx2, pow_succ]; ring
      have h3 : ∀ m : ℕ, 1 + x ^ (2 * m + 1) / y ^ 2 = 1 - q ^ m * (-t)⁻¹ := fun m ↦ by
        rw [pow_add, pow_mul, hx2, pow_one, hy2, mul_comm (q ^ m) x, mul_div_mul_left _ _ hx0]
        ring
      simp_rw [h1, h2, h3]
      have hm0 : Multipliable fun m : ℕ ↦ 1 - q ^ (m + 1) := by
        have h := TauCeti.multipliable_one_sub_pow_mul hq (1 : ℂ)
        simp only [mul_one] at h
        exact h
      have hm1 : Multipliable fun m : ℕ ↦ 1 - q ^ (m + 1) * (-t) :=
        TauCeti.multipliable_one_sub_pow_mul hq (-t)
      have hm2 : Multipliable fun m : ℕ ↦ 1 - q ^ m * (-t)⁻¹ := by
        have hs : Summable fun m : ℕ ↦ ‖-(q ^ m * (-t)⁻¹)‖ :=
          ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right ‖(-t)⁻¹‖).congr
            fun m ↦ by rw [norm_neg, norm_mul, norm_pow]
        simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable hs
      have hq_prod : TauCeti.qPochhammerInf q q = ∏' m : ℕ, (1 - q ^ (m + 1)) := by
        have ht1 :
            Tendsto (fun N : ℕ ↦ (1 - q) * ∏ n ∈ Finset.range N, (1 - q ^ (n + 1) * q))
              atTop (nhds (TauCeti.qPochhammerInf q q)) := by
          rw [TauCeti.qPochhammerInf_def]
          exact (TauCeti.multipliable_one_sub_pow_mul hq q).tendsto_prod_tprod_nat.const_mul
            (1 - q)
        have ht2 : Tendsto (fun N : ℕ ↦ ∏ m ∈ Finset.range (N + 1), (1 - q ^ (m + 1)))
            atTop (nhds (∏' m : ℕ, (1 - q ^ (m + 1)))) :=
          hm0.tendsto_prod_tprod_nat.comp (tendsto_add_atTop_nat 1)
        have heq : (fun N : ℕ ↦ (1 - q) * ∏ n ∈ Finset.range N, (1 - q ^ (n + 1) * q)) =
            fun N : ℕ ↦ ∏ m ∈ Finset.range (N + 1), (1 - q ^ (m + 1)) := by
          ext N
          rw [Finset.prod_range_succ', pow_one, mul_comm (∏ x ∈ Finset.range N, _)]
          refine congrArg ((1 - q) * ·) (Finset.prod_congr rfl fun n _ ↦ ?_)
          rw [pow_succ', mul_comm q (q ^ n)]; ring
        rw [heq] at ht1
        exact tendsto_nhds_unique ht1 ht2
      have hp2 : (∏' m : ℕ, (1 - q ^ m * (-t)⁻¹)) =
          (1 - (-t)⁻¹) * ∏' m : ℕ, (1 - q ^ (m + 1) * (-t)⁻¹) := by
        have ht1 : Tendsto (fun N : ℕ ↦ ∏ m ∈ Finset.range (N + 1), (1 - q ^ m * (-t)⁻¹))
            atTop (nhds (∏' m : ℕ, (1 - q ^ m * (-t)⁻¹))) :=
          hm2.tendsto_prod_tprod_nat.comp (tendsto_add_atTop_nat 1)
        have ht2 : Tendsto (fun N : ℕ ↦ (1 - (-t)⁻¹) *
              ∏ m ∈ Finset.range N, (1 - q ^ (m + 1) * (-t)⁻¹))
            atTop (nhds ((1 - (-t)⁻¹) * ∏' m : ℕ, (1 - q ^ (m + 1) * (-t)⁻¹))) :=
          (TauCeti.multipliable_one_sub_pow_mul hq (-t)⁻¹).tendsto_prod_tprod_nat.const_mul
            (1 - (-t)⁻¹)
        have heq : (fun N : ℕ ↦ ∏ m ∈ Finset.range (N + 1), (1 - q ^ m * (-t)⁻¹)) =
            fun N : ℕ ↦
              (1 - (-t)⁻¹) * ∏ m ∈ Finset.range N, (1 - q ^ (m + 1) * (-t)⁻¹) := by
          ext N
          rw [Finset.prod_range_succ', pow_zero, one_mul, mul_comm (∏ x ∈ Finset.range N, _)]
        rw [heq] at ht1
        exact tendsto_nhds_unique ht1 ht2
      rw [(hm0.mul hm1).tprod_mul hm2, hm0.tprod_mul hm1, ← hq_prod,
        TauCeti.qTheta_eq_mul_tprod_mul_tprod hq (-t), hp2]
      have hmul : t * (1 - (-t)⁻¹) = 1 - (-t) := by field_simp [ht]; ring
      calc TauCeti.qPochhammerInf q q *
            ((1 - -t) * ((∏' n : ℕ, (1 - q ^ (n + 1) * -t)) *
              ∏' n : ℕ, (1 - q ^ (n + 1) * (-t)⁻¹)))
          = TauCeti.qPochhammerInf q q * (∏' m : ℕ, (1 - q ^ (m + 1) * (-t))) *
              (t * (1 - (-t)⁻¹) * ∏' n : ℕ, (1 - q ^ (n + 1) * (-t)⁻¹)) := by
            rw [hmul]; ring
        _ = t * (TauCeti.qPochhammerInf q q * (∏' m : ℕ, (1 - q ^ (m + 1) * (-t))) *
              ((1 - (-t)⁻¹) * ∏' n : ℕ, (1 - q ^ (n + 1) * (-t)⁻¹))) := by ring
    rw [hprod, htp, ← tsum_mul_left]
    have hshift : (∑' n : ℤ, t * (x ^ (n.natAbs ^ 2) * y ^ (2 * n))) =
        ∑' k : ℤ, x ^ ((k - 1).natAbs ^ 2) * y ^ (2 * (k - 1)) * t := by
      refine (Equiv.subRight (1 : ℤ)).tsum_eq _ |>.symm.trans ?_
      refine tsum_congr fun k ↦ ?_
      change t * (x ^ ((k - 1).natAbs ^ 2) * y ^ (2 * (k - 1))) =
        x ^ ((k - 1).natAbs ^ 2) * y ^ (2 * (k - 1)) * t
      ring
    rw [hshift]
    refine tsum_congr fun k ↦ ?_
    have hy2n : y ^ (2 * (k - 1)) = (x * t) ^ (k - 1) := by
      rw [show (2 : ℤ) * (k - 1) = (k - 1) * ((2 : ℕ) : ℤ) by ring, zpow_mul',
        zpow_natCast, hy2]
    have hpow : x ^ ((k - 1).natAbs ^ 2) * (x * t) ^ (k - 1) * t =
        q ^ (k * (k - 1) / 2) * t ^ k := by
      have hx_ne : x ≠ 0 := Complex.exp_ne_zero _
      rw [mul_zpow, ← zpow_natCast x]
      have hreord : x ^ (((k - 1).natAbs ^ 2 : ℕ) : ℤ) * (x ^ (k - 1) * t ^ (k - 1)) * t =
          (x ^ (((k - 1).natAbs ^ 2 : ℕ) : ℤ) * x ^ (k - 1)) * (t ^ (k - 1) * t) := by ring
      rw [hreord, ← zpow_add₀ hx_ne]
      have htk : t ^ (k - 1) * t = t ^ k := by
        rw [← zpow_add_one₀ ht, sub_add_cancel]
      have hnat : (((k - 1).natAbs ^ 2 : ℕ) : ℤ) + (k - 1) = 2 * (k * (k - 1) / 2) := by
        rw [Nat.cast_pow, Int.natAbs_sq]
        have hdiv : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
          obtain ⟨m, hm⟩ := Int.even_mul_pred_self k; omega
        rw [hdiv]; ring
      rw [hnat, show (2 : ℤ) * (k * (k - 1) / 2) = (k * (k - 1) / 2) * ((2 : ℕ) : ℤ) by ring,
        zpow_mul', zpow_natCast, hx2, htk]
    rw [hy2n, hpow]

/-- One-step shift `qThetaFn q (q * t) = t⁻¹ * qThetaFn q t`. -/
theorem qThetaFn_mul_q {q t : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ht : t ≠ 0) :
    qThetaFn q (q * t) = t⁻¹ * qThetaFn q t := by
  rw [qThetaFn_def, qThetaFn_def, show -(q * t) = q * (-t) by ring,
    TauCeti.qTheta_mul_left hq hq0 (neg_ne_zero.mpr ht)]
  ring

private lemma int_succ_mul_div_two (n : ℤ) :
    (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  have h1 : n * (n - 1) / 2 = m := by omega
  have h2 : (n + 1) * (n + 1 - 1) = 2 * (m + n) := by linarith
  omega

/-- Shift relation
`qThetaFn q (q ^ n * t) = t ^ (-n) * q ^ (-(n * (n - 1) / 2)) * qThetaFn q t`. -/
theorem qThetaFn_qpow_mul {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℤ)
    {t : ℂ} (ht : t ≠ 0) :
    qThetaFn q (q ^ n * t) =
      t ^ (-n) * q ^ (-(n * (n - 1) / 2)) * qThetaFn q t := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hk_ne : q ^ (k : ℤ) * t ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) ht
    have hinv : (q ^ (k : ℤ) * t)⁻¹ = q ^ (-(k : ℤ)) * t ^ (-1 : ℤ) := by
      rw [mul_inv, ← zpow_neg, ← zpow_neg_one]
    rw [show ((k : ℤ) + 1) = 1 + k by ring, zpow_add₀ hq0, zpow_one, mul_assoc,
      qThetaFn_mul_q hq hq0 hk_ne, ih, hinv,
      show (1 + (k : ℤ)) * (1 + (k : ℤ) - 1) / 2 =
        ((k : ℤ) + 1) * ((k : ℤ) + 1 - 1) / 2 by ring,
      int_succ_mul_div_two (k : ℤ), neg_add]
    calc q ^ (-(k : ℤ)) * t ^ (-1 : ℤ) *
          (t ^ (-(k : ℤ)) * q ^ (-((k : ℤ) * ((k : ℤ) - 1) / 2)) * qThetaFn q t)
        = (t ^ (-1 : ℤ) * t ^ (-(k : ℤ))) *
            (q ^ (-(k : ℤ)) * q ^ (-((k : ℤ) * ((k : ℤ) - 1) / 2))) * qThetaFn q t := by ring
      _ = t ^ (-((k : ℤ) + 1)) * q ^ (-((k : ℤ) * ((k : ℤ) - 1) / 2) + -(k : ℤ)) *
            qThetaFn q t := by
          rw [← zpow_add₀ ht, ← zpow_add₀ hq0,
            show (-1 : ℤ) + -(k : ℤ) = -((k : ℤ) + 1) by ring,
            add_comm (-(k : ℤ))]
      _ = _ := by ring
  | pred k ih =>
    set m : ℤ := -(k : ℤ) - 1
    have hm1 : m + 1 = -(k : ℤ) := by omega
    have hm_ne : q ^ m * t ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) ht
    have hstep := qThetaFn_mul_q hq hq0 hm_ne
    rw [← mul_assoc, ← zpow_one_add₀ hq0, add_comm 1 m, hm1] at hstep
    have hmul := congrArg ((q ^ m * t) * ·) hstep
    rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul, ih] at hmul
    rw [hmul.symm]
    have h1 : -(m * (m - 1) / 2) = m + -((-(k : ℤ)) * ((-(k : ℤ)) - 1) / 2) := by
      rw [← hm1, int_succ_mul_div_two m]; ring
    calc q ^ m * t *
          (t ^ (-(-(k : ℤ))) * q ^ (-(-(k : ℤ) * (-(k : ℤ) - 1) / 2)) * qThetaFn q t)
        = (t * t ^ (-(-(k : ℤ)))) *
            (q ^ m * q ^ (-(-(k : ℤ) * (-(k : ℤ) - 1) / 2))) * qThetaFn q t := by ring
      _ = _ := by
          rw [← zpow_one_add₀ ht, ← zpow_add₀ hq0, h1,
            show (1 : ℤ) + -(-(k : ℤ)) = -m by omega]

/-- Inversion identity `\eqref{Fprop}`: `qThetaFn q t⁻¹ = t⁻¹ * qThetaFn q t`. -/
theorem qThetaFn_inv {q t : ℂ} (hq : ‖q‖ < 1) (ht : t ≠ 0) :
    qThetaFn q t⁻¹ = t⁻¹ * qThetaFn q t := by
  rw [qThetaFn_eq_tsum hq (inv_ne_zero ht), qThetaFn_eq_tsum hq ht, ← tsum_mul_left]
  refine (Equiv.subLeft (1 : ℤ)).tsum_eq _ |>.symm.trans ?_
  refine tsum_congr fun n ↦ ?_
  have hexp : (1 - n) * (1 - n - 1) / 2 = n * (n - 1) / 2 := by
    have : (1 - n) * (1 - n - 1) = n * (n - 1) := by ring
    rw [this]
  have ht_pow : t⁻¹ * (q ^ (n * (n - 1) / 2) * t ^ n) =
      q ^ (n * (n - 1) / 2) * t ^ (n - 1) := by
    rw [← zpow_neg_one t]
    calc t ^ (-1 : ℤ) * (q ^ (n * (n - 1) / 2) * t ^ n)
        = q ^ (n * (n - 1) / 2) * (t ^ (-1 : ℤ) * t ^ n) := by ring
      _ = q ^ (n * (n - 1) / 2) * t ^ (n - 1) := by
          rw [← zpow_add₀ ht, show (-1 : ℤ) + n = n - 1 by ring]
  change q ^ ((1 - n) * (1 - n - 1) / 2) * (t⁻¹) ^ (1 - n) =
    t⁻¹ * (q ^ (n * (n - 1) / 2) * t ^ n)
  rw [ht_pow, hexp, inv_zpow', neg_sub]

/-- Symmetry `qThetaFn q (q / w) = qThetaFn q w` for $\lVert q \rVert < 1$, $q \ne 0$,
$w \ne 0$. -/
theorem qThetaFn_q_div {q w : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hw : w ≠ 0) :
    qThetaFn q (q / w) = qThetaFn q w := by
  rw [show q / w = (q ^ (-1 : ℤ) * w)⁻¹ by rw [zpow_neg_one]; field_simp [hq0, hw],
    qThetaFn_inv hq (mul_ne_zero (zpow_ne_zero _ hq0) hw),
    qThetaFn_qpow_mul hq hq0 (-1) hw]
  have h1 : -((-1 : ℤ) * ((-1 : ℤ) - 1) / 2) = -1 := by norm_num
  rw [h1, neg_neg, zpow_one, zpow_neg_one]
  field_simp [hq0, hw]

/-- Nonvanishing of `qThetaFn q t` when $\lVert q \rVert < 1$, $t \ne 0$, and $t \ne -q^k$ for
all $k \in \mathbb{Z}$. -/
theorem qThetaFn_ne_zero {q t : ℂ} (hq : ‖q‖ < 1) (_ht0 : t ≠ 0) (ht : ∀ k : ℤ, t ≠ -(q ^ k)) :
    qThetaFn q t ≠ 0 := by
  rw [qThetaFn_def]
  refine mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq) ?_
  exact TauCeti.qTheta_ne_zero hq fun k hk ↦ ht k (neg_eq_iff_eq_neg.mp hk)

/-- Nonvanishing of `qThetaFn (q : ℂ) t` on `Complex.slitPlane` for $0 < q < 1$. -/
theorem qThetaFn_ne_zero_of_slitPlane {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {t : ℂ} (ht : t ∈ Complex.slitPlane) :
    qThetaFn (q : ℂ) t ≠ 0 := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  refine qThetaFn_ne_zero hqnorm (Complex.slitPlane_ne_zero ht) fun k hk ↦ ?_
  have him : t.im = 0 := by
    rw [hk, ← Complex.ofReal_zpow, ← Complex.ofReal_neg, Complex.ofReal_im]
  have hre : t.re < 0 := by
    rw [hk, ← Complex.ofReal_zpow, ← Complex.ofReal_neg, Complex.ofReal_re]
    exact neg_lt_zero.mpr (zpow_pos hq0 k)
  rcases ht with h | h
  · linarith
  · exact absurd him h

/-- Reflection and shift `\eqref{Fprop}` for `kappaE`. -/
theorem kappaE_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {t : ℂ} (ht : t ∈ Complex.slitPlane) :
    kappaE q t⁻¹ = t * kappaE q t := by
  rw [kappaE_def, kappaE_def, qExpKernel_inv hq0 hq1.ne ht]; ring

theorem kappaE_qpow_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℤ) {t : ℂ} (ht : t ≠ 0) :
    kappaE q ((q : ℂ) ^ n * t) = t ^ n * (q : ℂ) ^ (n * (n - 1) / 2) * kappaE q t := by
  rw [kappaE_def, kappaE_def, qExpKernel_qpow_mul hq0 hq1.ne n ht]; ring

/-- Moment identity `\eqref{Fprop}` for `kappaE`: for $0 < q < 1$ and $n \in \mathbb{C}$,
$\int_0^\infty t^{n-1} \kappa_E(t)\,dt = q^{-n(n-1)/2}$. -/
theorem integral_kappaE_moment {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℂ) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (n - 1) * kappaE q (t : ℂ) =
      (q : ℂ) ^ (-(n * (n - 1) / 2)) := by
  have hlog_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  have hlog_ne : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_neg.ne
  let L : ℝ := Real.log q
  let b : ℝ := -1 / (2 * L)
  have hb_pos : 0 < b := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have hb_re : 0 < (b : ℂ).re := by simpa using hb_pos
  have him : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ Real.exp_pos u,
      fun ht ↦ ⟨Real.log t, Real.exp_log ht⟩⟩
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
    (fun t : ℝ ↦ (t : ℂ) ^ (n - 1) * kappaE q (t : ℂ))
  rw [him, Measure.restrict_univ] at hcov
  have heq : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (n - 1) * kappaE q (t : ℂ) =
      ((qNormConst q : ℂ) * Complex.exp (-(n * (n - 1) / 2) * (L : ℂ))) *
        ∫ u : ℝ, Complex.exp (-(b : ℂ) *
          (((u + (n.re - 1 / 2) * L : ℝ) : ℂ) + ((n.im * L : ℝ) : ℂ) * Complex.I) ^ 2) := by
    rw [hcov, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    rw [abs_of_pos hexp_pos, Complex.real_smul, kappaE_def, qExpKernel_def,
      log_div_ofReal_pos (Complex.ofReal_ne_zero.mpr hexp_pos.ne') (Real.sqrt_pos.mpr hq0),
      Real.log_sqrt hq0.le, Complex.ofReal_div, Complex.ofReal_ofNat,
      ← Complex.ofReal_log hexp_pos.le, Real.log_exp]
    have hpow : ((Real.exp u : ℂ) ^ (n - 1)) = Complex.exp ((n - 1) * (u : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne'),
        ← Complex.ofReal_log hexp_pos.le, Real.log_exp]
      ring_nf
    have hfac : (Real.exp u : ℂ) = Complex.exp (u : ℂ) := by rw [Complex.ofReal_exp]
    rw [hpow, hfac]
    have hL : ((n.re - 1 / 2) * L : ℝ) + ((n.im * L : ℝ) : ℂ) * Complex.I =
        (n - 1 / 2) * (L : ℂ) := by
      apply Complex.ext <;> simp [L]
    have hexp_eq : Complex.exp (u : ℂ) * (Complex.exp ((n - 1) * (u : ℂ)) *
          ((qNormConst q : ℂ) *
            Complex.exp (((u : ℂ) - (L : ℂ) / 2) ^ 2 / (2 * (L : ℂ))))) =
        (qNormConst q : ℂ) * Complex.exp (-(n * (n - 1) / 2) * (L : ℂ)) *
          Complex.exp (-(b : ℂ) * (((u + (n.re - 1 / 2) * L : ℝ) : ℂ) +
            ((n.im * L : ℝ) : ℂ) * Complex.I) ^ 2) := by
      rw [show (((u + (n.re - 1 / 2) * L : ℝ) : ℂ) + ((n.im * L : ℝ) : ℂ) * Complex.I) =
          (u : ℂ) + (((n.re - 1 / 2) * L : ℝ) + ((n.im * L : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, hL]
      rw [show Complex.exp (u : ℂ) * (Complex.exp ((n - 1) * (u : ℂ)) *
            ((qNormConst q : ℂ) *
              Complex.exp (((u : ℂ) - (L : ℂ) / 2) ^ 2 / (2 * (L : ℂ))))) =
          (qNormConst q : ℂ) * (Complex.exp (u : ℂ) * Complex.exp ((n - 1) * (u : ℂ)) *
            Complex.exp (((u : ℂ) - (L : ℂ) / 2) ^ 2 / (2 * (L : ℂ)))) by ring,
        ← Complex.exp_add, ← Complex.exp_add,
        mul_assoc (qNormConst q : ℂ), ← Complex.exp_add]
      congr 2
      have hb_eq : (b : ℂ) = -1 / (2 * (L : ℂ)) := by dsimp [b, L]; push_cast; rfl
      rw [hb_eq]
      dsimp [L]
      field_simp [hlog_ne]
      ring
    exact hexp_eq
  rw [heq, MeasureTheory.integral_add_right_eq_self (fun u : ℝ ↦
      Complex.exp (-(b : ℂ) * ((u : ℂ) + ((n.im * L : ℝ) : ℂ) * Complex.I) ^ 2))
      ((n.re - 1 / 2) * L),
    GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb_re (n.im * L)]
  have hpi_b : (Real.pi : ℂ) / (b : ℂ) = ((-2 * Real.pi * L : ℝ) : ℂ) := by
    dsimp [b, L]; push_cast; field_simp [hlog_ne]
  have hpos_rad : 0 < -2 * Real.pi * L := by
    have : -2 * Real.pi * L = 2 * Real.pi * (-L) := by ring
    rw [this]
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (neg_pos.mpr hlog_neg)
  have hhalf : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by norm_num
  rw [hpi_b, hhalf, ← Complex.ofReal_cpow hpos_rad.le]
  have hc_cancel : ((1 / Real.sqrt (-2 * Real.pi * L) : ℝ) : ℂ) *
      ((((-2 * Real.pi * L) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Complex.ofReal_mul,
      one_div_mul_cancel (Real.rpow_pos_of_pos hpos_rad _).ne', Complex.ofReal_one]
  calc ((qNormConst q : ℂ) * Complex.exp (-(n * (n - 1) / 2) * (L : ℂ))) *
        ((((-2 * Real.pi * L) ^ (1 / 2 : ℝ) : ℝ) : ℂ))
      = (((1 / Real.sqrt (-2 * Real.pi * L) : ℝ) : ℂ) *
          ((((-2 * Real.pi * L) ^ (1 / 2 : ℝ) : ℝ) : ℂ))) *
          Complex.exp (-(n * (n - 1) / 2) * (L : ℂ)) := by
        rw [qNormConst_def]; dsimp [L]; ring
    _ = Complex.exp (-(n * (n - 1) / 2) * (Real.log q : ℂ)) := by rw [hc_cancel, one_mul]
    _ = (q : ℂ) ^ (-(n * (n - 1) / 2)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne'),
          ← Complex.ofReal_log hq0.le, mul_comm]

/-- Reflection and shift `\eqref{Fprop}` for `kappaTheta`. -/
theorem kappaTheta_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {t : ℂ} (ht : t ≠ 0) :
    kappaTheta q t⁻¹ = t * kappaTheta q t := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  rw [kappaTheta_def, kappaTheta_def, qThetaFn_inv hqnorm ht, div_mul_eq_div_div_swap,
    div_inv_eq_mul]
  ring

theorem kappaTheta_qpow_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℤ)
    {t : ℂ} (ht : t ≠ 0) :
    kappaTheta q ((q : ℂ) ^ n * t) =
      t ^ n * (q : ℂ) ^ (n * (n - 1) / 2) * kappaTheta q t := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [kappaTheta_def, kappaTheta_def, qThetaFn_qpow_mul hqnorm hq_ne n ht, zpow_neg, zpow_neg,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, inv_inv, inv_inv]
  ring

private lemma norm_qThetaFn_pos_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ} (hx : 0 < x) :
    ‖TauCeti.qPochhammerInf (q : ℂ) q‖ ≤ ‖qThetaFn (q : ℂ) (x : ℂ)‖ := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  rw [qThetaFn_def, TauCeti.qTheta_eq_mul_tprod_mul_tprod hqnorm (-(x : ℂ)), norm_mul, norm_mul,
    norm_mul]
  have h1 : (1 : ℝ) ≤ ‖1 - -(x : ℂ)‖ := by
    rw [sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_of_nonneg
      (by linarith)]
    linarith
  have hprod_ge : ∀ a : ℝ, 0 < a →
      (1 : ℝ) ≤ ‖∏' n : ℕ, (1 + (q : ℂ) ^ (n + 1) * (a : ℂ))‖ := by
    intro a ha
    have hm : Multipliable fun n : ℕ ↦ (1 + (q : ℂ) ^ (n + 1) * (a : ℂ)) := by
      refine multipliable_one_add_of_summable ?_
      have hs : Summable fun n : ℕ ↦ q ^ (n + 1) * a :=
        (summable_geometric_of_lt_one hq0.le hq1).comp_injective Nat.succ_injective |>.mul_right a
      refine hs.congr fun n ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_of_nonneg hq0.le, Complex.norm_of_nonneg ha.le]
    have hp : Tendsto
          (fun s : Finset ℕ ↦ ‖∏ n ∈ s, (1 + (q : ℂ) ^ (n + 1) * (a : ℂ))‖) atTop
          (nhds ‖∏' n : ℕ, (1 + (q : ℂ) ^ (n + 1) * (a : ℂ))‖) :=
      (continuous_norm.tendsto _).comp hm.hasProd
    refine ge_of_tendsto hp (Filter.Eventually.of_forall fun s ↦ ?_)
    have hprod_eq : ‖∏ n ∈ s, (1 + (q : ℂ) ^ (n + 1) * (a : ℂ))‖ =
        ∏ n ∈ s, (1 + q ^ (n + 1) * a) := by
      rw [norm_prod]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      have hpos : 0 ≤ 1 + q ^ (n + 1) * a := by positivity
      simpa only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow]
        using Complex.norm_of_nonneg hpos
    rw [hprod_eq]
    have hge_prod : ∀ t : Finset ℕ, 1 ≤ ∏ n ∈ t, (1 + q ^ (n + 1) * a) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simp
      | cons j t hj ih =>
        rw [Finset.prod_cons]
        have hge1 : 1 ≤ 1 + q ^ (j + 1) * a := by linarith [mul_pos (pow_pos hq0 (j + 1)) ha]
        exact one_le_mul_of_one_le_of_one_le hge1 ih
    exact hge_prod s
  have hp1 : (1 : ℝ) ≤ ‖∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * -(x : ℂ))‖ := by
    simpa [sub_neg_eq_add] using hprod_ge x hx
  have hp2 : (1 : ℝ) ≤ ‖∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * (-(x : ℂ))⁻¹)‖ := by
    have hinv : (fun n : ℕ ↦ 1 - (q : ℂ) ^ (n + 1) * (-(x : ℂ))⁻¹) =
        fun n : ℕ ↦ 1 + (q : ℂ) ^ (n + 1) * ((x⁻¹ : ℝ) : ℂ) := by
      ext n; push_cast; ring
    rw [hinv]
    exact hprod_ge x⁻¹ (inv_pos.mpr hx)
  calc ‖TauCeti.qPochhammerInf (q : ℂ) q‖
      = ‖TauCeti.qPochhammerInf (q : ℂ) q‖ * (1 * (1 * 1)) := by ring
    _ ≤ ‖TauCeti.qPochhammerInf (q : ℂ) q‖ *
          (‖1 - -(x : ℂ)‖ * (‖∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * -(x : ℂ))‖ *
            ‖∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * (-(x : ℂ))⁻¹)‖)) := by gcongr
    _ = _ := by ring

/-- Moment identity `\eqref{Fprop}` for `kappaTheta`: for $0 < q < 1$ and $n \in \mathbb{Z}$,
$\int_0^\infty t^{n-1} \kappa_\theta(t)\,dt = q^{-n(n-1)/2}$. -/
theorem integral_kappaTheta_moment {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℤ) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (n - 1) * kappaTheta q (t : ℂ) =
      (q : ℂ) ^ (-(n * (n - 1) / 2)) := by
  have hlog_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  have hlog_ne : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_neg.ne
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  let f : ℝ → ℝ := fun u ↦ Real.exp (u * Real.log q)
  have hf_im : f '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi, f]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ Real.exp_pos _,
      fun ht ↦ ⟨Real.log t / Real.log q,
        by rw [div_mul_cancel₀ _ hlog_neg.ne, Real.exp_log ht]⟩⟩
  have hf_inj : InjOn f Set.univ := fun u _ v _ huv ↦
    mul_right_cancel₀ hlog_neg.ne (Real.exp_injective huv)
  have hf_deriv : ∀ u ∈ Set.univ,
      HasDerivWithinAt f (Real.log q * f u) Set.univ u := fun u _ ↦ by
    have h1 := ((hasDerivAt_id' u).mul_const (Real.log q)).exp
    convert h1.hasDerivWithinAt using 1
    dsimp [f]; ring
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    hf_deriv hf_inj (fun t : ℝ ↦ (t : ℂ) ^ (n - 1) * kappaTheta q (t : ℂ))
  rw [hf_im, Measure.restrict_univ] at hcov
  have hsub : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (n - 1) * kappaTheta q (t : ℂ) =
      ∫ u : ℝ, Complex.exp ((n : ℂ) * (u : ℂ) * (Real.log q : ℂ)) /
        qThetaFn (q : ℂ) (Complex.exp ((u : ℂ) * (Real.log q : ℂ))) := by
    rw [hcov]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have hfu_pos : 0 < f u := Real.exp_pos _
    have habs : |Real.log q * f u| = (-Real.log q) * f u := by
      rw [abs_mul, abs_of_neg hlog_neg, abs_of_pos hfu_pos]
    rw [habs, Complex.real_smul, kappaTheta_def]
    have hfu_c : (f u : ℂ) = Complex.exp ((u : ℂ) * (Real.log q : ℂ)) := by
      dsimp [f]; rw [Complex.ofReal_exp, Complex.ofReal_mul]
    have hpow : ((f u : ℂ) ^ (n - 1)) =
        Complex.exp (((n - 1 : ℤ) : ℂ) * ((u : ℂ) * (Real.log q : ℂ))) := by
      rw [hfu_c, ← Complex.exp_int_mul]
    rw [hpow, hfu_c]
    have hlog_cancel : (((-Real.log q) * f u : ℝ) : ℂ) =
        -(Real.log q : ℂ) * Complex.exp ((u : ℂ) * (Real.log q : ℂ)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_neg, hfu_c]
    rw [hlog_cancel]
    have hexp_mul : Complex.exp ((u : ℂ) * (Real.log q : ℂ)) *
        Complex.exp (((n - 1 : ℤ) : ℂ) * ((u : ℂ) * (Real.log q : ℂ))) =
        Complex.exp ((n : ℂ) * (u : ℂ) * (Real.log q : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (-(Real.log q : ℂ) * Complex.exp ((u : ℂ) * (Real.log q : ℂ))) *
          (Complex.exp (((n - 1 : ℤ) : ℂ) * ((u : ℂ) * (Real.log q : ℂ))) *
            ((-1 / (Real.log q : ℂ)) / qThetaFn (q : ℂ)
              (Complex.exp ((u : ℂ) * (Real.log q : ℂ)))))
        = ((-(Real.log q : ℂ)) * (-1 / (Real.log q : ℂ))) *
            ((Complex.exp ((u : ℂ) * (Real.log q : ℂ)) *
              Complex.exp (((n - 1 : ℤ) : ℂ) * ((u : ℂ) * (Real.log q : ℂ)))) /
              qThetaFn (q : ℂ) (Complex.exp ((u : ℂ) * (Real.log q : ℂ)))) := by ring
      _ = _ := by
          rw [show (-(Real.log q : ℂ)) * (-1 / (Real.log q : ℂ)) = 1 by field_simp [hlog_ne],
            one_mul, hexp_mul]
  let F : ℝ → ℂ := fun u ↦ Complex.exp ((n : ℂ) * (u : ℂ) * (Real.log q : ℂ)) /
    qThetaFn (q : ℂ) (Complex.exp ((u : ℂ) * (Real.log q : ℂ)))
  let g : ℤ → ℝ → ℂ := fun m r ↦ F (m + r)
  let c0 : ℝ := ‖TauCeti.qPochhammerInf (q : ℂ) q‖
  have hc0_pos : 0 < c0 :=
    norm_pos_iff.mpr (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqnorm hqnorm)
  have hterm_eq : ∀ m : ℤ, ∀ r : ℝ, g m r =
      (q : ℂ) ^ (-(n * (n - 1) / 2)) *
        ((q : ℂ) ^ ((m + n) * (m + n - 1) / 2) *
          (Complex.exp ((r : ℂ) * (Real.log q : ℂ))) ^ (m + n)) /
        qThetaFn (q : ℂ) (Complex.exp ((r : ℂ) * (Real.log q : ℂ))) := by
    intro m r
    dsimp [g, F]
    have hq_exp : Complex.exp (Real.log q : ℂ) = (q : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hq0]
    have harg : Complex.exp (((m + r : ℝ) : ℂ) * (Real.log q : ℂ)) =
        (q : ℂ) ^ m * Complex.exp ((r : ℂ) * (Real.log q : ℂ)) := by
      rw [Complex.ofReal_add, Complex.ofReal_intCast, add_mul, Complex.exp_add,
        Complex.exp_int_mul, hq_exp]
    have hnum : Complex.exp ((n : ℂ) * ((m + r : ℝ) : ℂ) * (Real.log q : ℂ)) =
        (q : ℂ) ^ (n * m) * (Complex.exp ((r : ℂ) * (Real.log q : ℂ))) ^ n := by
      rw [Complex.ofReal_add, Complex.ofReal_intCast, mul_add, add_mul, Complex.exp_add,
        show (n : ℂ) * (m : ℂ) * (Real.log q : ℂ) =
          ((n * m : ℤ) : ℂ) * (Real.log q : ℂ) by push_cast; ring,
        Complex.exp_int_mul, hq_exp,
        show (n : ℂ) * (r : ℂ) * (Real.log q : ℂ) =
          (n : ℂ) * ((r : ℂ) * (Real.log q : ℂ)) by ring,
        Complex.exp_int_mul]
    rw [harg, hnum, qThetaFn_qpow_mul hqnorm hq_ne m (Complex.exp_ne_zero _)]
    have hexp : n * m + m * (m - 1) / 2 = -(n * (n - 1) / 2) + (m + n) * (m + n - 1) / 2 := by
      obtain ⟨a, ha⟩ := Int.even_mul_pred_self m
      obtain ⟨b, hb⟩ := Int.even_mul_pred_self n
      obtain ⟨c, hc⟩ := Int.even_mul_pred_self (m + n)
      have hm' : m * (m - 1) / 2 = a := by omega
      have hn' : n * (n - 1) / 2 = b := by omega
      have hmn' : (m + n) * (m + n - 1) / 2 = c := by omega
      have h2 : 2 * (n * m + a) = 2 * (-b + c) := by linarith
      omega
    have he_ne : Complex.exp ((r : ℂ) * (Real.log q : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    rw [zpow_neg, zpow_neg, div_mul_eq_div_div_swap, div_mul_eq_div_div_swap, div_inv_eq_mul,
      div_inv_eq_mul]
    calc ((q : ℂ) ^ (n * m) * Complex.exp ((r : ℂ) * (Real.log q : ℂ)) ^ n /
            qThetaFn (q : ℂ) (Complex.exp ((r : ℂ) * (Real.log q : ℂ)))) *
          (q : ℂ) ^ (m * (m - 1) / 2) *
          Complex.exp ((r : ℂ) * (Real.log q : ℂ)) ^ m
        = ((q : ℂ) ^ (n * m) * (q : ℂ) ^ (m * (m - 1) / 2)) *
            (Complex.exp ((r : ℂ) * (Real.log q : ℂ)) ^ m *
              Complex.exp ((r : ℂ) * (Real.log q : ℂ)) ^ n) /
            qThetaFn (q : ℂ) (Complex.exp ((r : ℂ) * (Real.log q : ℂ))) := by ring
      _ = _ := by
          rw [← zpow_add₀ hq_ne, ← zpow_add₀ he_ne, hexp, zpow_add₀ hq_ne]; ring
  let C : ℝ := ‖(q : ℂ) ^ (-(n * (n - 1) / 2))‖ * c0⁻¹ * q⁻¹
  have hbound : ∀ m : ℤ, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      ‖g m r‖ ≤ C * (q ^ ((|m + n| * (|m + n| - 1)) / 2 : ℤ)) := by
    intro m r hr
    rw [hterm_eq m r, norm_div, norm_mul, norm_mul]
    have hden_ge :
        c0 ≤ ‖qThetaFn (q : ℂ) (Complex.exp ((r : ℂ) * (Real.log q : ℂ)))‖ := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
      exact norm_qThetaFn_pos_ge hq0 hq1 (Real.exp_pos _)
    have hr0 : 0 < r := hr.1
    have hr1 : r ≤ 1 := hr.2
    have hqr_norm : ‖Complex.exp ((r : ℂ) * (Real.log q : ℂ))‖ = q ^ r := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp,
        Complex.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_def_of_pos hq0, mul_comm]
    have hqr_lo : q ≤ q ^ r := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hr1
    have hqr_hi : q ^ r ≤ 1 := Real.rpow_le_one hq0.le hq1.le hr0.le
    have hpow_le : ‖(Complex.exp ((r : ℂ) * (Real.log q : ℂ))) ^ (m + n)‖ ≤
        q⁻¹ * q ^ (min (m + n) 0) := by
      rw [norm_zpow, hqr_norm]
      rcases le_or_gt 0 (m + n) with hk | hk
      · rw [min_eq_right hk, zpow_zero]
        lift (m + n) to ℕ using hk with k
        rw [zpow_natCast]
        have h1 : (q ^ r) ^ k ≤ 1 := pow_le_one₀ (Real.rpow_nonneg hq0.le r) hqr_hi
        have h2 : (1 : ℝ) ≤ q⁻¹ := (one_le_inv₀ hq0).mpr hq1.le
        linarith
      · rw [min_eq_left hk.le]
        have hpos_k : 0 ≤ -(m + n) := by omega
        lift -(m + n) to ℕ using hpos_k with k hk_eq
        have hkn : m + n = -(k : ℤ) := by omega
        rw [hkn, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
        have h1 : ((q ^ r) ^ k)⁻¹ ≤ (q ^ k)⁻¹ := by
          gcongr
        have h2 : (q ^ k)⁻¹ ≤ q⁻¹ * (q ^ k)⁻¹ :=
          le_mul_of_one_le_left (inv_nonneg.mpr (pow_nonneg hq0.le k))
            ((one_le_inv₀ hq0).mpr hq1.le)
        exact h1.trans h2
    have hq_exp : ((m + n) * (m + n - 1) / 2 : ℤ) + min (m + n) 0 ≥
        (|m + n| * (|m + n| - 1)) / 2 := by
      rcases le_or_gt 0 (m + n) with hk | hk
      · rw [min_eq_right hk, add_zero, abs_of_nonneg hk]
      · rw [min_eq_left hk.le, abs_of_neg hk]
        obtain ⟨a, ha⟩ := Int.even_mul_pred_self (m + n)
        have hdiv : (m + n) * (m + n - 1) / 2 = a := by omega
        have h1 : (-(m + n)) * (-(m + n) - 1) = (m + n) * (m + n - 1) + 2 * (m + n) := by ring
        omega
    have hq_norm2 : ‖(q : ℂ) ^ ((m + n) * (m + n - 1) / 2)‖ =
        q ^ ((m + n) * (m + n - 1) / 2) := by
      rw [norm_zpow, Complex.norm_of_nonneg hq0.le]
    rw [hq_norm2, div_eq_mul_inv]
    have hinv_den :
        ‖qThetaFn (q : ℂ) (Complex.exp ((r : ℂ) * (Real.log q : ℂ)))‖⁻¹ ≤ c0⁻¹ :=
      inv_anti₀ hc0_pos hden_ge
    have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hc0_pos.le))
      (inv_nonneg.mpr hq0.le)
    calc ‖(q : ℂ) ^ (-(n * (n - 1) / 2))‖ *
          (q ^ ((m + n) * (m + n - 1) / 2) *
            ‖Complex.exp ((r : ℂ) * (Real.log q : ℂ)) ^ (m + n)‖) *
          ‖qThetaFn (q : ℂ) (Complex.exp ((r : ℂ) * (Real.log q : ℂ)))‖⁻¹
        ≤ ‖(q : ℂ) ^ (-(n * (n - 1) / 2))‖ *
            (q ^ ((m + n) * (m + n - 1) / 2) * (q⁻¹ * q ^ min (m + n) 0)) * c0⁻¹ := by gcongr
      _ = C * (q ^ ((m + n) * (m + n - 1) / 2) * q ^ min (m + n) 0) := by dsimp [C]; ring
      _ = C * q ^ (((m + n) * (m + n - 1) / 2 : ℤ) + min (m + n) 0) := by
          rw [← zpow_add₀ hq0.ne']
      _ ≤ C * q ^ ((|m + n| * (|m + n| - 1)) / 2 : ℤ) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hq_exp) hC_nn
  have hsum_maj : Summable fun m : ℤ ↦ C * (q ^ ((|m + n| * (|m + n| - 1)) / 2 : ℤ)) := by
    have hbase : Summable fun k : ℤ ↦ q ^ (|k| - 1 : ℤ) := by
      have hgeom : Summable fun k : ℕ ↦ q ^ (k : ℤ) := by
        simpa [zpow_natCast] using summable_geometric_of_lt_one hq0.le hq1
      have hpos : Summable fun k : ℕ ↦ q ^ (|(k : ℤ)| - 1 : ℤ) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ zpow_nonneg hq0.le _) (fun k ↦ ?_)
          (hgeom.mul_left q⁻¹)
        rw [abs_of_nonneg (Int.natCast_nonneg k), sub_eq_add_neg, zpow_add₀ hq0.ne',
          zpow_neg_one, mul_comm]
      have hneg : Summable fun k : ℕ ↦ q ^ (|-(k : ℤ)| - 1 : ℤ) := by
        simpa [abs_neg] using hpos
      exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((hbase.comp_injective (add_left_injective n)).mul_left C)
    dsimp
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine zpow_le_zpow_right_of_le_one₀ hq0 hq1.le ?_
    have hk : 0 ≤ |m + n| := abs_nonneg _
    rcases le_or_gt |m + n| 1 with h01 | h2
    · have : |m + n| = 0 ∨ |m + n| = 1 := by omega
      rcases this with h | h <;> simp [h]
    · have : |m + n| * (|m + n| - 1) ≥ 2 * (|m + n| - 1) := by nlinarith
      omega
  have hF_cont : Continuous F := by
    have hqθ : Continuous
        (fun u : ℝ ↦ qThetaFn (q : ℂ) (Complex.exp ((u : ℂ) * (Real.log q : ℂ)))) := by
      have hd : DifferentiableOn ℂ (fun w : ℂ ↦ qThetaFn (q : ℂ) w) {0}ᶜ := by
        intro w hw
        have h1 : DifferentiableAt ℂ (fun t : ℂ ↦ TauCeti.qTheta (q : ℂ) (-t)) w :=
          ((TauCeti.differentiableOn_qTheta hqnorm (-w) (neg_ne_zero.mpr hw)).differentiableAt
            (isOpen_compl_singleton.mem_nhds (neg_ne_zero.mpr hw))).comp w
            (differentiableAt_id.neg)
        have h2 := (h1.const_mul (TauCeti.qPochhammerInf (q : ℂ) q)).differentiableWithinAt
          (s := {0}ᶜ)
        simpa only [funext (qThetaFn_def (q : ℂ))] using h2
      refine hd.continuousOn.comp_continuous (by fun_prop) fun u ↦ Complex.exp_ne_zero _
    refine Continuous.div (by fun_prop) hqθ fun u ↦ ?_
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
    have hge := norm_qThetaFn_pos_ge hq0 hq1 (Real.exp_pos (u * Real.log q))
    exact norm_pos_iff.mp (hc0_pos.trans_le hge)
  have hUnion : (⋃ m : ℤ, Set.Ioc (m : ℝ) (m + 1)) = Set.univ := by
    ext u; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
    refine ⟨⌈u⌉ - 1, ?_, ?_⟩
    · push_cast; linarith [Int.ceil_lt_add_one u]
    · push_cast; linarith [Int.le_ceil u]
  have hDisj :
      Pairwise fun i j : ℤ ↦
        Disjoint (Set.Ioc (i : ℝ) (i + 1)) (Set.Ioc (j : ℝ) (j + 1)) := by
    intro i j hij
    rw [Set.disjoint_iff]
    intro x ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
    rcases lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
      linarith
    · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
      linarith
  have hmeas : ∀ m : ℤ, MeasurableSet (Set.Ioc (m : ℝ) (m + 1)) := fun _ ↦ measurableSet_Ioc
  have hpre :
      ∀ m : ℤ, ((m : ℝ) + ·) ⁻¹' Set.Ioc (m : ℝ) (m + 1) = Set.Ioc (0 : ℝ) 1 := by
    intro m; ext r; simp only [Set.mem_preimage, Set.mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hshift_lint : ∀ m : ℤ,
      ∫⁻ u in Set.Ioc (m : ℝ) (m + 1), ‖F u‖ₑ =
        ∫⁻ r in Set.Ioc (0 : ℝ) 1, ‖g m r‖ₑ := by
    intro m
    have hmp := measurePreserving_add_left volume (m : ℝ)
    have h1 := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft (m : ℝ))
      (fun u ↦ ‖F u‖ₑ) (Set.Ioc (m : ℝ) (m + 1))
    rw [hpre] at h1
    simpa [g] using h1.symm
  have hshift_int : ∀ m : ℤ,
      ∫ u in Set.Ioc (m : ℝ) (m + 1), F u = ∫ r in Set.Ioc (0 : ℝ) 1, g m r := by
    intro m
    have hmp := measurePreserving_add_left volume (m : ℝ)
    have h1 := hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft (m : ℝ))
      F (Set.Ioc (m : ℝ) (m + 1))
    rw [hpre] at h1
    simpa [g] using h1.symm
  have hlint_finite : (∑' m : ℤ, ∫⁻ r in Set.Ioc (0 : ℝ) 1, ‖g m r‖ₑ) ≠ ⊤ := by
    have hle : ∀ m : ℤ, ∫⁻ r in Set.Ioc (0 : ℝ) 1, ‖g m r‖ₑ ≤
        ENNReal.ofReal (C * q ^ ((|m + n| * (|m + n| - 1)) / 2 : ℤ)) := fun m ↦ by
      calc ∫⁻ r in Set.Ioc (0 : ℝ) 1, ‖g m r‖ₑ
          ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1,
              ENNReal.ofReal (C * q ^ ((|m + n| * (|m + n| - 1)) / 2 : ℤ)) := by
            refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_
            rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal (hbound m r hr)
        _ = ENNReal.ofReal (C * q ^ ((|m + n| * (|m + n| - 1)) / 2 : ℤ)) := by
            simp [Real.volume_Ioc]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum_maj]
    exact ENNReal.ofReal_ne_top
  have hF_int : Integrable F := by
    refine ⟨hF_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← setLIntegral_univ, ← hUnion,
      lintegral_iUnion hmeas hDisj]
    simp_rw [hshift_lint]
    exact lt_top_iff_ne_top.mpr hlint_finite
  have hg_meas :
      ∀ m : ℤ, AEStronglyMeasurable (g m) (volume.restrict (Set.Ioc 0 1)) := fun m ↦
    (hF_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  rw [hsub]
  calc ∫ u : ℝ, F u
      = ∫ u in Set.univ, F u := by rw [Measure.restrict_univ]
    _ = ∫ u in ⋃ m : ℤ, Set.Ioc (m : ℝ) (m + 1), F u := by rw [hUnion]
    _ = ∑' m : ℤ, ∫ u in Set.Ioc (m : ℝ) (m + 1), F u :=
        MeasureTheory.integral_iUnion hmeas hDisj hF_int.integrableOn
    _ = ∑' m : ℤ, ∫ r in Set.Ioc (0 : ℝ) 1, g m r := tsum_congr hshift_int
    _ = ∫ r in Set.Ioc (0 : ℝ) 1, ∑' m : ℤ, g m r :=
        (MeasureTheory.integral_tsum hg_meas hlint_finite).symm
    _ = ∫ _ in Set.Ioc (0 : ℝ) 1, (q : ℂ) ^ (-(n * (n - 1) / 2)) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
        have hsum_r : (∑' m : ℤ, g m r) = (q : ℂ) ^ (-(n * (n - 1) / 2)) *
            (∑' m : ℤ, (q : ℂ) ^ ((m + n) * (m + n - 1) / 2) *
              (Complex.exp ((r : ℂ) * (Real.log q : ℂ))) ^ (m + n)) /
            qThetaFn (q : ℂ) (Complex.exp ((r : ℂ) * (Real.log q : ℂ))) := by
          simp_rw [hterm_eq, tsum_div_const, tsum_mul_left]
        have hreidx : (∑' m : ℤ, (q : ℂ) ^ ((m + n) * (m + n - 1) / 2) *
              (Complex.exp ((r : ℂ) * (Real.log q : ℂ))) ^ (m + n)) =
            ∑' k : ℤ, (q : ℂ) ^ (k * (k - 1) / 2) *
              (Complex.exp ((r : ℂ) * (Real.log q : ℂ))) ^ k :=
          (Equiv.addRight n).tsum_eq fun k : ℤ ↦
            (q : ℂ) ^ (k * (k - 1) / 2) * (Complex.exp ((r : ℂ) * (Real.log q : ℂ))) ^ k
        rw [hsum_r, hreidx, ← qThetaFn_eq_tsum hqnorm (Complex.exp_ne_zero _)]
        have hne : qThetaFn (q : ℂ) (Complex.exp ((r : ℂ) * (Real.log q : ℂ))) ≠ 0 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
          exact norm_pos_iff.mp (hc0_pos.trans_le (norm_qThetaFn_pos_ge hq0 hq1 (Real.exp_pos _)))
        rw [mul_div_cancel_right₀ _ hne]
    _ = (q : ℂ) ^ (-(n * (n - 1) / 2)) := by simp

/-- Bridge identity `\eqref{defPq}`: $\kappa_E(t) = \kappa_\theta(t) \mathcal{P}_q(t)$ for
$t \ne 0$ with $\theta_q(t) \ne 0$. -/
theorem kappaE_eq_kappaTheta_mul_qPeriodicP {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {t : ℂ}
    (_ht0 : t ≠ 0) (ht : qThetaFn (q : ℂ) t ≠ 0) :
    kappaE q t = kappaTheta q t * qPeriodicP q t := by
  have hlog_ne : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero hq0 hq1.ne
  rw [kappaE_def, kappaTheta_def, qPeriodicP_def]
  field_simp [hlog_ne, ht]

/-- Multiplicative $q$-periodicity of `qPeriodicP`: $\mathcal{P}_q(q t) = \mathcal{P}_q(t)$. -/
theorem qPeriodicP_mul_q {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {t : ℂ} (ht : t ≠ 0) :
    qPeriodicP q ((q : ℂ) * t) = qPeriodicP q t := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [qPeriodicP_def, qPeriodicP_def, show (q : ℂ) * t = (q : ℂ) ^ (1 : ℤ) * t by simp,
    qExpKernel_qpow_mul hq0 hq1.ne 1 ht, qThetaFn_qpow_mul hqnorm hq_ne 1 ht]
  have h1 : (1 : ℤ) * (1 - 1) / 2 = 0 := by norm_num
  rw [h1, neg_zero, zpow_zero, zpow_one, zpow_neg_one]
  calc -(Real.log q : ℂ) * (qNormConst q : ℂ) * (t * 1 * qExpKernel q t) *
        (t⁻¹ * 1 * qThetaFn (q : ℂ) t)
      = (t * t⁻¹) * (-(Real.log q : ℂ) * (qNormConst q : ℂ) * qExpKernel q t *
          qThetaFn (q : ℂ) t) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ht, one_mul]

/-- Shift by $q^n$: $\mathcal{P}_q(q^n t) = \mathcal{P}_q(t)$ for all $n \in \mathbb{Z}$,
$t \ne 0$. -/
theorem qPeriodicP_qpow_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℤ)
    {t : ℂ} (ht : t ≠ 0) :
    qPeriodicP q ((q : ℂ) ^ n * t) = qPeriodicP q t := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [qPeriodicP_def, qPeriodicP_def, qExpKernel_qpow_mul hq0 hq1.ne n ht,
    qThetaFn_qpow_mul hqnorm hq_ne n ht, zpow_neg, zpow_neg]
  have ht_ne : t ^ n ≠ 0 := zpow_ne_zero n ht
  have hqp_ne : (q : ℂ) ^ (n * (n - 1) / 2) ≠ 0 := zpow_ne_zero _ hq_ne
  calc -(Real.log q : ℂ) * (qNormConst q : ℂ) *
        (t ^ n * (q : ℂ) ^ (n * (n - 1) / 2) * qExpKernel q t) *
        ((t ^ n)⁻¹ * ((q : ℂ) ^ (n * (n - 1) / 2))⁻¹ * qThetaFn (q : ℂ) t)
      = ((t ^ n * (t ^ n)⁻¹) *
            ((q : ℂ) ^ (n * (n - 1) / 2) * ((q : ℂ) ^ (n * (n - 1) / 2))⁻¹)) *
          (-(Real.log q : ℂ) * (qNormConst q : ℂ) * qExpKernel q t *
            qThetaFn (q : ℂ) t) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ht_ne, mul_inv_cancel₀ hqp_ne, one_mul, one_mul]

/-- Logarithmic-cover $q$-periodicity: $\mathcal{P}_q(e^{w + n \ln q}) = \mathcal{P}_q(e^w)$. -/
theorem qPeriodicPLog_add_int_mul_log {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℤ) (w : ℂ) :
    qPeriodicPLog q (w + (n : ℂ) * (Real.log q : ℂ)) = qPeriodicPLog q w := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [qPeriodicPLog_def, qPeriodicPLog_def, qExpKernelLog_add_int_mul_log hq0 hq1.ne n w]
  have hexp : Complex.exp (w + (n : ℂ) * (Real.log q : ℂ)) = (q : ℂ) ^ n * Complex.exp w := by
    rw [Complex.exp_add, Complex.exp_int_mul, ← Complex.ofReal_exp, Real.exp_log hq0, mul_comm]
  rw [hexp, qThetaFn_qpow_mul hqnorm hq_ne n (Complex.exp_ne_zero w), zpow_neg, zpow_neg,
    ← Complex.exp_int_mul]
  have he_ne : Complex.exp ((n : ℂ) * w) ≠ 0 := Complex.exp_ne_zero _
  have hqp_ne : (q : ℂ) ^ (n * (n - 1) / 2) ≠ 0 := zpow_ne_zero _ hq_ne
  calc -(Real.log q : ℂ) * (qNormConst q : ℂ) *
        (Complex.exp ((n : ℂ) * w) * (q : ℂ) ^ (n * (n - 1) / 2) * qExpKernelLog q w) *
        ((Complex.exp ((n : ℂ) * w))⁻¹ * ((q : ℂ) ^ (n * (n - 1) / 2))⁻¹ *
          qThetaFn (q : ℂ) (Complex.exp w))
      = ((Complex.exp ((n : ℂ) * w) * (Complex.exp ((n : ℂ) * w))⁻¹) *
          ((q : ℂ) ^ (n * (n - 1) / 2) * ((q : ℂ) ^ (n * (n - 1) / 2))⁻¹)) *
          (-(Real.log q : ℂ) * (qNormConst q : ℂ) * qExpKernelLog q w *
            qThetaFn (q : ℂ) (Complex.exp w)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ he_ne, mul_inv_cancel₀ hqp_ne, one_mul, one_mul]

/-- Monodromy Eq. (1276) for `qPeriodicPLog`:
$\mathcal{P}_q(e^{w + 2\pi i}) / \mathcal{P}_q(e^w) = -\hat{q}^{-1} e^{2\pi i w / \ln q}$. -/
theorem qPeriodicPLog_monodromy {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (w : ℂ)
    (hw : qThetaFn (q : ℂ) (Complex.exp w) ≠ 0) :
    qPeriodicPLog q (w + 2 * Real.pi * Complex.I) / qPeriodicPLog q w =
      -(qHat q : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * w / (Real.log q : ℂ)) := by
  have hlog_ne : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero hq0 hq1.ne
  have hc_ne : (qNormConst q : ℂ) ≠ 0 := by
    rw [qNormConst_def, Complex.ofReal_div, Complex.ofReal_one, one_div]
    refine inv_ne_zero (Complex.ofReal_ne_zero.mpr ?_)
    have hpos : 0 < -2 * Real.pi * Real.log q := by
      have : -2 * Real.pi * Real.log q = 2 * Real.pi * (-Real.log q) := by ring
      rw [this]
      exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (neg_pos.mpr (Real.log_neg hq0 hq1))
    exact (Real.sqrt_pos.mpr hpos).ne'
  rw [qPeriodicPLog_def, qPeriodicPLog_def, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hrat : (-(Real.log q : ℂ) * (qNormConst q : ℂ) *
        qExpKernelLog q (w + 2 * Real.pi * Complex.I) * qThetaFn (q : ℂ) (Complex.exp w)) /
      (-(Real.log q : ℂ) * (qNormConst q : ℂ) * qExpKernelLog q w *
        qThetaFn (q : ℂ) (Complex.exp w)) =
      qExpKernelLog q (w + 2 * Real.pi * Complex.I) / qExpKernelLog q w := by
    field_simp [hlog_ne, hc_ne, hw]
  rw [hrat, qExpKernelLog_monodromy hq0 hq1.ne w]

end CoreKernels

end Papers.arxiv_2611_12688
