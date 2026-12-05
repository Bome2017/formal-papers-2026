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

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.TrigTheta
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Papers.arxiv_2611_12688.ThetaIdentities

import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Analysis.QCalculus.RamanujanPsi11
import PaperLib.NumberTheory.ModularForms.JacobiTheta.LogDeriv
import PaperLib.NumberTheory.ModularForms.JacobiTheta.TripleProduct
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Appendix A: Fourier, Gaussian, and $\widetilde{a}_n$ Identities for $\theta_q$
  and $\mathcal{P}_q$

This module formalizes core Appendix A identities for $\mathcal{P}_q$ and $\theta_q$ from
`arXiv:2611.12688v1`:

* $\mathcal{P}_q$ Gaussian/Fourier/cosine expansions, `\eqref{Pq}`, `\eqref{PqFourier}`,
  `\eqref{PqMinus}`, `\eqref{qperiodic}`, `\eqref{PqInt}`, and `\eqref{thetaquotient}`.
* Properties of `\widetilde{a}_n` (`\eqref{tan}` recurrence, normalization sum
  `aTilde_norm_tsum`, `aTilde_eq_phi11`, and `0 ≤ aTilde q n ≤ 1`; the reciprocal series
  `\eqref{PqReciprocal}` is proved in `PqReciprocal.lean`, and Lemma `\ref{lemmaparfrac}`
  in `PartialFractions.lean` and `ThetaLogDerivAndReciprocal.lean`).
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Set
open scoped Real

/-! ### Auxiliary Real/Complex Identities for `q`, `qHat`, and `qNormConst` -/

section Helpers

private lemma log_q_ne_zero' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (Real.log q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.log_neg hq0 hq1).ne

private lemma qHat_pos {q : ℝ} (_hq0 : 0 < q) : 0 < qHat q := by
  rw [qHat_def]; exact Real.exp_pos _

private lemma qHat_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : qHat q < 1 := by
  rw [qHat_def, Real.exp_lt_one_iff]
  exact div_neg_of_pos_of_neg (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)) (Real.log_neg hq0 hq1)

private lemma qHat_norm_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(qHat q : ℂ)‖ < 1 := by
  rw [Complex.norm_of_nonneg (qHat_pos hq0).le]; exact qHat_lt_one hq0 hq1

private lemma qNormConst_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < qNormConst q := by
  rw [qNormConst_def]
  have hpos : 0 < -2 * Real.pi * Real.log q := by
    have : -2 * Real.pi * Real.log q = 2 * Real.pi * (-Real.log q) := by ring
    rw [this]; exact mul_pos (mul_pos two_pos Real.pi_pos) (neg_pos.mpr (Real.log_neg hq0 hq1))
  exact one_div_pos.mpr (Real.sqrt_pos.mpr hpos)

private lemma log_sqrt_q {q : ℝ} (hq0 : 0 < q) :
    Complex.log (Real.sqrt q : ℂ) = (Real.log q : ℂ) / 2 := by
  rw [← Complex.ofReal_log (Real.sqrt_nonneg q), Real.sqrt_eq_rpow,
    Real.log_rpow hq0, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

private lemma int_mul_pred_div_two_cast' (n : ℤ) :
    ((n * (n - 1) / 2 : ℤ) : ℂ) = (n : ℂ) * ((n : ℂ) - 1) / 2 := by
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  have hdiv : n * (n - 1) / 2 = m := by omega
  have hc : ((n * (n - 1) : ℤ) : ℂ) = ((m + m : ℤ) : ℂ) := congrArg Int.cast hm
  rw [hdiv]; push_cast at hc ⊢; linear_combination -hc / 2

private lemma cpow_ofReal_pos {q : ℝ} (hq0 : 0 < q) (s : ℂ) :
    (q : ℂ) ^ s = Complex.exp (s * (Real.log q : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne'),
    ← Complex.ofReal_log hq0.le, mul_comm]

private lemma exp_log_q_div_two {q : ℝ} (hq0 : 0 < q) :
    Complex.exp ((Real.log q : ℂ) / 2) = (Real.sqrt q : ℂ) := by
  rw [← log_sqrt_q hq0, Complex.exp_log (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq0).ne')]

private lemma qExpKernel_eq_qExpKernelLog_of_im_mem {q : ℝ} (hq0 : 0 < q) {w : ℂ}
    (hw : w.im ∈ Set.Ioc (-Real.pi) Real.pi) :
    qExpKernel q (Complex.exp w) = qExpKernelLog q w := by
  have hdiv : Complex.exp w / (Real.sqrt q : ℂ) = Complex.exp (w - (Real.log q : ℂ) / 2) := by
    rw [Complex.exp_sub, exp_log_q_div_two hq0]
  have him : (w - (Real.log q : ℂ) / 2).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    simpa [Complex.sub_im, Complex.div_ofReal_im, Complex.ofReal_im] using hw
  rw [qExpKernel_def, qExpKernelLog_def, log_sqrt_q hq0, hdiv, Complex.log_exp him.1 him.2]

private lemma qPeriodicP_eq_qPeriodicPLog_of_im_mem {q : ℝ} (hq0 : 0 < q) {w : ℂ}
    (hw : w.im ∈ Set.Ioc (-Real.pi) Real.pi) :
    qPeriodicP q (Complex.exp w) = qPeriodicPLog q w := by
  rw [qPeriodicP_def, qPeriodicPLog_def, qExpKernel_eq_qExpKernelLog_of_im_mem hq0 hw]

private lemma qPeriodicP_mul_exp_eq_qPeriodicPLog {q : ℝ} (hq0 : 0 < q)
    {z : ℂ} (hz : z ≠ 0) (w : ℝ) :
    qPeriodicP q (z * (Real.exp w : ℂ)) = qPeriodicPLog q (Complex.log z + (w : ℂ)) := by
  have hsr : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hre : 0 < Real.exp w := Real.exp_pos w
  have hr : 0 < Real.exp w / Real.sqrt q := div_pos hre hsr
  have harg : (z * (Real.exp w : ℂ) / (Real.sqrt q : ℂ)).arg = z.arg := by
    rw [show z * (Real.exp w : ℂ) / (Real.sqrt q : ℂ) = ((Real.exp w / Real.sqrt q : ℝ) : ℂ) * z
      by push_cast; ring, Complex.arg_real_mul z hr]
  have hlog : Complex.log (z * (Real.exp w : ℂ) / (Real.sqrt q : ℂ)) =
      Complex.log z + (w : ℂ) - Complex.log (Real.sqrt q : ℂ) := by
    apply Complex.ext
    · simp only [Complex.log_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        norm_div, norm_mul, Complex.norm_of_nonneg hre.le, Complex.norm_of_nonneg hsr.le]
      rw [Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr hz) hre.ne') hsr.ne',
        Real.log_mul (norm_ne_zero_iff.mpr hz) hre.ne', Real.log_exp, Real.log_sqrt hq0.le]
    · simp only [Complex.log_im, Complex.sub_im, Complex.add_im, Complex.ofReal_im, add_zero, harg]
      rw [Complex.arg_ofReal_of_nonneg hsr.le, sub_zero]
  have hexp : Complex.exp (Complex.log z + (w : ℂ)) = z * (Real.exp w : ℂ) := by
    rw [Complex.exp_add, Complex.exp_log hz, Complex.ofReal_exp]
  rw [qPeriodicP_def, qPeriodicPLog_def, qExpKernel_def, qExpKernelLog_def, hlog, hexp]

private lemma slitPlane_abs_arg_lt_pi {τ : ℂ} (hτ : τ ∈ Complex.slitPlane) : |τ.arg| < Real.pi :=
  abs_lt.mpr ⟨Complex.neg_pi_lt_arg τ,
    lt_of_le_of_ne (Complex.arg_le_pi τ) (Complex.mem_slitPlane_iff_arg.mp hτ).1⟩

end Helpers

/-! ### $\mathcal{P}_q$ Gaussian, Jacobi-Theta, Fourier, and Cosine Expansions -/

section PqExpansions

/-- Gaussian series `\eqref{Pq}` on the logarithmic cover: for $0 < q < 1$ and
$t \in \mathbb{C}$, $\mathcal{P}_q(q^t) = -\ln(q)\,C_q \sum_{n \in \mathbb{Z}}
q^{\frac{1}{2}(t - \frac{1}{2} + n)^2}$. -/
theorem qPeriodicPLog_qpow_eq_tsum_gauss {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (t : ℂ) :
    qPeriodicPLog q (t * (Real.log q : ℂ)) =
      -(Real.log q : ℂ) * (qNormConst q : ℂ) *
        ∑' n : ℤ, (q : ℂ) ^ ((1 / 2 : ℂ) * (t - 1 / 2 + (n : ℂ)) ^ 2) := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero' hq0 hq1
  rw [qPeriodicPLog_def, qExpKernelLog_def, log_sqrt_q hq0,
    qThetaFn_eq_tsum hqnorm (Complex.exp_ne_zero _),
    mul_assoc (-(Real.log q : ℂ) * (qNormConst q : ℂ)), ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hqz : (q : ℂ) ^ (n * (n - 1) / 2) =
      Complex.exp (((n * (n - 1) / 2 : ℤ) : ℂ) * (Real.log q : ℂ)) := by
    conv_lhs => rw [← Complex.exp_log (Complex.ofReal_ne_zero.mpr hq0.ne'),
      ← Complex.ofReal_log hq0.le]
    rw [← Complex.exp_int_mul, mul_comm]
  rw [← Complex.exp_int_mul, hqz, cpow_ofReal_pos hq0, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [int_mul_pred_div_two_cast' n]
  field_simp [hlogq]; ring

/-- Gaussian series `\eqref{Pq}` for `qPeriodicP` when `|(t * (Real.log q : ℂ)).im| < π`
(in particular for all real $t$). -/
theorem qPeriodicP_qpow_eq_tsum_gauss {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {t : ℂ}
    (ht : |(t * (Real.log q : ℂ)).im| < Real.pi) :
    qPeriodicP q ((q : ℂ) ^ t) =
      -(Real.log q : ℂ) * (qNormConst q : ℂ) *
        ∑' n : ℤ, (q : ℂ) ^ ((1 / 2 : ℂ) * (t - 1 / 2 + (n : ℂ)) ^ 2) := by
  have him : (t * (Real.log q : ℂ)).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    obtain ⟨h1, h2⟩ := abs_lt.mp ht; exact ⟨h1, h2.le⟩
  rw [cpow_ofReal_pos hq0, qPeriodicP_eq_qPeriodicPLog_of_im_mem hq0 him]
  exact qPeriodicPLog_qpow_eq_tsum_gauss hq0 hq1 t

/-- Jacobi-theta representation of `qPeriodicPLog`:
`qPeriodicPLog q (t * log q) = jacobiTheta₂ (t - 1 / 2) (-(2 * π * I) / log q)`. -/
theorem qPeriodicPLog_qpow_eq_jacobiTheta₂ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (t : ℂ) :
    qPeriodicPLog q (t * (Real.log q : ℂ)) =
      jacobiTheta₂ (t - 1 / 2) (-(2 * Real.pi * Complex.I) / (Real.log q : ℂ)) := by
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero' hq0 hq1
  have hlogq_neg : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpiI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  set τ : ℂ := (Real.log q : ℂ) / (2 * Real.pi * Complex.I)
  set z : ℂ := (t - 1 / 2) * τ
  have hτ_ne : τ ≠ 0 := div_ne_zero hlogq hpiI
  have hτ_inv : -1 / τ = -(2 * Real.pi * Complex.I) / (Real.log q : ℂ) := by
    dsimp [τ]; field_simp [hlogq, hpiI]
  have hIτ : -Complex.I * τ = ((-Real.log q / (2 * Real.pi) : ℝ) : ℂ) := by
    dsimp [τ]; push_cast; field_simp [hpi]
  have hIτ_pos : 0 < -Real.log q / (2 * Real.pi) :=
    div_pos hlogq_neg (mul_pos two_pos Real.pi_pos)
  have hsqrt_prod :
      -(Real.log q : ℂ) * (qNormConst q : ℂ) * (1 / (-Complex.I * τ) ^ (1 / 2 : ℂ)) = 1 := by
    have hpow : ((-Real.log q / (2 * Real.pi) : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) =
        (Real.sqrt (-Real.log q / (2 * Real.pi)) : ℂ) := by
      rw [← Complex.ofReal_cpow hIτ_pos.le, Real.sqrt_eq_rpow]
    rw [hIτ, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, hpow, qNormConst_def]
    have hmul_sqrt : Real.sqrt (-2 * Real.pi * Real.log q) *
        Real.sqrt (-Real.log q / (2 * Real.pi)) = -Real.log q := by
      rw [← Real.sqrt_mul (by nlinarith [Real.pi_pos, hlogq_neg]),
        show (-2 * Real.pi * Real.log q) * (-Real.log q / (2 * Real.pi)) = (-Real.log q) ^ 2 by
          field_simp [Real.pi_ne_zero], Real.sqrt_sq hlogq_neg.le]
    have hs_prod : (Real.sqrt (-2 * Real.pi * Real.log q) : ℂ) *
        (Real.sqrt (-Real.log q / (2 * Real.pi)) : ℂ) = ((-Real.log q : ℝ) : ℂ) := by
      exact_mod_cast hmul_sqrt
    calc -(Real.log q : ℂ) * ((1 / (Real.sqrt (-2 * Real.pi * Real.log q) : ℝ) : ℝ) : ℂ) *
          (1 / (Real.sqrt (-Real.log q / (2 * Real.pi)) : ℂ))
        = ((-Real.log q : ℝ) : ℂ) / ((Real.sqrt (-2 * Real.pi * Real.log q) : ℂ) *
            (Real.sqrt (-Real.log q / (2 * Real.pi)) : ℂ)) := by push_cast; ring
      _ = ((-Real.log q : ℝ) : ℂ) / ((-Real.log q : ℝ) : ℂ) := by rw [hs_prod]
      _ = 1 := div_self (Complex.ofReal_ne_zero.mpr hlogq_neg.ne')
  have hgauss_eq :
      (∑' n : ℤ, (q : ℂ) ^ ((1 / 2 : ℂ) * (t - 1 / 2 + (n : ℂ)) ^ 2)) =
        Complex.exp ((Real.log q : ℂ) / 2 * (t - 1 / 2) ^ 2) * jacobiTheta₂ z τ := by
    rw [jacobiTheta₂, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [cpow_ofReal_pos hq0, jacobiTheta₂_term, ← Complex.exp_add]
    congr 1; dsimp [z, τ]; field_simp [hpiI]; ring
  have hexp_cancel :
      Complex.exp ((Real.log q : ℂ) / 2 * (t - 1 / 2) ^ 2) *
        Complex.exp (-Real.pi * Complex.I * z ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add]
    have hzero : (Real.log q : ℂ) / 2 * (t - 1 / 2) ^ 2 +
        -Real.pi * Complex.I * z ^ 2 / τ = 0 := by
      dsimp [z, τ]; field_simp [hlogq, hpiI]; ring
    rw [hzero, Complex.exp_zero]
  rw [qPeriodicPLog_qpow_eq_tsum_gauss hq0 hq1 t, hgauss_eq,
    jacobiTheta₂_functional_equation z τ, show z / τ = t - 1 / 2 by dsimp [z]; field_simp [hτ_ne],
    hτ_inv]
  calc -(Real.log q : ℂ) * (qNormConst q : ℂ) *
        (Complex.exp ((Real.log q : ℂ) / 2 * (t - 1 / 2) ^ 2) *
          (1 / (-Complex.I * τ) ^ (1 / 2 : ℂ) *
            Complex.exp (-Real.pi * Complex.I * z ^ 2 / τ) *
            jacobiTheta₂ (t - 1 / 2) (-(2 * Real.pi * Complex.I) / (Real.log q : ℂ))))
      = (-(Real.log q : ℂ) * (qNormConst q : ℂ) * (1 / (-Complex.I * τ) ^ (1 / 2 : ℂ))) *
          (Complex.exp ((Real.log q : ℂ) / 2 * (t - 1 / 2) ^ 2) *
            Complex.exp (-Real.pi * Complex.I * z ^ 2 / τ)) *
          jacobiTheta₂ (t - 1 / 2) (-(2 * Real.pi * Complex.I) / (Real.log q : ℂ)) := by ring
    _ = _ := by rw [hsqrt_prod, hexp_cancel, one_mul, one_mul]

/-- Fourier series `\eqref{PqFourier}` on the logarithmic cover:
$\mathcal{P}_q(e^{t\ln q}) = \sum_{n \in \mathbb{Z}} (-1)^n \hat{q}^{n^2} e^{2\pi i n t}$. -/
theorem qPeriodicPLog_qpow_eq_fourier {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (t : ℂ) :
    qPeriodicPLog q (t * (Real.log q : ℂ)) =
      ∑' n : ℤ, (-1 : ℂ) ^ n * (qHat q : ℂ) ^ (n.natAbs ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * t) := by
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero' hq0 hq1
  rw [qPeriodicPLog_qpow_eq_jacobiTheta₂ hq0 hq1 t, jacobiTheta₂]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, qHat_def, Complex.ofReal_exp, ← Complex.exp_nat_mul]
  have hnsq : ((n.natAbs ^ 2 : ℕ) : ℂ) = (n : ℂ) ^ 2 := by
    rw [Nat.cast_pow, ← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  have hneg1 : (-1 : ℂ) ^ n = Complex.exp (-(Real.pi * Complex.I * (n : ℂ))) := by
    rw [Complex.exp_neg,
      show Real.pi * Complex.I * (n : ℂ) = (n : ℂ) * (Real.pi * Complex.I) by ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I, ← inv_zpow, inv_neg, inv_one]
  rw [hneg1, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; rw [hnsq]; push_cast
  field_simp [hlogq]; ring_nf; rw [Complex.I_sq]; ring

private lemma summable_fourier_qHat_aux {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (t : ℂ) :
    Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * (qHat q : ℂ) ^ (n.natAbs ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * t) := by
  have h := Complex.summable_jacobi_triple_product (qHat_norm_lt_one hq0 hq1)
    (Complex.exp_ne_zero (Real.pi * Complex.I * t + Real.pi * Complex.I / 2))
  refine h.congr fun n ↦ ?_
  rw [← Complex.exp_int_mul, mul_add, Complex.exp_add]
  have h1 : Complex.exp (((2 * n : ℤ) : ℂ) * (Real.pi * Complex.I / 2)) = (-1 : ℂ) ^ n := by
    have hmul : ((2 * n : ℤ) : ℂ) * (Real.pi * Complex.I / 2) =
        (n : ℂ) * (Real.pi * Complex.I) := by push_cast; ring
    rw [hmul, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have h2 : ((2 * n : ℤ) : ℂ) * (Real.pi * Complex.I * t) =
      2 * Real.pi * Complex.I * (n : ℂ) * t := by push_cast; ring
  rw [h1, h2]; ring

private lemma fourier_cos_split (qh t : ℂ)
    (hsum : Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * qh ^ (n.natAbs ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * t)) :
    (∑' n : ℤ, (-1 : ℂ) ^ n * qh ^ (n.natAbs ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * t)) =
      1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * qh ^ ((n + 1) ^ 2) *
        Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * Real.pi * t) := by
  let f : ℤ → ℂ := fun n ↦
    (-1 : ℂ) ^ n * qh ^ (n.natAbs ^ 2) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * t)
  have h1 : ∀ m : ℕ, f (m + 1) =
      (-1 : ℂ) ^ (m + 1) * qh ^ ((m + 1) ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t) := fun m ↦ by
    dsimp [f]; rw [← Nat.cast_add_one, zpow_natCast, Int.natAbs_natCast, Int.cast_natCast]
  have h2 : ∀ m : ℕ, f (-(m + 1 : ℤ)) =
      (-1 : ℂ) ^ (m + 1) * qh ^ ((m + 1) ^ 2) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t)) := fun m ↦ by
    dsimp [f]
    have hp : (-1 : ℂ) ^ (-(m + 1 : ℤ)) = (-1 : ℂ) ^ (m + 1) := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one, ← Nat.cast_add_one, zpow_natCast]
    have hna : (-(m + 1 : ℤ)).natAbs = m + 1 := by rw [Int.natAbs_neg]; exact Int.natAbs_natCast _
    rw [hp, hna]; congr 1; congr 1; push_cast; ring
  have hs1 : Summable fun m : ℕ ↦ f (m + 1) :=
    hsum.comp_injective fun (a b : ℕ) (h : (a : ℤ) + 1 = (b : ℤ) + 1) ↦ by omega
  have hs2 : Summable fun m : ℕ ↦ f (-(m + 1 : ℤ)) :=
    hsum.comp_injective fun (a b : ℕ) (h : -((a : ℤ) + 1) = -((b : ℤ) + 1)) ↦ by omega
  have hsp : (∑' n : ℤ, f n) = (∑' m : ℕ, f (m + 1)) + f 0 + ∑' m : ℕ, f (-(m + 1 : ℤ)) :=
    tsum_of_add_one_of_neg_add_one hs1 hs2
  have hs1' : Summable fun m : ℕ ↦
      (-1 : ℂ) ^ (m + 1) * qh ^ ((m + 1) ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t) :=
    hs1.congr h1
  have hs2' : Summable fun m : ℕ ↦
      (-1 : ℂ) ^ (m + 1) * qh ^ ((m + 1) ^ 2) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t)) :=
    hs2.congr h2
  have hf0 : f 0 = 1 := by simp [f]
  change (∑' n : ℤ, f n) = _
  rw [hsp, hf0, tsum_congr h1, tsum_congr h2, add_comm _ (1 : ℂ), add_assoc (1 : ℂ)]
  congr 1
  rw [← hs1'.tsum_add hs2', ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hcos : 2 * Complex.cos (2 * ((m + 1 : ℕ) : ℂ) * Real.pi * t) =
      Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t) +
        Complex.exp (-(2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t)) := by
    rw [Complex.cos]
    have ha : (2 * ((m + 1 : ℕ) : ℂ) * Real.pi * t) * Complex.I =
        2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t := by ring
    have hb : -(2 * ((m + 1 : ℕ) : ℂ) * Real.pi * t) * Complex.I =
        -(2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t) := by ring
    rw [ha, hb]; ring
  calc (-1 : ℂ) ^ (m + 1) * qh ^ ((m + 1) ^ 2) *
          Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t) +
        (-1 : ℂ) ^ (m + 1) * qh ^ ((m + 1) ^ 2) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t))
      = (-1 : ℂ) ^ (m + 1) * qh ^ ((m + 1) ^ 2) *
          (Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t) +
            Complex.exp (-(2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t))) := by ring
    _ = 2 * ((-1 : ℂ) ^ (m + 1) * qh ^ ((m + 1) ^ 2) *
          Complex.cos (2 * ((m + 1 : ℕ) : ℂ) * Real.pi * t)) := by rw [← hcos]; ring

/-- Cosine Fourier series `\eqref{PqFourier}` on the logarithmic cover:
$\mathcal{P}_q(e^{t \ln q}) = 1 + 2 \sum_{n=0}^\infty (-1)^{n+1} \hat{q}^{(n+1)^2}
\cos(2 (n+1) \pi t)$. -/
theorem qPeriodicPLog_qpow_eq_tsum_cos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (t : ℂ) :
    qPeriodicPLog q (t * (Real.log q : ℂ)) =
      1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * (qHat q : ℂ) ^ ((n + 1) ^ 2) *
        Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * Real.pi * t) := by
  rw [qPeriodicPLog_qpow_eq_fourier hq0 hq1 t]
  exact fourier_cos_split (qHat q : ℂ) t (summable_fourier_qHat_aux hq0 hq1 t)

/-- Cosine Fourier series `\eqref{PqFourier}` for `qPeriodicP` when
`|(t * (Real.log q : ℂ)).im| < π` (in particular for all real $t$). -/
theorem qPeriodicP_qpow_eq_tsum_cos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {t : ℂ}
    (ht : |(t * (Real.log q : ℂ)).im| < Real.pi) :
    qPeriodicP q ((q : ℂ) ^ t) =
      1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * (qHat q : ℂ) ^ ((n + 1) ^ 2) *
        Complex.cos (2 * ((n + 1 : ℕ) : ℂ) * Real.pi * t) := by
  have him : (t * (Real.log q : ℂ)).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    obtain ⟨h1, h2⟩ := abs_lt.mp ht; exact ⟨h1, h2.le⟩
  rw [cpow_ofReal_pos hq0, qPeriodicP_eq_qPeriodicPLog_of_im_mem hq0 him]
  exact qPeriodicPLog_qpow_eq_tsum_cos hq0 hq1 t

/-- Bilateral Fourier series `\eqref{PqFourier}` for `qPeriodicP` when
`|(t * (Real.log q : ℂ)).im| < π`. -/
theorem qPeriodicP_qpow_eq_fourier {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {t : ℂ}
    (ht : |(t * (Real.log q : ℂ)).im| < Real.pi) :
    qPeriodicP q ((q : ℂ) ^ t) =
      ∑' n : ℤ, (-1 : ℂ) ^ n * (qHat q : ℂ) ^ (n.natAbs ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * t) := by
  have him : (t * (Real.log q : ℂ)).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    obtain ⟨h1, h2⟩ := abs_lt.mp ht; exact ⟨h1, h2.le⟩
  rw [cpow_ofReal_pos hq0, qPeriodicP_eq_qPeriodicPLog_of_im_mem hq0 him]
  exact qPeriodicPLog_qpow_eq_fourier hq0 hq1 t

private lemma fourier_neg_split (qh t logq : ℂ)
    (hqpow_pos : ∀ m : ℕ, qh ^ ((m + 1) ^ 2) * Complex.exp (2 * Real.pi * Complex.I *
        ((m + 1 : ℕ) : ℂ) * (Real.pi * Complex.I / logq)) = qh ^ (m * (m + 1)))
    (hqpow_neg : ∀ m : ℕ, qh ^ (m ^ 2) * Complex.exp (2 * Real.pi * Complex.I *
        (-(m : ℂ)) * (Real.pi * Complex.I / logq)) = qh ^ (m * (m + 1)))
    (hsum : Summable fun n : ℤ ↦ (-1 : ℂ) ^ n * qh ^ (n.natAbs ^ 2) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t + Real.pi * Complex.I / logq))) :
    (∑' n : ℤ, (-1 : ℂ) ^ n * qh ^ (n.natAbs ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t + Real.pi * Complex.I / logq))) =
      ∑' m : ℕ, (-1 : ℂ) ^ m * qh ^ (m * (m + 1)) *
        (-Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t) +
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * t))) := by
  let g : ℤ → ℂ := fun n ↦ (-1 : ℂ) ^ n * qh ^ (n.natAbs ^ 2) *
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t + Real.pi * Complex.I / logq))
  have hg_pos : ∀ m : ℕ, g ((m + 1 : ℕ) : ℤ) =
      -((-1 : ℂ) ^ m * qh ^ (m * (m + 1)) *
        Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t)) := fun m ↦ by
    dsimp [g]
    rw [← Nat.cast_add_one, zpow_natCast, pow_succ, Int.natAbs_natCast, Int.cast_natCast,
      mul_add, Complex.exp_add]
    calc (-1 : ℂ) ^ m * -1 * qh ^ ((m + 1) ^ 2) *
          (Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t) *
            Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) *
              (Real.pi * Complex.I / logq)))
        = -((-1 : ℂ) ^ m * (qh ^ ((m + 1) ^ 2) *
            Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) *
              (Real.pi * Complex.I / logq))) *
            Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t)) := by ring
      _ = _ := by rw [hqpow_pos m]
  have hg_neg : ∀ m : ℕ, g (-(m : ℤ)) =
      (-1 : ℂ) ^ m * qh ^ (m * (m + 1)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * t)) := fun m ↦ by
    dsimp [g]
    have hp : (-1 : ℂ) ^ (-(m : ℤ)) = (-1 : ℂ) ^ m := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one, zpow_natCast]
    have hmul : 2 * Real.pi * Complex.I * ((-(m : ℤ) : ℤ) : ℂ) =
        2 * Real.pi * Complex.I * (-(m : ℂ)) := by push_cast; ring
    have hnegt : 2 * Real.pi * Complex.I * (-(m : ℂ)) * t =
        -(2 * Real.pi * Complex.I * (m : ℂ) * t) := by ring
    rw [hp, Int.natAbs_neg, Int.natAbs_natCast, hmul, mul_add, Complex.exp_add, hnegt]
    calc (-1 : ℂ) ^ m * qh ^ (m ^ 2) *
          (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * t)) *
            Complex.exp (2 * Real.pi * Complex.I * (-(m : ℂ)) * (Real.pi * Complex.I / logq)))
        = (-1 : ℂ) ^ m * (qh ^ (m ^ 2) *
            Complex.exp (2 * Real.pi * Complex.I * (-(m : ℂ)) * (Real.pi * Complex.I / logq))) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * t)) := by ring
      _ = _ := by rw [hqpow_neg m]
  have hs1 : Summable fun m : ℕ ↦ g (m + 1) :=
    hsum.comp_injective fun (a b : ℕ) (h : (a : ℤ) + 1 = (b : ℤ) + 1) ↦ by omega
  have hs2 : Summable fun m : ℕ ↦ g (-(m + 1 : ℤ)) :=
    hsum.comp_injective fun (a b : ℕ) (h : -((a : ℤ) + 1) = -((b : ℤ) + 1)) ↦ by omega
  have hs_pos : Summable fun m : ℕ ↦
      -((-1 : ℂ) ^ m * qh ^ (m * (m + 1)) *
        Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t)) :=
    hs1.congr fun m ↦ by simpa only [Nat.cast_add, Nat.cast_one] using hg_pos m
  have hs_neg : Summable fun m : ℕ ↦
      (-1 : ℂ) ^ m * qh ^ (m * (m + 1)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * t)) :=
    (hsum.comp_injective fun (a b : ℕ) (h : -(a : ℤ) = -(b : ℤ)) ↦ by omega).congr hg_neg
  have hsp := tsum_of_add_one_of_neg_add_one hs1 hs2
  have h1 : (∑' m : ℕ, g (m + 1)) =
      ∑' m : ℕ, -((-1 : ℂ) ^ m * qh ^ (m * (m + 1)) *
        Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t)) :=
    tsum_congr fun m ↦ by simpa only [Nat.cast_add, Nat.cast_one] using hg_pos m
  have h2 : (∑' m : ℕ, g (-(m + 1 : ℤ))) =
      ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * qh ^ ((m + 1) * (m + 1 + 1)) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t)) :=
    tsum_congr fun m ↦ by simpa only [Nat.cast_add, Nat.cast_one] using hg_neg (m + 1)
  have h0 : g 0 = (-1 : ℂ) ^ 0 * qh ^ (0 * (0 + 1)) *
      Complex.exp (-(2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) * t)) := by
    simpa only [Nat.cast_zero, Int.cast_zero, neg_zero] using hg_neg 0
  change (∑' n : ℤ, g n) = _
  rw [hsp, h1, h2, h0, add_assoc, ← hs_neg.tsum_eq_zero_add, ← hs_pos.tsum_add hs_neg]
  refine tsum_congr fun m ↦ ?_; ring

/-- Negative-argument relation `\eqref{PqMinus}` on the logarithmic cover:
$\mathcal{P}_q(e^{\pi i} q^t) = -i e^{\pi i t} \hat{q}^{-1/4}
\theta_1(\pi t, -\frac{2\pi i}{\ln q})$. -/
theorem qPeriodicPLog_neg_qpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (t : ℂ) :
    qPeriodicPLog q (Real.pi * Complex.I + t * (Real.log q : ℂ)) =
      -Complex.I * Complex.exp (Real.pi * Complex.I * t) * (qHat q : ℂ) ^ (-1 / 4 : ℂ) *
        jacobiTheta₁ (Real.pi * t) (-(2 * Real.pi * Complex.I) / (Real.log q : ℂ)) := by
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero' hq0 hq1
  set qh : ℂ := (qHat q : ℂ)
  set τ : ℂ := -(2 * Real.pi * Complex.I) / (Real.log q : ℂ)
  have hτ_im : 0 < τ.im := by
    dsimp [τ]
    have hre : -(2 * Real.pi * Complex.I) / (Real.log q : ℂ) =
        Complex.I * ((2 * Real.pi / (-Real.log q) : ℝ) : ℂ) := by push_cast; ring
    rw [hre, Complex.I_mul_im, Complex.ofReal_re]
    exact div_pos (mul_pos two_pos Real.pi_pos) (neg_pos.mpr (Real.log_neg hq0 hq1))
  have hsplit : Real.pi * Complex.I + t * (Real.log q : ℂ) =
      (t + Real.pi * Complex.I / (Real.log q : ℂ)) * (Real.log q : ℂ) := by
    field_simp [hlogq]; ring
  have hqhat_quarter :
      Complex.exp (2 * Real.pi * Complex.I * τ / 8) = qh ^ (1 / 4 : ℂ) := by
    dsimp [qh, τ]
    rw [cpow_ofReal_pos (qHat_pos hq0), qHat_def, Real.log_exp]
    congr 1; push_cast
    field_simp [hlogq]; rw [Complex.I_sq]; ring
  have hqhat_pow : ∀ n : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * τ) ^ (n * (n + 1) / 2) = qh ^ (n * (n + 1)) := by
    intro n; rw [← Complex.exp_nat_mul]
    dsimp [qh, τ]; rw [qHat_def, Complex.ofReal_exp, ← Complex.exp_nat_mul]
    congr 1
    have hdiv : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    have hdivc : ((n * (n + 1) / 2 : ℕ) : ℂ) * 2 = ((n * (n + 1) : ℕ) : ℂ) := by
      exact_mod_cast (by omega : (n * (n + 1) / 2) * 2 = n * (n + 1))
    have hτ' : 2 * Real.pi * Complex.I * τ = 4 * (Real.pi : ℂ) ^ 2 / (Real.log q : ℂ) := by
      dsimp [τ]; field_simp [hlogq]; rw [Complex.I_sq]; ring
    rw [hτ']
    calc ((n * (n + 1) / 2 : ℕ) : ℂ) * (4 * (Real.pi : ℂ) ^ 2 / (Real.log q : ℂ))
        = (((n * (n + 1) / 2 : ℕ) : ℂ) * 2) * (2 * (Real.pi : ℂ) ^ 2 / (Real.log q : ℂ)) := by ring
      _ = ((n * (n + 1) : ℕ) : ℂ) * (2 * (Real.pi : ℂ) ^ 2 / (Real.log q : ℂ)) := by rw [hdivc]
      _ = _ := by push_cast; ring
  have hqhat_cancel : qh ^ (-1 / 4 : ℂ) * qh ^ (1 / 4 : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (qHat_pos hq0).ne')]; norm_num
  have hqpow_pos : ∀ m : ℕ, qh ^ ((m + 1) ^ 2) * Complex.exp (2 * Real.pi * Complex.I *
      ((m + 1 : ℕ) : ℂ) * (Real.pi * Complex.I / (Real.log q : ℂ))) = qh ^ (m * (m + 1)) := by
    intro m; dsimp [qh]
    rw [qHat_def, Complex.ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_nat_mul]
    congr 1; push_cast; field_simp [hlogq]; rw [Complex.I_sq]; ring
  have hqpow_neg : ∀ m : ℕ, qh ^ (m ^ 2) * Complex.exp (2 * Real.pi * Complex.I *
      (-(m : ℂ)) * (Real.pi * Complex.I / (Real.log q : ℂ))) = qh ^ (m * (m + 1)) := by
    intro m; dsimp [qh]
    rw [qHat_def, Complex.ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_nat_mul]
    congr 1; push_cast; field_simp [hlogq]; rw [Complex.I_sq]; ring
  have hsum : Summable fun n : ℤ ↦ (-1 : ℂ) ^ n * qh ^ (n.natAbs ^ 2) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) *
        (t + Real.pi * Complex.I / (Real.log q : ℂ))) :=
    summable_fourier_qHat_aux hq0 hq1 (t + Real.pi * Complex.I / (Real.log q : ℂ))
  rw [hsplit, qPeriodicPLog_qpow_eq_fourier hq0 hq1,
    fourier_neg_split qh t (Real.log q : ℂ) hqpow_pos hqpow_neg hsum,
    jacobiTheta₁_def, hqhat_quarter]
  have hpref : -Complex.I * Complex.exp (Real.pi * Complex.I * t) * qh ^ (-1 / 4 : ℂ) *
        (2 * qh ^ (1 / 4 : ℂ) * ∑' n : ℕ, (-1 : ℂ) ^ n *
          Complex.exp (2 * Real.pi * Complex.I * τ) ^ (n * (n + 1) / 2) *
          Complex.sin ((2 * (n : ℂ) + 1) * (Real.pi * t))) =
      (-2 * Complex.I * Complex.exp (Real.pi * Complex.I * t)) *
        ∑' n : ℕ, (-1 : ℂ) ^ n * Complex.exp (2 * Real.pi * Complex.I * τ) ^ (n * (n + 1) / 2) *
          Complex.sin ((2 * (n : ℂ) + 1) * (Real.pi * t)) := by
    set S : ℂ := ∑' n : ℕ, (-1 : ℂ) ^ n *
      Complex.exp (2 * Real.pi * Complex.I * τ) ^ (n * (n + 1) / 2) *
      Complex.sin ((2 * (n : ℂ) + 1) * (Real.pi * t))
    calc -Complex.I * Complex.exp (Real.pi * Complex.I * t) * qh ^ (-1 / 4 : ℂ) *
          (2 * qh ^ (1 / 4 : ℂ) * S)
        = (-2 * Complex.I * Complex.exp (Real.pi * Complex.I * t)) *
            (qh ^ (-1 / 4 : ℂ) * qh ^ (1 / 4 : ℂ)) * S := by ring
      _ = (-2 * Complex.I * Complex.exp (Real.pi * Complex.I * t)) * S := by
          rw [hqhat_cancel, mul_one]
  rw [hpref, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [hqhat_pow m]
  have hsin_eq :
      -2 * Complex.I * Complex.exp (Real.pi * Complex.I * t) *
          Complex.sin ((2 * (m : ℂ) + 1) * (Real.pi * t)) =
        -Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t) +
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * t)) := by
    rw [Complex.sin]
    have ha : Complex.exp (Real.pi * Complex.I * t) *
        Complex.exp (-((2 * (m : ℂ) + 1) * (Real.pi * t)) * Complex.I) =
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * t)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hb : Complex.exp (Real.pi * Complex.I * t) *
        Complex.exp ((2 * (m : ℂ) + 1) * (Real.pi * t) * Complex.I) =
        Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * t) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc -2 * Complex.I * Complex.exp (Real.pi * Complex.I * t) *
          ((Complex.exp (-((2 * (m : ℂ) + 1) * (Real.pi * t)) * Complex.I) -
            Complex.exp ((2 * (m : ℂ) + 1) * (Real.pi * t) * Complex.I)) * Complex.I / 2)
        = -(Complex.I * Complex.I) * (Complex.exp (Real.pi * Complex.I * t) *
            Complex.exp (-((2 * (m : ℂ) + 1) * (Real.pi * t)) * Complex.I) -
            Complex.exp (Real.pi * Complex.I * t) *
            Complex.exp ((2 * (m : ℂ) + 1) * (Real.pi * t) * Complex.I)) := by ring
      _ = _ := by rw [hI2, ha, hb]; ring
  rw [← hsin_eq]; ring

/-- Negative-argument relation `\eqref{PqMinus}` for `qPeriodicP` on real $t$:
$\mathcal{P}_q(-q^t) = -i e^{\pi i t} \hat{q}^{-1/4} \theta_1(\pi t, -\frac{2\pi i}{\ln q})$. -/
theorem qPeriodicP_neg_qpow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (t : ℝ) :
    qPeriodicP q (-((q : ℂ) ^ (t : ℂ))) =
      -Complex.I * Complex.exp (Real.pi * Complex.I * (t : ℂ)) * (qHat q : ℂ) ^ (-1 / 4 : ℂ) *
        jacobiTheta₁ (Real.pi * (t : ℂ)) (-(2 * Real.pi * Complex.I) / (Real.log q : ℂ)) := by
  have him : (Real.pi * Complex.I + (t : ℂ) * (Real.log q : ℂ)).im ∈
      Set.Ioc (-Real.pi) Real.pi := by
    simp [Complex.add_im, Complex.mul_im, Real.pi_pos]
  have hexp : Complex.exp (Real.pi * Complex.I + (t : ℂ) * (Real.log q : ℂ)) =
      -((q : ℂ) ^ (t : ℂ)) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, cpow_ofReal_pos hq0]; ring
  rw [← hexp, qPeriodicP_eq_qPeriodicPLog_of_im_mem hq0 him]
  exact qPeriodicPLog_neg_qpow hq0 hq1 (t : ℂ)

private lemma qPochhammer_prod_log {qh u : ℂ} (hqh : ‖qh‖ < 1) (hu : ‖qh * u‖ < 1) :
    Multipliable (fun m : ℕ ↦ 1 - qh ^ (2 * m + 1) * u) ∧
    Summable (fun m : ℕ ↦ qh ^ (2 * m + 1) * u) ∧
    (∀ m : ℕ, ‖qh ^ (2 * m + 1) * u‖ < 1) ∧
    (∏' m : ℕ, (1 - qh ^ (2 * m + 1) * u)) =
      Complex.exp (∑' m : ℕ, Complex.log (1 - qh ^ (2 * m + 1) * u)) := by
  have hq2_lt : ‖qh ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqh two_ne_zero
  have hr_bound : ∀ m : ℕ, ‖qh ^ (2 * m + 1) * u‖ < 1 := fun m ↦ by
    rw [norm_mul, norm_pow, pow_add, pow_one, mul_assoc]
    calc ‖qh‖ ^ (2 * m) * (‖qh‖ * ‖u‖)
        ≤ 1 * (‖qh‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hqh.le) (by positivity)
      _ = ‖qh * u‖ := by rw [one_mul, norm_mul]
      _ < 1 := hu
  have hr_sum : Summable fun m : ℕ ↦ qh ^ (2 * m + 1) * u := by
    refine ((summable_geometric_of_lt_one (norm_nonneg (qh ^ 2)) hq2_lt).mul_right
      ‖qh * u‖).of_norm_bounded fun m ↦ ?_
    rw [norm_mul, norm_pow, pow_add, pow_one, norm_pow, pow_mul, norm_mul, mul_assoc]
  have hr_neg_sum : Summable fun m : ℕ ↦ -(qh ^ (2 * m + 1) * u) := hr_sum.neg
  have hmult : Multipliable fun m : ℕ ↦ 1 - qh ^ (2 * m + 1) * u := by
    simpa only [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable hr_neg_sum
  have hlog_sum : Summable fun m : ℕ ↦ Complex.log (1 - qh ^ (2 * m + 1) * u) := by
    simpa only [sub_eq_add_neg] using Complex.summable_log_one_add_of_summable hr_neg_sum
  have hprod_exp : (∏' m : ℕ, (1 - qh ^ (2 * m + 1) * u)) =
      Complex.exp (∑' m : ℕ, Complex.log (1 - qh ^ (2 * m + 1) * u)) := by
    refine (Complex.cexp_tsum_eq_tprod (fun m hz ↦ ?_) hlog_sum).symm
    have := hr_bound m; rw [← sub_eq_zero.mp hz, norm_one] at this; exact lt_irrefl 1 this
  exact ⟨hmult, hr_sum, hr_bound, hprod_exp⟩

private lemma qPochhammer_col_tsum {qh u : ℂ} (hqh : ‖qh‖ < 1) (n : ℕ) :
    (∑' m : ℕ, (qh ^ (2 * m + 1) * u) ^ (n + 1) / ((n : ℂ) + 1)) =
      (qh ^ (n + 1) * u ^ (n + 1)) / (((n + 1 : ℕ) : ℂ) * (1 - (qh ^ 2) ^ (n + 1))) := by
  have hq2_lt : ‖qh ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqh two_ne_zero
  have hgeom : HasSum (fun m : ℕ ↦ ((qh ^ 2) ^ (n + 1)) ^ m) (1 - (qh ^ 2) ^ (n + 1))⁻¹ :=
    hasSum_geometric_of_norm_lt_one (by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq2_lt (Nat.succ_ne_zero n))
  calc (∑' m : ℕ, (qh ^ (2 * m + 1) * u) ^ (n + 1) / ((n : ℂ) + 1))
      = ∑' m : ℕ, ((qh ^ (n + 1) * u ^ (n + 1)) / ((n + 1 : ℕ) : ℂ)) *
          ((qh ^ 2) ^ (n + 1)) ^ m := by
        refine tsum_congr fun m ↦ ?_
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
          show (2 * m + 1) * (n + 1) = (n + 1) + 2 * (n + 1) * m by ring, pow_add,
          Nat.cast_add, Nat.cast_one]
        ring
    _ = ((qh ^ (n + 1) * u ^ (n + 1)) / ((n + 1 : ℕ) : ℂ)) *
          ∑' m : ℕ, ((qh ^ 2) ^ (n + 1)) ^ m := tsum_mul_left
    _ = ((qh ^ (n + 1) * u ^ (n + 1)) / ((n + 1 : ℕ) : ℂ)) *
          (1 - (qh ^ 2) ^ (n + 1))⁻¹ := by rw [hgeom.tsum_eq]
    _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv]

private lemma qPochhammer_col_summable {qh u : ℂ} (hqh : ‖qh‖ < 1) (hu : ‖qh * u‖ < 1) :
    Summable fun n : ℕ ↦ (qh ^ (n + 1) * u ^ (n + 1)) /
      (((n + 1 : ℕ) : ℂ) * (1 - (qh ^ 2) ^ (n + 1))) := by
  have hq2_lt : ‖qh ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqh two_ne_zero
  have hgeom : Summable fun n : ℕ ↦ (1 - ‖qh ^ 2‖)⁻¹ * ‖qh * u‖ ^ (n + 1) :=
    ((summable_geometric_of_lt_one (norm_nonneg _) hu).comp_injective Nat.succ_injective).mul_left _
  refine hgeom.of_norm_bounded fun n ↦ ?_
  have hden_pos : 0 < 1 - ‖qh ^ 2‖ := sub_pos.mpr hq2_lt
  have hlow : 1 - ‖qh ^ 2‖ ≤ ‖((n + 1 : ℕ) : ℂ)‖ * ‖1 - (qh ^ 2) ^ (n + 1)‖ := by
    have hp : ‖(qh ^ 2) ^ (n + 1)‖ ≤ ‖qh ^ 2‖ := by
      rw [norm_pow (qh ^ 2), pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq2_lt.le)
    have h1 : 1 - ‖qh ^ 2‖ ≤ 1 - ‖(qh ^ 2) ^ (n + 1)‖ := sub_le_sub_left hp 1
    have h2 : 1 - ‖(qh ^ 2) ^ (n + 1)‖ ≤ ‖1 - (qh ^ 2) ^ (n + 1)‖ := by
      simpa only [norm_one] using norm_sub_norm_le 1 ((qh ^ 2) ^ (n + 1))
    have h3 : (1 : ℝ) ≤ ‖((n + 1 : ℕ) : ℂ)‖ := by
      rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos n
    calc 1 - ‖qh ^ 2‖ ≤ 1 * ‖1 - (qh ^ 2) ^ (n + 1)‖ := by linarith
      _ ≤ ‖((n + 1 : ℕ) : ℂ)‖ * ‖1 - (qh ^ 2) ^ (n + 1)‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  rw [norm_div, div_eq_mul_inv, mul_comm, ← mul_pow, norm_mul ((n + 1 : ℕ) : ℂ)]
  exact mul_le_mul (inv_anti₀ hden_pos hlow) (le_of_eq (norm_pow (qh * u) (n + 1)))
    (by positivity) (by positivity)

private lemma qPochhammer_prod_factor {qh u : ℂ} (hqh : ‖qh‖ < 1) (hu : ‖qh * u‖ < 1) :
    Multipliable (fun m : ℕ ↦ 1 - qh ^ (2 * m + 1) * u) ∧
    Summable (fun n : ℕ ↦ (qh ^ (n + 1) * u ^ (n + 1)) /
      (((n + 1 : ℕ) : ℂ) * (1 - (qh ^ 2) ^ (n + 1)))) ∧
    (∏' m : ℕ, (1 - qh ^ (2 * m + 1) * u)) =
      Complex.exp (-(∑' n : ℕ, (qh ^ (n + 1) * u ^ (n + 1)) /
        (((n + 1 : ℕ) : ℂ) * (1 - (qh ^ 2) ^ (n + 1))))) := by
  obtain ⟨hmult, _, hr_bound, hprod_exp⟩ := qPochhammer_prod_log hqh hu
  have hq2_lt : ‖qh ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqh two_ne_zero
  have hdbl : Summable (Function.uncurry fun m n : ℕ ↦
      (qh ^ (2 * m + 1) * u) ^ (n + 1) / ((n : ℂ) + 1)) := by
    have hprod_sum : Summable fun p : ℕ × ℕ ↦ ‖qh ^ 2‖ ^ p.1 * ‖qh * u‖ ^ (p.2 + 1) :=
      (summable_geometric_of_lt_one (norm_nonneg (qh ^ 2)) hq2_lt).mul_of_nonneg
        ((summable_geometric_of_lt_one (norm_nonneg (qh * u)) hu).comp_injective
          Nat.succ_injective)
        (fun _ ↦ pow_nonneg (norm_nonneg _) _) (fun _ ↦ pow_nonneg (norm_nonneg _) _)
    refine hprod_sum.of_norm_bounded fun ⟨m, n⟩ ↦ ?_
    simp only [Function.uncurry, norm_div, norm_pow]
    have hden : (1 : ℝ) ≤ ‖(n : ℂ) + 1‖ := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos n
    have h1 : ‖qh ^ (2 * m + 1) * u‖ ^ (n + 1) / ‖(n : ℂ) + 1‖ ≤
        ‖qh ^ (2 * m + 1) * u‖ ^ (n + 1) := div_le_self (by positivity) hden
    have h2 : ‖qh ^ (2 * m + 1) * u‖ = ‖qh ^ 2‖ ^ m * ‖qh * u‖ := by
      rw [norm_mul, norm_pow, pow_add, pow_one, norm_pow, pow_mul, norm_mul, mul_assoc]
    have h3 : (‖qh ^ 2‖ ^ m) ^ (n + 1) ≤ (‖qh‖ ^ 2) ^ m := by
      rw [← pow_mul, ← norm_pow qh 2]
      exact pow_le_pow_of_le_one (norm_nonneg _) hq2_lt.le
        (Nat.le_mul_of_pos_right m (Nat.succ_pos n))
    refine h1.trans ?_
    rw [h2, mul_pow]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have h1 : (∑' m : ℕ, -Complex.log (1 - qh ^ (2 * m + 1) * u)) =
      ∑' m : ℕ, ∑' n : ℕ, (qh ^ (2 * m + 1) * u) ^ (n + 1) / ((n : ℂ) + 1) :=
    tsum_congr fun m ↦ (Complex.hasSum_taylorSeries_neg_log' (hr_bound m)).tsum_eq.symm
  have h2 : (∑' m : ℕ, ∑' n : ℕ, (qh ^ (2 * m + 1) * u) ^ (n + 1) / ((n : ℂ) + 1)) =
      ∑' n : ℕ, ∑' m : ℕ, (qh ^ (2 * m + 1) * u) ^ (n + 1) / ((n : ℂ) + 1) :=
    (Summable.tsum_comm hdbl).symm
  have h3 : (∑' n : ℕ, ∑' m : ℕ, (qh ^ (2 * m + 1) * u) ^ (n + 1) / ((n : ℂ) + 1)) =
      ∑' n : ℕ, (qh ^ (n + 1) * u ^ (n + 1)) /
        (((n + 1 : ℕ) : ℂ) * (1 - (qh ^ 2) ^ (n + 1))) :=
    tsum_congr (fun n ↦ qPochhammer_col_tsum (u := u) hqh n)
  have hswap : -(∑' m : ℕ, Complex.log (1 - qh ^ (2 * m + 1) * u)) =
      ∑' n : ℕ, (qh ^ (n + 1) * u ^ (n + 1)) /
        (((n + 1 : ℕ) : ℂ) * (1 - (qh ^ 2) ^ (n + 1))) := by
    rw [← tsum_neg, h1, h2, h3]
  refine ⟨hmult, qPochhammer_col_summable hqh hu, ?_⟩
  calc (∏' m : ℕ, (1 - qh ^ (2 * m + 1) * u))
      = Complex.exp (∑' m : ℕ, Complex.log (1 - qh ^ (2 * m + 1) * u)) := hprod_exp
    _ = Complex.exp (-(∑' n : ℕ, (qh ^ (n + 1) * u ^ (n + 1)) /
          (((n + 1 : ℕ) : ℂ) * (1 - (qh ^ 2) ^ (n + 1))))) := by rw [← hswap, neg_neg]

/-- Infinite-product / exponential-sum identity `\eqref{qperiodic}` on the slit plane:
$\mathcal{P}_q(\tau) = (\hat{q}^2; \hat{q}^2)_\infty \exp\bigl(\sum_{n=0}^\infty
\frac{\cos(2(n+1)\pi \ln\tau / \ln q)}{(n+1)\sinh((n+1)\ln\hat{q})}\bigr)$
for $\tau \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem qPeriodicP_eq_qPochhammerInf_mul_exp {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {τ : ℂ}
    (hτ : τ ∈ Complex.slitPlane) :
    qPeriodicP q τ =
      TauCeti.qPochhammerInf ((qHat q : ℂ) ^ 2) ((qHat q : ℂ) ^ 2) *
        Complex.exp (∑' n : ℕ,
          Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (Complex.log τ / (Real.log q : ℂ))) /
            (((n + 1 : ℕ) : ℂ) * Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)))) := by
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero' hq0 hq1
  have hτ0 : τ ≠ 0 := Complex.slitPlane_ne_zero hτ
  have harg_lt : |τ.arg| < Real.pi := slitPlane_abs_arg_lt_pi hτ
  set qh : ℂ := (qHat q : ℂ)
  have hqh_pos : 0 < qHat q := qHat_pos hq0
  have hqh_norm : ‖qh‖ < 1 := qHat_norm_lt_one hq0 hq1
  set t : ℂ := Complex.log τ / (Real.log q : ℂ)
  have ht_mul : t * (Real.log q : ℂ) = Complex.log τ := div_mul_cancel₀ _ hlogq
  have him_mem : (t * (Real.log q : ℂ)).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [ht_mul, Complex.log_im]; obtain ⟨h1, h2⟩ := abs_lt.mp harg_lt; exact ⟨h1, h2.le⟩
  have hP_eq : qPeriodicP q τ = qPeriodicPLog q (t * (Real.log q : ℂ)) := by
    conv_lhs => rw [← Complex.exp_log hτ0, ← ht_mul]
    exact qPeriodicP_eq_qPeriodicPLog_of_im_mem hq0 him_mem
  set tau' : ℂ := -(2 * Real.pi * Complex.I) / (Real.log q : ℂ)
  have htau'_im : 0 < tau'.im := by
    dsimp [tau']
    have hre : -(2 * Real.pi * Complex.I) / (Real.log q : ℂ) =
        Complex.I * ((2 * Real.pi / (-Real.log q) : ℝ) : ℂ) := by push_cast; ring
    rw [hre, Complex.I_mul_im, Complex.ofReal_re]
    exact div_pos (mul_pos two_pos Real.pi_pos) (neg_pos.mpr (Real.log_neg hq0 hq1))
  have hs_exp : Complex.exp (Real.pi * Complex.I * tau') = qh := by
    dsimp [qh, tau']; rw [qHat_def, Complex.ofReal_exp]; congr 1; push_cast
    field_simp [hlogq]; rw [Complex.I_sq]; ring
  have hq_exp : Complex.exp (2 * Real.pi * Complex.I * tau') = qh ^ 2 := by
    rw [show 2 * Real.pi * Complex.I * tau' = ((2 : ℕ) : ℂ) * (Real.pi * Complex.I * tau') by
      push_cast; ring, Complex.exp_nat_mul, hs_exp]
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)
  have hw_exp : Complex.exp (2 * Real.pi * Complex.I * (t - 1 / 2)) = -w := by
    rw [mul_sub, Complex.exp_sub,
      show 2 * Real.pi * Complex.I * (1 / 2) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I, div_neg, div_one]
  have hq2_lt : ‖qh ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqh_norm two_ne_zero
  have hm_base : Multipliable fun m : ℕ ↦ 1 - (qh ^ 2) ^ (m + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq2_lt (1 : ℂ)
  have hq2_prod : (∏' m : ℕ, (1 - (qh ^ 2) ^ (m + 1))) =
      TauCeti.qPochhammerInf (qh ^ 2) (qh ^ 2) := by
    have ht1 : Tendsto (fun N : ℕ ↦ (1 - qh ^ 2) *
          ∏ n ∈ Finset.range N, (1 - (qh ^ 2) ^ (n + 1) * qh ^ 2))
        atTop (nhds (TauCeti.qPochhammerInf (qh ^ 2) (qh ^ 2))) := by
      rw [TauCeti.qPochhammerInf_def]
      exact (TauCeti.multipliable_one_sub_pow_mul hq2_lt
        (qh ^ 2)).tendsto_prod_tprod_nat.const_mul _
    have ht2 : Tendsto (fun N : ℕ ↦ ∏ m ∈ Finset.range (N + 1), (1 - (qh ^ 2) ^ (m + 1)))
        atTop (nhds (∏' m : ℕ, (1 - (qh ^ 2) ^ (m + 1)))) :=
      hm_base.tendsto_prod_tprod_nat.comp (tendsto_add_atTop_nat 1)
    have heq : (fun N : ℕ ↦ (1 - qh ^ 2) *
          ∏ n ∈ Finset.range N, (1 - (qh ^ 2) ^ (n + 1) * qh ^ 2)) =
        fun N : ℕ ↦ ∏ m ∈ Finset.range (N + 1), (1 - (qh ^ 2) ^ (m + 1)) := by
      ext N; rw [Finset.prod_range_succ', pow_one, mul_comm (∏ x ∈ Finset.range N, _)]
      refine congrArg ((1 - qh ^ 2) * ·) (Finset.prod_congr rfl fun n _ ↦ ?_)
      rw [pow_succ', mul_comm (qh ^ 2)]; ring
    rw [heq] at ht1; exact (tendsto_nhds_unique ht1 ht2).symm
  have hre_w : (2 * Real.pi * Complex.I * t).re = 2 * Real.pi * (-τ.arg / Real.log q) := by
    have him_t : t.im = τ.arg / Real.log q := by
      dsimp [t]; rw [Complex.div_ofReal_im, Complex.log_im]
    rw [show 2 * Real.pi * Complex.I * t = ((2 * Real.pi : ℝ) : ℂ) * (Complex.I * t) by
      push_cast; ring, Complex.re_ofReal_mul, Complex.I_mul_re, him_t]
    ring
  have hlogq_neg : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hw_bound : ‖qh * w‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hqh_pos.le, Complex.norm_exp, hre_w, qHat_def,
      ← Real.exp_add, Real.exp_lt_one_iff]
    rw [show 2 * Real.pi ^ 2 / Real.log q + 2 * Real.pi * (-τ.arg / Real.log q) =
        2 * Real.pi * (τ.arg - Real.pi) / (-Real.log q) by field_simp [hlogq_neg.ne']; ring]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos two_pos Real.pi_pos)
      (sub_neg.mpr (abs_lt.mp harg_lt).2)) hlogq_neg
  have hwinv_bound : ‖qh * w⁻¹‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hqh_pos.le, norm_inv, Complex.norm_exp, hre_w,
      ← Real.exp_neg, qHat_def, ← Real.exp_add, Real.exp_lt_one_iff]
    rw [show 2 * Real.pi ^ 2 / Real.log q + -(2 * Real.pi * (-τ.arg / Real.log q)) =
        -2 * Real.pi * (Real.pi + τ.arg) / (-Real.log q) by field_simp [hlogq_neg.ne']]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
      Real.pi_pos) (by linarith [(abs_lt.mp harg_lt).1])) hlogq_neg
  obtain ⟨hm_w, hs_w, hp_w⟩ := qPochhammer_prod_factor hqh_norm hw_bound
  obtain ⟨hm_winv, hs_winv, hp_winv⟩ := qPochhammer_prod_factor hqh_norm hwinv_bound
  rw [hP_eq, qPeriodicPLog_qpow_eq_jacobiTheta₂ hq0 hq1 t,
    Complex.jacobiTheta₂_eq_tprod htau'_im (t - 1 / 2)]
  have hterm : (fun m : ℕ ↦ (1 - Complex.exp (2 * Real.pi * Complex.I * tau') ^ (m + 1)) *
      (1 + Complex.exp (Real.pi * Complex.I * tau') ^ (2 * m + 1) *
        Complex.exp (2 * Real.pi * Complex.I * (t - 1 / 2))) *
      (1 + Complex.exp (Real.pi * Complex.I * tau') ^ (2 * m + 1) *
        (Complex.exp (2 * Real.pi * Complex.I * (t - 1 / 2)))⁻¹)) =
      fun m : ℕ ↦ (1 - (qh ^ 2) ^ (m + 1)) *
        (1 - qh ^ (2 * m + 1) * w) * (1 - qh ^ (2 * m + 1) * w⁻¹) := by
    ext m; rw [hq_exp, hs_exp, hw_exp]; ring
  rw [hterm, (hm_base.mul hm_w).tprod_mul hm_winv, hm_base.tprod_mul hm_w, hq2_prod,
    hp_w, hp_winv, mul_assoc (TauCeti.qPochhammerInf _ _), ← Complex.exp_add]
  congr 2
  rw [← neg_add, ← hs_w.tsum_add hs_winv, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  have hcos : w ^ (n + 1) + (w⁻¹) ^ (n + 1) =
      2 * Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * t) := by
    dsimp [w]
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul, Complex.cos]
    have ha : (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * t) * Complex.I =
        ((n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * t) := by ring
    have hb : -(2 * Real.pi * ((n + 1 : ℕ) : ℂ) * t) * Complex.I =
        ((n + 1 : ℕ) : ℂ) * -(2 * Real.pi * Complex.I * t) := by ring
    rw [ha, hb]; ring
  have hsinh : Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)) =
      (qh ^ (n + 1) - (qh ^ (n + 1))⁻¹) / 2 := by
    have hlog_qh : (Real.log (qHat q) : ℂ) = Complex.log qh := by
      dsimp [qh]; rw [Complex.ofReal_log hqh_pos.le]
    rw [Complex.sinh, hlog_qh, Complex.exp_nat_mul,
      Complex.exp_log (Complex.ofReal_ne_zero.mpr hqh_pos.ne'), Complex.exp_neg,
      Complex.exp_nat_mul, Complex.exp_log (Complex.ofReal_ne_zero.mpr hqh_pos.ne')]
  have hqh_ne : qh ^ (n + 1) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hqh_pos.ne')
  have hq2_ne : 1 - (qh ^ 2) ^ (n + 1) ≠ 0 := by
    intro h
    have hlt : ‖(qh ^ 2) ^ (n + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq2_lt (Nat.succ_ne_zero n)
    rw [← sub_eq_zero.mp h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hsinh_ne : Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)) ≠ 0 := by
    rw [hsinh]; intro h
    have h1 : qh ^ (n + 1) = (qh ^ (n + 1))⁻¹ :=
      sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right two_ne_zero)
    have h2 : (qh ^ 2) ^ (n + 1) = 1 := by
      rw [← pow_mul, mul_comm 2, pow_mul, sq]
      calc qh ^ (n + 1) * qh ^ (n + 1) = qh ^ (n + 1) * (qh ^ (n + 1))⁻¹ := by rw [← h1]
        _ = 1 := mul_inv_cancel₀ hqh_ne
    exact hq2_ne (sub_eq_zero.mpr h2.symm)
  have hpow2 : (qh ^ 2) ^ (n + 1) = qh ^ (n + 1) * qh ^ (n + 1) := by
    rw [← pow_mul, ← pow_add, two_mul]
  have hsinh' : Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat q) : ℂ)) =
      (qh ^ (n + 1) * qh ^ (n + 1) - 1) / (2 * qh ^ (n + 1)) := by
    rw [hsinh]
    calc (qh ^ (n + 1) - (qh ^ (n + 1))⁻¹) / 2
        = ((qh ^ (n + 1) - (qh ^ (n + 1))⁻¹) * qh ^ (n + 1)) / (2 * qh ^ (n + 1)) := by
          rw [mul_div_mul_right _ _ hqh_ne]
      _ = (qh ^ (n + 1) * qh ^ (n + 1) - 1) / (2 * qh ^ (n + 1)) := by
          rw [sub_mul, inv_mul_cancel₀ hqh_ne]
  have hn_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [hsinh'] at hsinh_ne ⊢
  rw [← add_div, ← mul_add, hcos]
  rw [hpow2] at hq2_ne ⊢
  set A : ℂ := qh ^ (n + 1)
  set C : ℂ := Complex.cos (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * (Complex.log τ / (Real.log q : ℂ)))
  have hA2 : 1 - A ^ 2 ≠ 0 := by rw [sq]; exact hq2_ne
  have hA2' : A ^ 2 - 1 ≠ 0 := fun h ↦ hA2 (by linear_combination -h)
  have hden : (A ^ 2 - 1) / (2 * A) ≠ 0 :=
    div_ne_zero hA2' (mul_ne_zero two_ne_zero hqh_ne)
  change -(A * (2 * C) / (((n + 1 : ℕ) : ℂ) * (1 - A * A))) =
      C / (((n + 1 : ℕ) : ℂ) * ((A * A - 1) / (2 * A)))
  rw [← sq]
  field_simp [hqh_ne, hA2, hden, hn_ne]; ring

/-- Unit-interval normalization `\eqref{PqInt}`: for $0 < q < 1$ and any $z \in \mathbb{C}$ with
$z \ne 0$, $(-\ln q)^{-1} \int_q^1 \mathcal{P}_q(z \tau) \, \frac{d\tau}{\tau} = 1$. -/
theorem integral_qPeriodicP_eq_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ≠ 0) :
    (-(Real.log q : ℂ))⁻¹ * ∫ τ in Set.Ioc q 1, qPeriodicP q (z * (τ : ℂ)) / (τ : ℂ) = 1 := by
  have hlogq_neg : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hlogq_ne : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero' hq0 hq1
  let φ : ℝ → ℝ := fun t ↦ Real.exp (t * Real.log q)
  have hφ_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivWithinAt φ (Real.log q * φ t) (Set.Ioc 0 1) t := fun t _ ↦
    ((by simpa [φ, mul_comm] using ((hasDerivAt_id t).mul_const (Real.log q)).exp :
      HasDerivAt φ (Real.log q * φ t) t)).hasDerivWithinAt
  have hφ_inj : Set.InjOn φ (Set.Ioc 0 1) := fun a _ b _ hab ↦
    mul_right_cancel₀ (Real.log_neg hq0 hq1).ne (Real.exp_injective hab)
  have hφ_img : φ '' Set.Ioc (0 : ℝ) 1 = Set.Ico q 1 := by
    ext τ; simp only [Set.mem_image, Set.mem_Ioc, Set.mem_Ico, φ]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [← Real.exp_log hq0]
        exact Real.exp_le_exp.mpr (by nlinarith [Real.log_neg hq0 hq1])
      · rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (mul_neg_of_pos_of_neg ht0 (Real.log_neg hq0 hq1))
    · rintro ⟨hqτ, hτ1⟩
      have hτ0 : 0 < τ := hq0.trans_le hqτ
      refine ⟨Real.log τ / Real.log q,
        ⟨div_pos_of_neg_of_neg (Real.log_neg hτ0 hτ1) (Real.log_neg hq0 hq1),
          (div_le_one_of_neg (Real.log_neg hq0 hq1)).mpr (Real.log_le_log hq0 hqτ)⟩, ?_⟩
      rw [div_mul_cancel₀ _ (Real.log_neg hq0 hq1).ne, Real.exp_log hτ0]
  have hIoc_Ico : ∫ τ in Set.Ioc q 1, qPeriodicP q (z * (τ : ℂ)) / (τ : ℂ) =
      ∫ τ in Set.Ico q 1, qPeriodicP q (z * (τ : ℂ)) / (τ : ℂ) :=
    integral_Ioc_eq_integral_Ioo.trans integral_Ico_eq_integral_Ioo.symm
  have hsub : ∫ τ in Set.Ico q 1, qPeriodicP q (z * (τ : ℂ)) / (τ : ℂ) =
      (-Real.log q) • ∫ t in Set.Ioc (0 : ℝ) 1,
        qPeriodicPLog q (Complex.log z + (t : ℂ) * (Real.log q : ℂ)) := by
    rw [← hφ_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      hφ_deriv hφ_inj (fun τ ↦ qPeriodicP q (z * (τ : ℂ)) / (τ : ℂ)), ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    have hφ_pos : 0 < φ t := Real.exp_pos _
    have habs : |Real.log q * φ t| = (-Real.log q) * φ t := by
      rw [abs_mul, abs_of_neg (Real.log_neg hq0 hq1), abs_of_pos hφ_pos]
    rw [habs, real_smul, real_smul, Complex.ofReal_mul, Complex.ofReal_neg,
      show φ t = Real.exp (t * Real.log q) from rfl,
      qPeriodicP_mul_exp_eq_qPeriodicPLog hq0 hz (t * Real.log q)]
    have hφ_ne : (Real.exp (t * Real.log q) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ_pos.ne'
    calc (-Real.log q : ℂ) * (Real.exp (t * Real.log q) : ℂ) *
          (qPeriodicPLog q (Complex.log z + (t * Real.log q : ℝ)) / (Real.exp (t * Real.log q) : ℂ))
        = (-Real.log q : ℂ) * qPeriodicPLog q (Complex.log z + (t * Real.log q : ℝ)) := by
          rw [mul_assoc, mul_div_cancel₀ _ hφ_ne]
      _ = _ := by push_cast; rfl
  rw [hIoc_Ico, hsub, real_smul, Complex.ofReal_neg, ← mul_assoc,
    inv_mul_cancel₀ (neg_ne_zero.mpr hlogq_ne), one_mul]
  set w₀ : ℂ := Complex.log z / (Real.log q : ℂ)
  have hterm : ∀ t : ℝ,
      qPeriodicPLog q (Complex.log z + (t : ℂ) * (Real.log q : ℂ)) =
        ∑' n : ℤ, (-1 : ℂ) ^ n * (qHat q : ℂ) ^ (n.natAbs ^ 2) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * w₀) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) := fun t ↦ by
    rw [show Complex.log z + (t : ℂ) * (Real.log q : ℂ) = (w₀ + (t : ℂ)) * (Real.log q : ℂ) by
      dsimp [w₀]; field_simp [hlogq_ne], qPeriodicPLog_qpow_eq_fourier hq0 hq1]
    refine tsum_congr fun n ↦ ?_
    rw [mul_add, Complex.exp_add]; ring
  let g : ℤ → ℝ → ℂ := fun n t ↦
    (-1 : ℂ) ^ n * (qHat q : ℂ) ^ (n.natAbs ^ 2) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * w₀) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))
  have hg_meas : ∀ n : ℤ, AEStronglyMeasurable (g n) (volume.restrict (Set.Ioc 0 1)) := fun n ↦
    (Continuous.aestronglyMeasurable (by fun_prop))
  have hmaj : Summable fun n : ℤ ↦
      ‖(-1 : ℂ) ^ n * (qHat q : ℂ) ^ (n.natAbs ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * w₀)‖ :=
    (summable_fourier_qHat_aux hq0 hq1 w₀).norm
  have hg_lint : (∑' n : ℤ, ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖g n t‖ₑ) ≠ ⊤ := by
    have hle : ∀ n : ℤ, ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖g n t‖ₑ ≤
        ENNReal.ofReal ‖(-1 : ℂ) ^ n * (qHat q : ℂ) ^ (n.natAbs ^ 2) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * w₀)‖ := fun n ↦ by
      have hconst : ∀ t : ℝ, ‖g n t‖ =
          ‖(-1 : ℂ) ^ n * (qHat q : ℂ) ^ (n.natAbs ^ 2) *
            Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * w₀)‖ := fun t ↦ by
        dsimp [g]
        rw [norm_mul, show 2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ) =
            ((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      calc ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖g n t‖ₑ
          ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1,
              ENNReal.ofReal ‖(-1 : ℂ) ^ n * (qHat q : ℂ) ^ (n.natAbs ^ 2) *
                Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * w₀)‖ := by
            refine setLIntegral_mono' measurableSet_Ioc fun t _ ↦ ?_
            rw [← ofReal_norm (g n t), hconst t]
        _ = ENNReal.ofReal _ := by simp [Real.volume_Ioc]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hmaj]
    exact ENNReal.ofReal_ne_top
  simp_rw [hterm]
  rw [MeasureTheory.integral_tsum hg_meas hg_lint]
  have hint_n : ∀ n : ℤ, ∫ t in Set.Ioc (0 : ℝ) 1, g n t = if n = 0 then (1 : ℂ) else 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [g]
    · simp only [hn, ↓reduceIte]
      dsimp [g]
      rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
      have h0 : (∫ t in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) = 0 := by
        have hc : (2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
            (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
            (Int.cast_ne_zero.mpr hn)
        have hprim : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦
                Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (s : ℂ)) /
                  (2 * Real.pi * Complex.I * (n : ℂ)))
              (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) t := fun t _ ↦ by
          have hd := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
            (2 * Real.pi * Complex.I * (n : ℂ))).cexp.div_const (2 * Real.pi * Complex.I * (n : ℂ))
          simp only [Complex.ofRealCLM_apply] at hd
          convert hd using 1
          simp only [Complex.ofReal_one]
          field_simp [hc]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        have he1 : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (1 : ℂ)) = 1 := by
          rw [mul_one,
            show 2 * Real.pi * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring,
            Complex.exp_int_mul_two_pi_mul_I]
        simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, he1,
          sub_self]
      rw [h0, mul_zero]
  simp_rw [hint_n]
  rw [tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn; simp [hn]

/-- Theta quotient identity `\eqref{thetaquotient}`: for $0 < q < 1$, $a, b > 0$, and $x \ne 0$
with $\theta_q(b x) \ne 0$,
$\frac{\theta_q(a x)}{\theta_q(b x)} = x^{\ln(b/a)/\ln q}
\frac{\mathrm{E}_q(b) \mathcal{P}_q(a x)}{\mathrm{E}_q(a) \mathcal{P}_q(b x)}$. -/
theorem qThetaFn_div_qThetaFn_eq_pow_mul_qPeriodicP {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : 0 < a) (hb : 0 < b) {x : ℂ} (hx : x ≠ 0) (_hbx : qThetaFn (q : ℂ) ((b : ℂ) * x) ≠ 0) :
    qThetaFn (q : ℂ) ((a : ℂ) * x) / qThetaFn (q : ℂ) ((b : ℂ) * x) =
      x ^ ((Real.log (b / a) : ℂ) / (Real.log q : ℂ)) *
        (qExpKernel q (b : ℂ) * qPeriodicP q ((a : ℂ) * x) /
          (qExpKernel q (a : ℂ) * qPeriodicP q ((b : ℂ) * x))) := by
  have hlogq : (Real.log q : ℂ) ≠ 0 := log_q_ne_zero' hq0 hq1
  have hsr : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hc_ne : (qNormConst q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qNormConst_pos hq0 hq1).ne'
  have hEa_ne : qExpKernel q (a : ℂ) ≠ 0 := by rw [qExpKernel_def]; exact Complex.exp_ne_zero _
  have hEbx_ne : qExpKernel q ((b : ℂ) * x) ≠ 0 := by
    rw [qExpKernel_def]; exact Complex.exp_ne_zero _
  have hlog_div : ∀ (r : ℝ) (hr : 0 < r) (t : ℂ) (ht : t ≠ 0),
      Complex.log ((r : ℂ) * t / (Real.sqrt q : ℂ)) =
        (Real.log r : ℂ) + Complex.log t - (Real.log q : ℂ) / 2 := fun r hr t ht ↦ by
    have h1 : (r : ℂ) * t / (Real.sqrt q : ℂ) = ((r / Real.sqrt q : ℝ) : ℂ) * t := by
      push_cast; ring
    have hr_pos : 0 < r / Real.sqrt q := div_pos hr hsr
    have harg : (((r / Real.sqrt q : ℝ) : ℂ) * t).arg = t.arg := Complex.arg_real_mul t hr_pos
    apply Complex.ext
    · simp only [h1, Complex.log_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        norm_mul, Complex.norm_of_nonneg hr_pos.le,
        show ((Real.log q : ℂ) / 2).re = Real.log q / 2 by
          rw [show (Real.log q : ℂ) / 2 = ((Real.log q / 2 : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_re]]
      rw [Real.log_mul hr_pos.ne' (norm_ne_zero_iff.mpr ht), Real.log_div hr.ne' hsr.ne',
        Real.log_sqrt hq0.le]
      ring
    · simp only [h1, Complex.log_im, Complex.sub_im, Complex.add_im, Complex.ofReal_im, harg,
        show ((Real.log q : ℂ) / 2).im = 0 by simp]
      ring
  have hratio : qExpKernel q (b : ℂ) * qExpKernel q ((a : ℂ) * x) /
      (qExpKernel q (a : ℂ) * qExpKernel q ((b : ℂ) * x)) =
      x ^ (-((Real.log (b / a) : ℂ) / (Real.log q : ℂ))) := by
    rw [qExpKernel_def, qExpKernel_def, qExpKernel_def, qExpKernel_def,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub,
      show (b : ℂ) / (Real.sqrt q : ℂ) = (b : ℂ) * 1 / (Real.sqrt q : ℂ) by ring,
      show (a : ℂ) / (Real.sqrt q : ℂ) = (a : ℂ) * 1 / (Real.sqrt q : ℂ) by ring,
      hlog_div b hb 1 one_ne_zero, hlog_div a ha x hx, hlog_div a ha 1 one_ne_zero,
      hlog_div b hb x hx, Complex.log_one, add_zero, Complex.cpow_def_of_ne_zero hx,
      Real.log_div hb.ne' ha.ne', Complex.ofReal_sub]
    congr 1; field_simp [hlogq]; ring
  have hpow_cancel : x ^ ((Real.log (b / a) : ℂ) / (Real.log q : ℂ)) *
      x ^ (-((Real.log (b / a) : ℂ) / (Real.log q : ℂ))) = 1 := by
    rw [← Complex.cpow_add _ _ hx, add_neg_cancel, Complex.cpow_zero]
  rw [qPeriodicP_def, qPeriodicP_def]
  calc qThetaFn (q : ℂ) ((a : ℂ) * x) / qThetaFn (q : ℂ) ((b : ℂ) * x)
      = (x ^ ((Real.log (b / a) : ℂ) / (Real.log q : ℂ)) *
          (qExpKernel q (b : ℂ) * qExpKernel q ((a : ℂ) * x) /
            (qExpKernel q (a : ℂ) * qExpKernel q ((b : ℂ) * x)))) *
          (qThetaFn (q : ℂ) ((a : ℂ) * x) / qThetaFn (q : ℂ) ((b : ℂ) * x)) := by
          rw [hratio, hpow_cancel, one_mul]
    _ = _ := by field_simp [hlogq, hc_ne, hEa_ne, hEbx_ne]

end PqExpansions

/-! ### Properties of `\widetilde{a}_n` (`\eqref{tan}`, Recurrence, Bounds, and Normalization) -/

section ATildeProperties

private lemma summable_aTilde_term {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    Summable fun m : ℕ ↦ (-1 : ℝ) ^ m * (qHat q) ^ (m * (m + 2 * n + 1)) := by
  have hqh0 : 0 ≤ qHat q := (qHat_pos hq0).le
  have hqh1 : qHat q < 1 := qHat_lt_one hq0 hq1
  refine (summable_geometric_of_lt_one hqh0 hqh1).of_norm_bounded fun m ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Real.norm_of_nonneg (pow_nonneg hqh0 _)]
  exact pow_le_pow_of_le_one hqh0 hqh1.le (Nat.le_mul_of_pos_right m (by omega))

/-- Three-term / two-term recurrence for `aTilde` (Appendix A, Eq. (1270)):
$\hat{q}^{2n+2} \widetilde{a}_{n+1} + \widetilde{a}_n = 1$. -/
theorem aTilde_recurrence {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    qHat q ^ (2 * n + 2) * aTilde q (n + 1) + aTilde q n = 1 := by
  rw [aTilde_def, aTilde_def, (summable_aTilde_term hq0 hq1 n).tsum_eq_zero_add]
  simp only [pow_zero, zero_mul, mul_one]
  have hcancel :
      qHat q ^ (2 * n + 2) * (∑' m : ℕ, (-1 : ℝ) ^ m * qHat q ^ (m * (m + 2 * (n + 1) + 1))) +
        ∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * qHat q ^ ((m + 1) * (m + 1 + 2 * n + 1)) = 0 := by
    have h1 : Summable fun m : ℕ ↦
        qHat q ^ (2 * n + 2) * ((-1 : ℝ) ^ m * qHat q ^ (m * (m + 2 * (n + 1) + 1))) :=
      (summable_aTilde_term hq0 hq1 (n + 1)).mul_left _
    have h2 : Summable fun m : ℕ ↦ (-1 : ℝ) ^ (m + 1) * qHat q ^ ((m + 1) * (m + 1 + 2 * n + 1)) :=
      (summable_aTilde_term hq0 hq1 n).comp_injective Nat.succ_injective
    rw [← tsum_mul_left, ← h1.tsum_add h2]
    calc (∑' m : ℕ, (qHat q ^ (2 * n + 2) * ((-1 : ℝ) ^ m * qHat q ^ (m * (m + 2 * (n + 1) + 1))) +
            (-1 : ℝ) ^ (m + 1) * qHat q ^ ((m + 1) * (m + 1 + 2 * n + 1))))
        = ∑' _ : ℕ, (0 : ℝ) := by
          refine tsum_congr fun m ↦ ?_
          have hexp : 2 * n + 2 + m * (m + 2 * (n + 1) + 1) = (m + 1) * (m + 1 + 2 * n + 1) := by
            ring
          rw [show qHat q ^ (2 * n + 2) * ((-1 : ℝ) ^ m * qHat q ^ (m * (m + 2 * (n + 1) + 1))) =
              (-1 : ℝ) ^ m * qHat q ^ (2 * n + 2 + m * (m + 2 * (n + 1) + 1)) by
            rw [pow_add]; ring, hexp, pow_succ]
          ring
      _ = 0 := tsum_zero
  linarith

/-- Nonnegativity `0 ≤ aTilde q n` for $0 < q < 1$ and $n \in \mathbb{N}$ (used in Theorem 7.1). -/
theorem aTilde_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : 0 ≤ aTilde q n := by
  have hqh0 : 0 ≤ qHat q := (qHat_pos hq0).le
  have hqh1 : qHat q < 1 := qHat_lt_one hq0 hq1
  rw [aTilde_def]
  have hs := summable_aTilde_term hq0 hq1 n
  have hlim : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (2 * N),
      (-1 : ℝ) ^ m * qHat q ^ (m * (m + 2 * n + 1))) atTop
      (nhds (∑' m : ℕ, (-1 : ℝ) ^ m * qHat q ^ (m * (m + 2 * n + 1)))) :=
    hs.hasSum.tendsto_sum_nat.comp (tendsto_atTop_mono (fun N : ℕ ↦ by dsimp; omega) tendsto_id)
  refine ge_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      add_assoc]
    refine add_nonneg ih ?_
    have hsign : (-1 : ℝ) ^ (2 * N) * qHat q ^ (2 * N * (2 * N + 2 * n + 1)) +
        (-1 : ℝ) ^ (2 * N + 1) * qHat q ^ ((2 * N + 1) * (2 * N + 1 + 2 * n + 1)) =
        qHat q ^ (2 * N * (2 * N + 2 * n + 1)) -
          qHat q ^ ((2 * N + 1) * (2 * N + 1 + 2 * n + 1)) := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring
    rw [hsign, sub_nonneg]
    exact pow_le_pow_of_le_one hqh0 hqh1.le (by nlinarith)

/-- Upper bound `aTilde q n ≤ 1` for $0 < q < 1$ and $n \in \mathbb{N}$ (used in Theorem 7.1). -/
theorem aTilde_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : aTilde q n ≤ 1 := by
  have h1 := aTilde_recurrence hq0 hq1 n
  have h2 := mul_nonneg (pow_nonneg (qHat_pos hq0).le (2 * n + 2)) (aTilde_nonneg hq0 hq1 (n + 1))
  linarith

/-- Basic hypergeometric formula `\eqref{tan}` for `aTilde`:
$(\widetilde{a}_n : \mathbb{C}) = {}_1\phi_1(\hat{q}^2; 0; \hat{q}^2, \hat{q}^{2n+2})$. -/
theorem aTilde_eq_phi11 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (aTilde q n : ℂ) =
      QCalculus.basicHypergeom ![((qHat q : ℂ) ^ 2)] ![0] ((qHat q : ℂ) ^ 2)
        ((qHat q : ℂ) ^ (2 * n + 2)) := by
  rw [aTilde_def, show ((∑' m : ℕ, (-1 : ℝ) ^ m * (qHat q) ^ (m * (m + 2 * n + 1)) : ℝ) : ℂ) =
      ∑' m : ℕ, (((-1 : ℝ) ^ m * (qHat q) ^ (m * (m + 2 * n + 1)) : ℝ) : ℂ) from
    ((summable_aTilde_term hq0 hq1 n).hasSum.map Complex.ofRealCLM
      Complex.continuous_ofReal).tsum_eq.symm]
  change _ = QCalculus.phi11 ((qHat q : ℂ) ^ 2) 0 ((qHat q : ℂ) ^ 2) ((qHat q : ℂ) ^ (2 * n + 2))
  rw [QCalculus.phi11_eq_tsum]
  refine tsum_congr fun m ↦ ?_
  have hq2_ne : TauCeti.qPochhammer ((qHat q : ℂ) ^ 2) ((qHat q : ℂ) ^ 2) m ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (qHat_norm_lt_one hq0 hq1) two_ne_zero) m
  have h0 : ∀ k : ℕ, TauCeti.qPochhammer (0 : ℂ) ((qHat q : ℂ) ^ 2) k = 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [TauCeti.qPochhammer_succ, zero_mul, sub_zero, mul_one, ih]
  rw [h0 m, mul_one, div_self hq2_ne, one_mul, ← pow_mul, ← pow_mul,
    show 2 * m.choose 2 = m * (m - 1) by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
  have hexp : m * (m - 1) + (2 * n + 2) * m = m * (m + 2 * n + 1) := by
    cases m with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one]; ring
  rw [mul_assoc ((-1 : ℂ) ^ m), ← pow_add, hexp]; push_cast; ring

/-- Normalization identity (Appendix A, Eq. (1271)):
$\sum_{n=0}^\infty \frac{(-1)^n \hat{q}^{n(n+1)} \widetilde{a}_n}{(\hat{q}^2; \hat{q}^2)_n} =
(\hat{q}^2; \hat{q}^2)_\infty^2$. -/
theorem aTilde_norm_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∑' n : ℕ, (-1 : ℝ) ^ n * qHat q ^ (n * (n + 1)) * aTilde q n /
        TauCeti.qPochhammer (qHat q ^ 2) (qHat q ^ 2) n) =
      TauCeti.qPochhammerInf (qHat q ^ 2) (qHat q ^ 2) ^ 2 := by
  set x : ℝ := qHat q ^ 2
  have hx0 : 0 < x := pow_pos (qHat_pos hq0) 2
  have hx1 : x < 1 := pow_lt_one₀ (qHat_pos hq0).le (qHat_lt_one hq0 hq1) two_ne_zero
  have hx_norm : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0.le]
  have hpoch_pos : ∀ n : ℕ, 0 < TauCeti.qPochhammer x x n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [TauCeti.qPochhammer_succ]
      have hlt : x * x ^ n < 1 :=
        calc x * x ^ n ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le hx1.le) hx0.le
          _ < 1 := by linarith
      exact mul_pos ih (sub_pos.mpr hlt)
  have hpoch_inf_pos : 0 < TauCeti.qPochhammerInf x x := by
    have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hx_norm hx_norm
    have hge : 0 ≤ TauCeti.qPochhammerInf x x := by
      have hm := TauCeti.multipliable_one_sub_pow_mul hx_norm x
      rw [TauCeti.qPochhammerInf_def]
      refine mul_nonneg (sub_nonneg.mpr hx1.le) (le_of_tendsto_of_tendsto tendsto_const_nhds
        hm.tendsto_prod_tprod_nat (Eventually.of_forall fun N ↦ Finset.prod_nonneg fun k _ ↦
          sub_nonneg.mpr (calc x ^ (k + 1) * x ≤ 1 * x :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hx0.le hx1.le) hx0.le
            _ ≤ 1 := by linarith)))
    exact lt_of_le_of_ne hge hne.symm
  have hpoch_ge : ∀ n : ℕ, TauCeti.qPochhammerInf x x ≤ TauCeti.qPochhammer x x n := fun n ↦ by
    have hsplit := TauCeti.qPochhammerInf_eq_qPochhammer_mul hx_norm x n
    have htail_le : TauCeti.qPochhammerInf (x * x ^ n) x ≤ 1 := by
      have hm := TauCeti.multipliable_one_sub_pow_mul hx_norm (x * x ^ n)
      rw [TauCeti.qPochhammerInf_def]
      have hxx : x * x ^ n ≤ 1 :=
        calc x * x ^ n ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le hx1.le) hx0.le
          _ ≤ 1 := by linarith
      have h01_lo : ∀ k : ℕ, 0 ≤ 1 - x ^ (k + 1) * (x * x ^ n) := fun k ↦ sub_nonneg.mpr
        (calc x ^ (k + 1) * (x * x ^ n) ≤ 1 * (x * x ^ n) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hx0.le hx1.le) (by positivity)
          _ ≤ 1 := by linarith)
      have h01_hi : ∀ k : ℕ, 1 - x ^ (k + 1) * (x * x ^ n) ≤ 1 := fun k ↦
        sub_le_self _ (by positivity)
      have hprod_ge : 0 ≤ ∏' k : ℕ, (1 - x ^ (k + 1) * (x * x ^ n)) :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hm.tendsto_prod_tprod_nat
          (Eventually.of_forall fun N ↦ Finset.prod_nonneg fun k _ ↦ h01_lo k)
      have hprod_le : ∏' k : ℕ, (1 - x ^ (k + 1) * (x * x ^ n)) ≤ 1 := by
        refine le_of_tendsto_of_tendsto hm.tendsto_prod_tprod_nat tendsto_const_nhds
          (Eventually.of_forall fun N ↦ ?_)
        induction N with
        | zero => simp
        | succ N ih =>
          dsimp only at ih ⊢
          rw [Finset.prod_range_succ]
          have hpn : 0 ≤ ∏ k ∈ Finset.range N, (1 - x ^ (k + 1) * (x * x ^ n)) :=
            Finset.prod_nonneg fun k _ ↦ h01_lo k
          calc (∏ k ∈ Finset.range N, (1 - x ^ (k + 1) * (x * x ^ n))) *
                (1 - x ^ (N + 1) * (x * x ^ n))
              ≤ 1 * 1 := mul_le_mul ih (h01_hi N) (h01_lo N) zero_le_one
            _ = 1 := one_mul 1
      calc (1 - x * x ^ n) * ∏' k : ℕ, (1 - x ^ (k + 1) * (x * x ^ n))
          ≤ 1 * ∏' k : ℕ, (1 - x ^ (k + 1) * (x * x ^ n)) :=
            mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hprod_ge
        _ ≤ 1 := by linarith
    rw [hsplit]; exact mul_le_of_le_one_right (hpoch_pos n).le htail_le
  have htri : ∀ k : ℕ, 2 * (k * (k + 1) / 2) = k * (k + 1) := fun k ↦
    Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have hcho_eq : ∀ k : ℕ, k.choose 2 + k = k * (k + 1) / 2 := fun k ↦ by
    rw [Nat.choose_two_right]
    have h2 : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) ?_
    rw [mul_add, h2, htri k]
    cases k <;> simp; ring
  let F : ℕ → ℕ → ℝ := fun n m ↦
    (-1 : ℝ) ^ (n + m) * x ^ (n * (n + 1) / 2) *
      x ^ (m * (m + 1) / 2) * x ^ (n * m) / TauCeti.qPochhammer x x n
  have hF_sum : Summable (Function.uncurry F) := by
    have hg := summable_geometric_of_lt_one (qHat_pos hq0).le (qHat_lt_one hq0 hq1)
    have hmaj : Summable fun nm : ℕ × ℕ ↦
        (TauCeti.qPochhammerInf x x)⁻¹ * (qHat q ^ nm.1 * qHat q ^ nm.2) :=
      (hg.mul_of_nonneg hg (fun _ ↦ pow_nonneg (qHat_pos hq0).le _)
        (fun _ ↦ pow_nonneg (qHat_pos hq0).le _)).mul_left _
    refine hmaj.of_norm_bounded fun ⟨n, m⟩ ↦ ?_
    dsimp [Function.uncurry, F]
    have hpow_eq : x ^ (n * (n + 1) / 2) * x ^ (m * (m + 1) / 2) * x ^ (n * m) =
        qHat q ^ (n * (n + 1) + m * (m + 1) + 2 * (n * m)) := by
      simp only [x, ← pow_mul, ← pow_add, htri n, htri m]
    rw [abs_div, abs_of_pos (hpoch_pos n), mul_assoc ((-1 : ℝ) ^ (n + m)),
      mul_assoc ((-1 : ℝ) ^ (n + m)), hpow_eq,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg (qHat_pos hq0).le _), div_eq_mul_inv, mul_comm]
    refine mul_le_mul (inv_anti₀ hpoch_inf_pos (hpoch_ge n)) ?_
      (pow_nonneg (qHat_pos hq0).le _) (inv_pos.mpr hpoch_inf_pos).le
    rw [← pow_add]
    exact pow_le_pow_of_le_one (qHat_pos hq0).le (qHat_lt_one hq0 hq1).le (by nlinarith)
  have hrow : ∀ n : ℕ,
      (-1 : ℝ) ^ n * qHat q ^ (n * (n + 1)) * aTilde q n /
        TauCeti.qPochhammer (qHat q ^ 2) (qHat q ^ 2) n = ∑' m : ℕ, F n m := fun n ↦ by
    rw [aTilde_def, ← tsum_mul_left, ← tsum_div_const]
    refine tsum_congr fun m ↦ ?_
    dsimp [F, x]
    have hpow1 : (qHat q ^ 2) ^ (n * (n + 1) / 2) = qHat q ^ (n * (n + 1)) := by
      rw [← pow_mul, htri n]
    have hpow2 : (qHat q ^ 2) ^ (m * (m + 1) / 2) * (qHat q ^ 2) ^ (n * m) =
        qHat q ^ (m * (m + 2 * n + 1)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, htri m]; congr 1; ring
    rw [hpow1, ← hpow2, pow_add]; ring
  have hcol : ∀ m : ℕ, (∑' n : ℕ, F n m) =
      TauCeti.qPochhammerInf x x * ((-1 : ℝ) ^ m * x ^ (m * (m + 1) / 2) /
        TauCeti.qPochhammer x x m) := fun m ↦ by
    have heul := QCalculus.tsum_euler_qPochhammerInf hx_norm (x ^ (m + 1))
    have hsplit := TauCeti.qPochhammerInf_eq_qPochhammer_mul hx_norm x m
    have hsplit' : TauCeti.qPochhammerInf (x ^ (m + 1)) x =
        TauCeti.qPochhammerInf x x / TauCeti.qPochhammer x x m := by
      rw [show x ^ (m + 1) = x * x ^ m by rw [pow_succ'],
        eq_div_of_mul_eq (hpoch_pos m).ne' (mul_comm _ _ |>.trans hsplit.symm)]
    rw [hsplit'] at heul
    have hterm : (∑' n : ℕ, F n m) =
        ((-1 : ℝ) ^ m * x ^ (m * (m + 1) / 2)) *
          ∑' n : ℕ, (-1 : ℝ) ^ n * x ^ n.choose 2 * (x ^ (m + 1)) ^ n /
            TauCeti.qPochhammer x x n := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp [F]
      have hcho : n.choose 2 + (m + 1) * n = n * (n + 1) / 2 + n * m := by
        calc n.choose 2 + (m + 1) * n = (n.choose 2 + n) + n * m := by ring
          _ = n * (n + 1) / 2 + n * m := by rw [hcho_eq n]
      have hxn : x ^ n.choose 2 * (x ^ (m + 1)) ^ n = x ^ (n * (n + 1) / 2) * x ^ (n * m) := by
        rw [← pow_mul x (m + 1) n, ← pow_add, hcho, pow_add]
      rw [pow_add, mul_assoc ((-1 : ℝ) ^ n) (x ^ n.choose 2), hxn]
      ring
    rw [hterm, heul]; ring
  calc (∑' n : ℕ, (-1 : ℝ) ^ n * qHat q ^ (n * (n + 1)) * aTilde q n /
          TauCeti.qPochhammer (qHat q ^ 2) (qHat q ^ 2) n)
      = ∑' n : ℕ, ∑' m : ℕ, F n m := tsum_congr hrow
    _ = ∑' m : ℕ, ∑' n : ℕ, F n m :=
        (hF_sum.tsum_comm' (fun n ↦ hF_sum.prod_factor n)
          (fun m ↦ hF_sum.prod_symm.prod_factor m)).symm
    _ = ∑' m : ℕ, TauCeti.qPochhammerInf x x * ((-1 : ℝ) ^ m * x ^ (m * (m + 1) / 2) /
          TauCeti.qPochhammer x x m) := tsum_congr hcol
    _ = TauCeti.qPochhammerInf x x *
          ∑' m : ℕ, (-1 : ℝ) ^ m * x ^ m.choose 2 * x ^ m / TauCeti.qPochhammer x x m := by
          rw [tsum_mul_left]; congr 1; refine tsum_congr fun m ↦ ?_
          rw [mul_assoc ((-1 : ℝ) ^ m), ← pow_add, hcho_eq m]
    _ = TauCeti.qPochhammerInf x x ^ 2 := by
          rw [QCalculus.tsum_euler_qPochhammerInf hx_norm x, sq]

end ATildeProperties

end Papers.arxiv_2611_12688
