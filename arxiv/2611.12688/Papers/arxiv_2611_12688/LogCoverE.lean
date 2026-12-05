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

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2611_12688.Defs
public import Papers.arxiv_2611_12688.StokesConnection

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2611_12688.CoeffBounds
import Papers.arxiv_2611_12688.ExactSolutions
import Papers.arxiv_2611_12688.HyperterminantKernels
import Papers.arxiv_2611_12688.LaplaceTable
import Papers.arxiv_2611_12688.ResummationAndErrorBounds
import Papers.arxiv_2611_12688.StokesMonodromy
import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# Logarithmic-Cover $E$-Resummation `ySolELog`

Defines `ySolELog` (`qLaplaceELog q (qBorelMerom (q : ℂ) a b)`) on all Riemann sheets
$w \in \mathbb{C}$ and proves the kernel norm identity `qExpKernelLog_norm`, principal-sheet
identification `ySolELog_eq_ySolE`, analyticity `analyticOnNhd_ySolELog` on
$\|e^w\| < q / D$, and rotated agreement `ySolELog_eq_ySolRotE`.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Real Topology

section LogCoverE

/-- Logarithmic-cover $E$-resummation $y_{E,\log}(w) = (\mathcal{L}_{q,E,\log} B_q)(w)$,
representing $y_E(e^w)$ on all Riemann sheets ($w \in \mathbb{C}$, arbitrary $\mathrm{Im}(w)$). -/
noncomputable def ySolELog (q : ℝ) (a b : ℕ → ℂ) (w : ℂ) : ℂ :=
  qLaplaceELog q (qBorelMerom (q : ℂ) a b) w

/-- Defining formula for `ySolELog`. -/
theorem ySolELog_def (q : ℝ) (a b : ℕ → ℂ) (w : ℂ) :
    ySolELog q a b w = qLaplaceELog q (qBorelMerom (q : ℂ) a b) w := by
  unfold ySolELog; rfl

/-- Real positive evaluation of `qExpKernel`. -/
lemma qExpKernel_ofReal_pos_eq {q r : ℝ} (hq0 : 0 < q) (hr : 0 < r) :
    qExpKernel q (r : ℂ) =
      ((Real.exp ((Real.log r - Real.log q / 2) ^ 2 / (2 * Real.log q)) : ℝ) : ℂ) := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hlog : Complex.log ((r : ℂ) / (Real.sqrt q : ℂ)) =
      ((Real.log r - Real.log q / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_log (div_pos hr hsq).le,
      Real.log_div hr.ne' hsq.ne', Real.log_sqrt hq0.le]
  rw [qExpKernel_def, hlog,
    show ((Real.log r - Real.log q / 2 : ℝ) : ℂ) ^ 2 / (2 * (Real.log q : ℂ)) =
      (((Real.log r - Real.log q / 2) ^ 2 / (2 * Real.log q) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_exp]

/-- Norm identity for the logarithmic-cover kernel (`main.tex` L98):
for $0 < q < 1$, $t > 0$, and $w \in \mathbb{C}$,
$$\lVert E_{q,\log}(\ln t - w)\rVert =
  e^{(\mathrm{Im}\,w)^2 / (-2 \ln q)} \lVert E_q(t / e^{\mathrm{Re}\,w})\rVert.$$ -/
theorem qExpKernelLog_norm {q t : ℝ} (hq0 : 0 < q) (_hq1 : q < 1) (ht : 0 < t) (w : ℂ) :
    ‖qExpKernelLog q ((Real.log t : ℂ) - w)‖ =
      Real.exp (w.im ^ 2 / (-2 * Real.log q)) *
        ‖qExpKernel q ((t / Real.exp w.re : ℝ) : ℂ)‖ := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hlog_sq : Complex.log (Real.sqrt q : ℂ) = ((Real.log q / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log hsq.le, Real.log_sqrt hq0.le]
  let X : ℝ := Real.log t - w.re - Real.log q / 2
  have hdiff : (Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ) =
      (X : ℂ) + (-w.im : ℂ) * Complex.I := by
    rw [hlog_sq]
    apply Complex.ext
    · simp [X]
    · simp
  have hre : (((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) ^ 2 /
      (2 * (Real.log q : ℂ))).re =
      w.im ^ 2 / (-2 * Real.log q) + X ^ 2 / (2 * Real.log q) := by
    rw [hdiff, show (2 * (Real.log q : ℂ)) = ((2 * Real.log q : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re]
    have hsq_re : ((X : ℂ) + (-w.im : ℂ) * Complex.I) ^ 2 =
        (((X ^ 2 - w.im ^ 2 : ℝ) : ℂ)) + (((-2 * X * w.im : ℝ) : ℂ)) * Complex.I := by
      apply Complex.ext
      · simp [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      · simp [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]; ring
    rw [hsq_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hX : X = Real.log (t / Real.exp w.re) - Real.log q / 2 := by
    dsimp only [X]; rw [Real.log_div ht.ne' (Real.exp_pos w.re).ne', Real.log_exp]
  rw [qExpKernelLog_def, Complex.norm_exp, hre, Real.exp_add,
    qExpKernel_ofReal_pos_eq hq0 (div_pos ht (Real.exp_pos w.re)), Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, hX]

/-- Exact norm identity for `qExpKernelLog`. -/
lemma qExpKernelLog_norm_eq {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t)
    (w : ℂ) :
    ‖qExpKernelLog q ((Real.log t : ℂ) - w)‖ =
      Real.exp (w.im ^ 2 / (-2 * Real.log q)) *
        Real.exp ((Real.log t - w.re - Real.log q / 2) ^ 2 / (2 * Real.log q)) := by
  rw [qExpKernelLog_norm hq0 hq1 ht w, qExpKernel_ofReal_pos_eq hq0 (div_pos ht (Real.exp_pos _)),
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_div ht.ne' (Real.exp_pos _).ne', Real.log_exp]

/-- Continuity of `qExpKernelLog` on `(0, ∞)`. -/
lemma qExpKernelLog_continuousAt (q : ℝ) (w : ℂ) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s : ℝ ↦ qExpKernelLog q ((Real.log s : ℂ) - w)) t := by
  have h1 : ContinuousAt (fun s : ℝ ↦ ((Real.log s : ℂ) - w -
      Complex.log (Real.sqrt q : ℂ)) ^ 2 / (2 * (Real.log q : ℂ))) t :=
    ((((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht.ne')).sub
      continuousAt_const).sub continuousAt_const).pow 2).div_const _
  simpa [qExpKernelLog_def] using h1.cexp

/-- Complex derivative of `qExpKernelLog`. -/
lemma qExpKernelLog_hasDerivAt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (t : ℝ) (w : ℂ) :
    HasDerivAt (fun z : ℂ ↦ qExpKernelLog q ((Real.log t : ℂ) - z))
      ((-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)) *
        qExpKernelLog q ((Real.log t : ℂ) - w)) w := by
  have hlogq : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_neg hq0 hq1).ne
  have h_inner : HasDerivAt (fun z : ℂ ↦ ((Real.log t : ℂ) - z -
      Complex.log (Real.sqrt q : ℂ)) ^ 2 / (2 * (Real.log q : ℂ)))
      (-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)) w := by
    have hlin : HasDerivAt (fun z : ℂ ↦ (Real.log t : ℂ) - z - Complex.log (Real.sqrt q : ℂ))
        (-1) w := by
      simpa using ((hasDerivAt_id w).const_sub (Real.log t : ℂ)).sub_const
        (Complex.log (Real.sqrt q : ℂ))
    refine ((hlin.pow 2).div_const (2 * (Real.log q : ℂ))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hlogq]
  simpa [qExpKernelLog_def, mul_comm] using h_inner.cexp

/-- Principal-sheet kernel identity for $|\mathrm{Im}(w)| < \pi$. -/
lemma qExpKernelLog_eq_qExpKernel_of_im_lt_pi {q t : ℝ} (hq0 : 0 < q) (ht : 0 < t)
    {w : ℂ} (hw : |w.im| < Real.pi) :
    qExpKernelLog q ((Real.log t : ℂ) - w) = qExpKernel q ((t : ℂ) / Complex.exp w) := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hlog_sq : Complex.log (Real.sqrt q : ℂ) = ((Real.log q / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log hsq.le, Real.log_sqrt hq0.le]
  have hexp_eq : Complex.exp ((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) =
      (t : ℂ) / Complex.exp w / (Real.sqrt q : ℂ) := by
    have hlogt : Complex.exp (Real.log t : ℂ) = (t : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log ht]
    rw [Complex.exp_sub, Complex.exp_sub, hlogt,
      Complex.exp_log (Complex.ofReal_ne_zero.mpr hsq.ne')]
  have him : ((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)).im ∈
      Set.Ioc (-Real.pi) Real.pi := by
    rw [hlog_sq]; simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, sub_zero]
    have h := abs_lt.mp hw; exact ⟨by linarith, by linarith⟩
  rw [qExpKernelLog_def, qExpKernel_def, ← hexp_eq, Complex.log_exp him.1 him.2]

/-- Principal-sheet identification: when $|\mathrm{Im}(w)| < \pi$ and $\|e^w\| < q / D$ on the
convergence strip, `ySolELog` agrees with `ySolE q a b (Complex.exp w)`. -/
theorem ySolELog_eq_ySolE {q M D : ℝ} (hq0 : 0 < q) (_hq1 : q < 1) (_hM : 0 ≤ M)
    (_hD : 0 < D) {a b : ℕ → ℂ}
    (_hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {w : ℂ} (hw : |w.im| < Real.pi) (_hw_rad : ‖Complex.exp w‖ < q / D) :
    ySolELog q a b w = ySolE q a b (Complex.exp w) := by
  rw [ySolELog_def, qLaplaceELog_def, ySolE_def, qLaplaceE_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [qExpKernelLog_eq_qExpKernel_of_im_lt_pi hq0 (Set.mem_Ioi.mp ht) hw]

/-- Lower bound on pole distance along `(0, ∞)`. -/
lemma qBorelMerom_Ioi_sep {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {t : ℝ} (ht : 0 < t)
    (m : ℕ) : (1 : ℝ) ≤ ‖(t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ))‖ := by
  have hsum : (t : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)) =
      ((t + q ^ (-(m + 1 : ℤ)) : ℝ) : ℂ) := by push_cast; rfl
  have hq_ge : 1 ≤ q ^ (-(m + 1 : ℤ)) := by
    rw [zpow_neg, show (m + 1 : ℤ) = ((m + 1 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact one_le_inv_iff₀.mpr ⟨pow_pos hq0 _, pow_le_one₀ hq0.le hq1.le⟩
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith

/-- Uniform upper bound on `qPochhammerInf (-r) q` on `[0, 1]`. -/
lemma qPochhammerInf_neg_le_const {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    TauCeti.qPochhammerInf (-r) q ≤ Real.exp (1 / (1 - q)) := by
  have hqnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hmul := TauCeti.multipliable_one_sub_pow_mul hqnorm (-r)
  have hfirst : 1 - (-r) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hgeom : ∀ M : ℕ, ∑ k ∈ Finset.range M, q ^ k ≤ 1 / (1 - q) := fun M ↦ by
    rw [geom_sum_eq hq1.ne]
    calc (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) := by
          field_simp [h1q.ne, (sub_ne_zero.mpr hq1.ne)]; ring
      _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0.le M]) h1q.le
  have hprod_le : ∏' k : ℕ, (1 - q ^ (k + 1) * (-r)) ≤ Real.exp (q / (1 - q)) := by
    refine le_of_tendsto hmul.hasProd.tendsto_prod_nat (Eventually.of_forall fun M ↦ ?_)
    have hfac : ∀ k ∈ Finset.range M, 1 - q ^ (k + 1) * (-r) ≤ Real.exp (q ^ (k + 1)) :=
      fun k _ ↦ by
        have hle : q ^ (k + 1) * r ≤ q ^ (k + 1) :=
          mul_le_of_le_one_right (pow_nonneg hq0.le _) hr1
        linarith [Real.add_one_le_exp (q ^ (k + 1))]
    have hsum_q : ∑ k ∈ Finset.range M, q ^ (k + 1) ≤ q / (1 - q) := by
      have h1 : ∑ k ∈ Finset.range M, q ^ (k + 1) = q * ∑ k ∈ Finset.range M, q ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
      rw [h1]; exact (mul_le_mul_of_nonneg_left (hgeom M) hq0.le).trans_eq (by ring)
    calc ∏ k ∈ Finset.range M, (1 - q ^ (k + 1) * (-r))
        ≤ ∏ k ∈ Finset.range M, Real.exp (q ^ (k + 1)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by ring_nf; positivity) hfac
      _ = Real.exp (∑ k ∈ Finset.range M, q ^ (k + 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (q / (1 - q)) := Real.exp_le_exp.mpr hsum_q
  have h2nn : 0 ≤ ∏' k : ℕ, (1 - q ^ (k + 1) * (-r)) :=
    ge_of_tendsto hmul.hasProd.tendsto_prod_nat (Eventually.of_forall fun M ↦
      Finset.prod_nonneg fun k _ ↦ by ring_nf; positivity)
  rw [TauCeti.qPochhammerInf_def]
  calc (1 - -r) * ∏' k : ℕ, (1 - q ^ (k + 1) * (-r))
      ≤ Real.exp 1 * Real.exp (q / (1 - q)) := mul_le_mul hfirst hprod_le h2nn (Real.exp_pos _).le
    _ = Real.exp (1 + q / (1 - q)) := (Real.exp_add _ _).symm
    _ = Real.exp (1 / (1 - q)) := by congr 1; field_simp [h1q.ne']; ring

/-- Completing-the-square upper bound for `k * r₀ - c * (u - r₀)^2`. -/
lemma linear_sub_quad_le {k c r_lo r_hi r₀ : ℝ} (hc : 0 < c)
    (hlo : r_lo ≤ r₀) (hhi : r₀ ≤ r_hi) (u : ℝ) :
    k * u - c * (u - r₀) ^ 2 ≤ |k| * max |r_lo| |r_hi| + k ^ 2 / (4 * c) := by
  have hsq : 0 ≤ c * (u - r₀ - k / (2 * c)) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  have hid : k * (u - r₀) - c * (u - r₀) ^ 2 =
      k ^ 2 / (4 * c) - c * (u - r₀ - k / (2 * c)) ^ 2 := by field_simp [hc.ne']; ring
  have hr₀ : |r₀| ≤ max |r_lo| |r_hi| :=
    abs_le.mpr ⟨by linarith [neg_le_abs r_lo, le_max_left |r_lo| |r_hi|],
      by linarith [le_abs_self r_hi, le_max_right |r_lo| |r_hi|]⟩
  have hkr : k * r₀ ≤ |k| * max |r_lo| |r_hi| :=
    (le_abs_self _).trans ((abs_mul k r₀).le.trans (mul_le_mul_of_nonneg_left hr₀ (abs_nonneg _)))
  linarith

/-- Gaussian absorption bound for `|x| + B`. -/
lemma abs_add_le_exp_quad {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (x : ℝ) :
    |x| + B ≤ (B + 1 / (2 * c) + 1) * Real.exp (c * x ^ 2) := by
  have h1 : |x| ≤ (c / 2) * x ^ 2 + 1 / (2 * c) := by
    have hsq : 0 ≤ (c / 2) * (|x| - 1 / c) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    have hsq2 : (c / 2) * (|x| - 1 / c) ^ 2 = (c / 2) * |x| ^ 2 + 1 / (2 * c) - |x| := by
      field_simp [hc.ne']; ring
    rw [sq_abs] at hsq2; linarith
  have h2 : (c / 2) * x ^ 2 + 1 ≤ Real.exp (c * x ^ 2) := by
    have h_lin : c * x ^ 2 + 1 ≤ Real.exp (c * x ^ 2) := by
      linarith [Real.add_one_le_exp (c * x ^ 2)]
    linarith [mul_nonneg (by positivity : 0 ≤ c / 2) (sq_nonneg x)]
  have h_exp : 1 ≤ Real.exp (c * x ^ 2) := Real.one_le_exp (by positivity)
  calc |x| + B ≤ (c / 2) * x ^ 2 + 1 + (1 / (2 * c) + B) := by linarith
    _ ≤ Real.exp (c * x ^ 2) + (1 / (2 * c) + B) * Real.exp (c * x ^ 2) := by
        have hB_le : 1 / (2 * c) + B ≤ (1 / (2 * c) + B) * Real.exp (c * x ^ 2) :=
          le_mul_of_one_le_right (by positivity) h_exp
        linarith
    _ = (B + 1 / (2 * c) + 1) * Real.exp (c * x ^ 2) := by ring

/-- Asymptotic bound for `qBorelMerom` along `[t₀, ∞)`. -/
lemma qBorelMerom_Ioi_asymptotic_all {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {t : ℝ}, t₀ ≤ t →
      ‖qBorelMerom (q : ℂ) a b (t : ℂ)‖ ≤
        K * t ^ (3 / 2 : ℝ) * Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) := by
  obtain ⟨C_est, hC_pos, hC⟩ := norm_qBorelMerom_asymptotic hq0 hq1 hM hD one_pos hsum
  let C₀ : ℝ := (M / q) * Real.exp (1 / (1 - q))
  let K : ℝ := max C_est (C₀ * t₀ ^ (-(3 / 2 : ℝ)))
  refine ⟨K, lt_of_lt_of_le hC_pos (le_max_left _ _), fun {t} ht ↦ ?_⟩
  have ht_pos : 0 < t := ht₀.trans_le ht
  by_cases hDt : 1 ≤ D * t / q
  · have h1 := hC (t : ℂ) (by simpa [Real.norm_of_nonneg ht_pos.le] using hDt)
      (fun m ↦ qBorelMerom_Ioi_sep hq0 hq1 ht_pos m)
    rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le] at h1
    exact h1.trans (by gcongr; exact le_max_left _ _)
  · push Not at hDt
    have hDt_le : D * ‖(t : ℂ)‖ / q ≤ 1 := by
      simpa [Real.norm_of_nonneg ht_pos.le] using hDt.le
    have h1 := norm_qBorelMerom_le hq0 hq1 hM hD.le one_pos hsum (t := (t : ℂ))
      (fun m ↦ qBorelMerom_Ioi_sep hq0 hq1 ht_pos m)
    have h2 := qPochhammerInf_neg_le_const hq0 hq1 (by positivity) hDt_le
    have h3 : ‖qBorelMerom (q : ℂ) a b (t : ℂ)‖ ≤ C₀ :=
      h1.trans (by rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 (by positivity))
    have ht0_mul : 1 ≤ t₀ ^ (-(3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ) := by
      calc (1 : ℝ) = t₀ ^ (-(3 / 2 : ℝ)) * t₀ ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_add ht₀, neg_add_cancel, Real.rpow_zero]
        _ ≤ t₀ ^ (-(3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ) := by gcongr
    have hexp_ge : 1 ≤ Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) :=
      Real.one_le_exp (div_nonneg (sq_nonneg _) (by linarith [Real.log_neg hq0 hq1]))
    calc ‖qBorelMerom (q : ℂ) a b (t : ℂ)‖ ≤ C₀ := h3
      _ ≤ C₀ * (t₀ ^ (-(3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ)) :=
          le_mul_of_one_le_right (by positivity) ht0_mul
      _ ≤ (C₀ * t₀ ^ (-(3 / 2 : ℝ))) * t ^ (3 / 2 : ℝ) *
            Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) := by
          rw [mul_assoc C₀]; exact le_mul_of_one_le_right (by positivity) hexp_ge
      _ ≤ K * t ^ (3 / 2 : ℝ) * Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) := by
          gcongr; exact le_max_right _ _

/-- Exponent algebra for `qBorelMerom * qExpKernelLog`. -/
lemma borel_kernel_exponent_eq {q D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hD : 0 < D)
    (ρ t : ℝ) (ht : 0 < t) :
    (Real.log (D * t)) ^ 2 / (-2 * Real.log q) +
        (Real.log t - ρ - Real.log q / 2) ^ 2 / (2 * Real.log q) +
        (1 / 2 : ℝ) * Real.log t =
      ((Real.log D + ρ) / (-Real.log q)) * Real.log t +
        (Real.log D) ^ 2 / (-2 * Real.log q) -
        (ρ + Real.log q / 2) ^ 2 / (-2 * Real.log q) := by
  have hL : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
  rw [Real.log_mul hD.ne' ht.ne']; field_simp [hL]; ring

/-- Local dominated-convergence bound for `ySolELog`. -/
lemma qExpKernelLog_integrand_bound_local {q M D A_re B_re B_im : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M) (hD : 0 < D) (_hAB : A_re ≤ B_re)
    (hB : B_re < Real.log (q / D)) (hBim : 0 ≤ B_im) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Set.Ioi (0 : ℝ)) ∧
      ∀ {w : ℂ}, A_re ≤ w.re → w.re ≤ B_re → |w.im| ≤ B_im →
        ∀ {t : ℝ}, 0 < t →
          (1 + ‖-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) /
              (Real.log q : ℂ)‖) *
            ‖qBorelMerom (q : ℂ) a b (t : ℂ) *
              qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ)‖ ≤ g t := by
  have hL_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hL_ne : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
  have hlog_sq : Complex.log (Real.sqrt q : ℂ) = ((Real.log q / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log (Real.sqrt_pos.mpr hq0).le, Real.log_sqrt hq0.le]
  let a_pos : ℝ := -1 / (2 * Real.log q)
  have ha_pos : 0 < a_pos := by
    dsimp [a_pos]
    exact div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg two_pos (Real.log_neg hq0 hq1))
  let t₀ : ℝ := q / D
  have ht₀ : 0 < t₀ := div_pos hq0 hD
  obtain ⟨K_tail, _, hK_tail⟩ := qBorelMerom_Ioi_asymptotic_all hq0 hq1 hM hD hsum ht₀
  let C₀ : ℝ := (M / q) * Real.exp (1 / (1 - q))
  let C_im : ℝ := Real.exp (B_im ^ 2 / (-2 * Real.log q))
  have hder_bound : ∀ {w : ℂ}, |w.im| ≤ B_im → ∀ {t : ℝ},
      1 + ‖-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)‖ ≤
        1 + (|Real.log t - w.re - Real.log q / 2| + B_im) / (-Real.log q) := by
    intro w hw_im t
    rw [hlog_sq, norm_div, norm_neg, Complex.norm_real,
      Real.norm_of_nonpos (Real.log_neg hq0 hq1).le]
    have hsub : (Real.log t : ℂ) - w - ((Real.log q / 2 : ℝ) : ℂ) =
        ((Real.log t - w.re - Real.log q / 2 : ℝ) : ℂ) - (w.im : ℂ) * Complex.I := by
      apply Complex.ext
      · simp
      · simp
    have htri : ‖(Real.log t : ℂ) - w - ((Real.log q / 2 : ℝ) : ℂ)‖ ≤
        |Real.log t - w.re - Real.log q / 2| + B_im := by
      rw [hsub]
      calc ‖((Real.log t - w.re - Real.log q / 2 : ℝ) : ℂ) - (w.im : ℂ) * Complex.I‖
          ≤ ‖((Real.log t - w.re - Real.log q / 2 : ℝ) : ℂ)‖ + ‖(w.im : ℂ) * Complex.I‖ :=
            norm_sub_le _ _
        _ = |Real.log t - w.re - Real.log q / 2| + |w.im| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_I, mul_one]
        _ ≤ |Real.log t - w.re - Real.log q / 2| + B_im := by gcongr
    gcongr
  let c₁ : ℝ := a_pos / 2
  have hc₁ : 0 < c₁ := by positivity
  let C_der1 : ℝ := (1 + (B_im + 1 / (2 * c₁) + 1) / (-Real.log q)) + 1 / (-Real.log q)
  let r_lo : ℝ := A_re + Real.log q / 2
  let K_head : ℝ := C₀ * C_im * C_der1 * Real.exp (-2 * r_lo + 1 / c₁) * t₀
  have hhead_le : ∀ {w : ℂ}, A_re ≤ w.re → w.re ≤ B_re → |w.im| ≤ B_im →
      ∀ {t : ℝ}, 0 < t → t ≤ t₀ →
        (1 + ‖-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)‖) *
          ‖qBorelMerom (q : ℂ) a b (t : ℂ) *
            qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ)‖ ≤ K_head := by
    intro w hwA _ hw_im t ht ht_t₀
    have hDt_le : D * ‖(t : ℂ)‖ / q ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
      calc D * t / q ≤ D * t₀ / q := by gcongr
        _ = 1 := by dsimp [t₀]; field_simp [hq0.ne', hD.ne']
    have hB_le : ‖qBorelMerom (q : ℂ) a b (t : ℂ)‖ ≤ C₀ :=
      (norm_qBorelMerom_le hq0 hq1 hM hD.le one_pos hsum
        (fun m ↦ qBorelMerom_Ioi_sep hq0 hq1 ht m)).trans (by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (qPochhammerInf_neg_le_const hq0 hq1 (by positivity) hDt_le)
          (by positivity))
    have hker_eq : ‖qExpKernelLog q ((Real.log t : ℂ) - w)‖ =
        Real.exp (w.im ^ 2 / (-2 * Real.log q)) *
          Real.exp (-a_pos * (Real.log t - w.re - Real.log q / 2) ^ 2) := by
      rw [qExpKernelLog_norm_eq hq0 hq1 ht w]; congr 2; dsimp [a_pos]; ring
    have hker_im : Real.exp (w.im ^ 2 / (-2 * Real.log q)) ≤ C_im :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (sq_le_sq' (by linarith [abs_le.mp hw_im]) (abs_le.mp hw_im).2)
        (by linarith : (0 : ℝ) ≤ -2 * Real.log q))
    have hder_1 : 1 + (|Real.log t - w.re - Real.log q / 2| + B_im) / (-Real.log q) ≤
        C_der1 * Real.exp (c₁ * (Real.log t - w.re - Real.log q / 2) ^ 2) := by
      have habs := abs_add_le_exp_quad hc₁ hBim (Real.log t - w.re - Real.log q / 2)
      have hexp1 : 1 ≤ Real.exp (c₁ * (Real.log t - w.re - Real.log q / 2) ^ 2) :=
        Real.one_le_exp (by positivity)
      calc 1 + (|Real.log t - w.re - Real.log q / 2| + B_im) / (-Real.log q)
          ≤ 1 * Real.exp (c₁ * (Real.log t - w.re - Real.log q / 2) ^ 2) +
              ((B_im + 1 / (2 * c₁) + 1) *
                Real.exp (c₁ * (Real.log t - w.re - Real.log q / 2) ^ 2)) / (-Real.log q) := by
            gcongr; linarith
        _ = (1 + (B_im + 1 / (2 * c₁) + 1) / (-Real.log q)) *
              Real.exp (c₁ * (Real.log t - w.re - Real.log q / 2) ^ 2) := by ring
        _ ≤ C_der1 * Real.exp (c₁ * (Real.log t - w.re - Real.log q / 2) ^ 2) := by
            gcongr; dsimp [C_der1]; linarith [div_pos one_pos hL_pos]
    have hquad_exp :
        Real.exp (-c₁ * (Real.log t - w.re - Real.log q / 2) ^ 2) / t ≤
          Real.exp (-2 * r_lo + 1 / c₁) * t := by
      have hsq_le : 0 ≤ c₁ * (Real.log t - (w.re + Real.log q / 2) + 1 / c₁) ^ 2 :=
        mul_nonneg hc₁.le (sq_nonneg _)
      have hid : 2 * Real.log t + (-2 * (w.re + Real.log q / 2) + 1 / c₁) -
          c₁ * (Real.log t - (w.re + Real.log q / 2) + 1 / c₁) ^ 2 =
          -c₁ * (Real.log t - (w.re + Real.log q / 2)) ^ 2 := by
        field_simp [hc₁.ne']; ring
      have hq : -c₁ * (Real.log t - w.re - Real.log q / 2) ^ 2 ≤
          2 * Real.log t + (-2 * r_lo + 1 / c₁) := by
        rw [show Real.log t - w.re - Real.log q / 2 = Real.log t - (w.re + Real.log q / 2) by ring]
        dsimp [r_lo]; linarith
      calc Real.exp (-c₁ * (Real.log t - w.re - Real.log q / 2) ^ 2) / t
          ≤ Real.exp (2 * Real.log t + (-2 * r_lo + 1 / c₁)) / t := by gcongr
        _ = Real.exp (-2 * r_lo + 1 / c₁) * (Real.exp (2 * Real.log t) / t) := by
            rw [Real.exp_add]; ring
        _ = Real.exp (-2 * r_lo + 1 / c₁) * t := by
            rw [show (2 : ℝ) * Real.log t = Real.log (t ^ 2) by rw [Real.log_pow]; ring,
              Real.exp_log (sq_pos_of_pos ht)]
            field_simp [ht.ne']
    have hcomb :
        Real.exp (c₁ * (Real.log t - w.re - Real.log q / 2) ^ 2) *
          Real.exp (-a_pos * (Real.log t - w.re - Real.log q / 2) ^ 2) =
        Real.exp (-c₁ * (Real.log t - w.re - Real.log q / 2) ^ 2) := by
      rw [← Real.exp_add]; congr 1; dsimp [c₁]; ring
    rw [norm_div _ (t : ℂ), norm_mul _ (qExpKernelLog _ _), Complex.norm_real,
      Real.norm_of_nonneg ht.le, hker_eq]
    calc _ ≤ (C_der1 * Real.exp (c₁ * (Real.log t - w.re - Real.log q / 2) ^ 2)) *
            (C₀ * (C_im * Real.exp (-a_pos * (Real.log t - w.re - Real.log q / 2) ^ 2)) / t) := by
          gcongr; exact (hder_bound hw_im).trans hder_1
      _ = C₀ * C_im * C_der1 *
            ((Real.exp (c₁ * (Real.log t - w.re - Real.log q / 2) ^ 2) *
              Real.exp (-a_pos * (Real.log t - w.re - Real.log q / 2) ^ 2)) / t) := by ring
      _ = C₀ * C_im * C_der1 *
            (Real.exp (-c₁ * (Real.log t - w.re - Real.log q / 2) ^ 2) / t) := by rw [hcomb]
      _ ≤ C₀ * C_im * C_der1 * (Real.exp (-2 * r_lo + 1 / c₁) * t) := by gcongr
      _ ≤ C₀ * C_im * C_der1 * (Real.exp (-2 * r_lo + 1 / c₁) * t₀) := by gcongr
      _ = K_head := by dsimp [K_head]; ring
  let δ : ℝ := (Real.log (q / D) - B_re) / (-Real.log q)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hB) hL_pos
  let u₀ : ℝ := Real.log t₀
  let C_u : ℝ := |u₀| + max |A_re| |B_re| + |Real.log q| / 2 + B_im
  let C_der2 : ℝ := 1 + C_u / (-Real.log q) + (2 / δ) / (-Real.log q)
  let M_ρ : ℝ := ((|Real.log D| + max |A_re| |B_re|) / (-Real.log q)) * |u₀| +
    (Real.log D) ^ 2 / (-2 * Real.log q)
  let K_tail_tot : ℝ := K_tail * C_im * C_der2 * Real.exp ((1 + δ) * u₀ - (δ / 2) * u₀ + M_ρ)
  have htail_le : ∀ {w : ℂ}, A_re ≤ w.re → w.re ≤ B_re → |w.im| ≤ B_im →
      ∀ {t : ℝ}, t₀ < t →
        (1 + ‖-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)‖) *
          ‖qBorelMerom (q : ℂ) a b (t : ℂ) *
            qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ)‖ ≤
          K_tail_tot * t ^ (-1 - δ / 2) := by
    intro w hwA hwB hw_im t ht
    have ht_pos : 0 < t := ht₀.trans ht
    have hker_im : Real.exp (w.im ^ 2 / (-2 * Real.log q)) ≤ C_im :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (sq_le_sq' (by linarith [abs_le.mp hw_im]) (abs_le.mp hw_im).2)
        (by linarith : (0 : ℝ) ≤ -2 * Real.log q))
    have hu_nn : 0 ≤ Real.log t - u₀ := sub_nonneg.mpr (Real.log_le_log ht₀ ht.le)
    have hw_abs : |w.re| ≤ max |A_re| |B_re| :=
      abs_le.mpr ⟨by linarith [neg_le_abs A_re, le_max_left |A_re| |B_re|],
        by linarith [le_abs_self B_re, le_max_right |A_re| |B_re|]⟩
    have hder_2 : 1 + (|Real.log t - w.re - Real.log q / 2| + B_im) / (-Real.log q) ≤
        C_der2 * Real.exp ((δ / 2) * (Real.log t - u₀)) := by
      have habs_x : |Real.log t - w.re - Real.log q / 2| + B_im ≤ (Real.log t - u₀) + C_u := by
        have h1 : Real.log t - w.re - Real.log q / 2 =
            (Real.log t - u₀) + u₀ + (-w.re) + (-(Real.log q / 2)) := by ring
        have htri : |Real.log t - w.re - Real.log q / 2| ≤
            |Real.log t - u₀| + |u₀| + |w.re| + |Real.log q| / 2 := by
          rw [h1]
          calc |((Real.log t - u₀) + u₀ + (-w.re) + (-(Real.log q / 2)))|
              ≤ |(Real.log t - u₀) + u₀ + (-w.re)| + |-(Real.log q / 2)| := abs_add_le _ _
            _ ≤ |Real.log t - u₀| + |u₀| + |-w.re| + |-(Real.log q / 2)| := by
                gcongr; exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
            _ = |Real.log t - u₀| + |u₀| + |w.re| + |Real.log q| / 2 := by
                rw [abs_neg, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [abs_of_nonneg hu_nn] at htri; dsimp [C_u]; linarith
      have hx_exp : Real.log t - u₀ ≤ (2 / δ) * Real.exp ((δ / 2) * (Real.log t - u₀)) := by
        have h1 : (δ / 2) * (Real.log t - u₀) ≤ Real.exp ((δ / 2) * (Real.log t - u₀)) := by
          linarith [Real.add_one_le_exp ((δ / 2) * (Real.log t - u₀))]
        calc Real.log t - u₀ = (2 / δ) * ((δ / 2) * (Real.log t - u₀)) := by field_simp [hδ.ne']
          _ ≤ (2 / δ) * Real.exp ((δ / 2) * (Real.log t - u₀)) := by gcongr
      have hexp1 : 1 ≤ Real.exp ((δ / 2) * (Real.log t - u₀)) :=
        Real.one_le_exp (mul_nonneg (by positivity) hu_nn)
      calc 1 + (|Real.log t - w.re - Real.log q / 2| + B_im) / (-Real.log q)
          ≤ 1 + ((Real.log t - u₀) + C_u) / (-Real.log q) := by gcongr
        _ = 1 + C_u / (-Real.log q) + (Real.log t - u₀) / (-Real.log q) := by ring
        _ ≤ (1 + C_u / (-Real.log q)) * Real.exp ((δ / 2) * (Real.log t - u₀)) +
              ((2 / δ) * Real.exp ((δ / 2) * (Real.log t - u₀))) / (-Real.log q) := by
            gcongr
            · exact le_mul_of_one_le_right (by dsimp [C_u]; positivity) hexp1
        _ = C_der2 * Real.exp ((δ / 2) * (Real.log t - u₀)) := by dsimp [C_der2]; ring
    have hexp_main :
        Real.exp ((δ / 2) * (Real.log t - u₀)) *
          (t ^ (3 / 2 : ℝ) * Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) *
            Real.exp ((Real.log t - w.re - Real.log q / 2) ^ 2 / (2 * Real.log q)) / t) ≤
          Real.exp ((1 + δ) * u₀ - (δ / 2) * u₀ + M_ρ) * t ^ (-1 - δ / 2) := by
      have ht_pow : t ^ (3 / 2 : ℝ) / t = Real.exp ((1 / 2 : ℝ) * Real.log t) := by
        rw [← Real.rpow_sub_one ht_pos.ne', Real.rpow_def_of_pos ht_pos, mul_comm]; congr 2; ring
      have hcomb_e :
          t ^ (3 / 2 : ℝ) * Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) *
            Real.exp ((Real.log t - w.re - Real.log q / 2) ^ 2 / (2 * Real.log q)) / t =
          Real.exp (((Real.log D + w.re) / (-Real.log q)) * Real.log t +
            (Real.log D) ^ 2 / (-2 * Real.log q) -
            (w.re + Real.log q / 2) ^ 2 / (-2 * Real.log q)) := by
        rw [show t ^ (3 / 2 : ℝ) * Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) *
              Real.exp ((Real.log t - w.re - Real.log q / 2) ^ 2 / (2 * Real.log q)) / t =
            Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) *
              Real.exp ((Real.log t - w.re - Real.log q / 2) ^ 2 / (2 * Real.log q)) *
              (t ^ (3 / 2 : ℝ) / t) by ring,
          ht_pow, ← Real.exp_add, ← Real.exp_add, borel_kernel_exponent_eq hq0 hq1 hD w.re t ht_pos]
      have hslope : (Real.log D + w.re) / (-Real.log q) ≤ -(1 + δ) := by
        have h1 : Real.log D + B_re = Real.log q - δ * (-Real.log q) := by
          dsimp [δ]; rw [Real.log_div hq0.ne' hD.ne']; field_simp [hL_ne]; ring
        calc (Real.log D + w.re) / (-Real.log q)
            ≤ (Real.log q - δ * (-Real.log q)) / (-Real.log q) :=
              div_le_div_of_nonneg_right (by linarith) hL_pos.le
          _ = -(1 + δ) := by field_simp [hL_ne]; ring
      have hmul_u : (Real.log D + w.re) / (-Real.log q) * (Real.log t - u₀) ≤
          -(1 + δ) * (Real.log t - u₀) := mul_le_mul_of_nonneg_right hslope hu_nn
      have hneg_sq : 0 ≤ (w.re + Real.log q / 2) ^ 2 / (-2 * Real.log q) :=
        div_nonneg (sq_nonneg _) (by linarith)
      have hu0_term : (Real.log D + w.re) / (-Real.log q) * u₀ ≤
          ((|Real.log D| + max |A_re| |B_re|) / (-Real.log q)) * |u₀| := by
        calc (Real.log D + w.re) / (-Real.log q) * u₀
            ≤ |(Real.log D + w.re) / (-Real.log q) * u₀| := le_abs_self _
          _ = (|Real.log D + w.re| / (-Real.log q)) * |u₀| := by
              rw [abs_mul, abs_div, abs_of_pos hL_pos]
          _ ≤ ((|Real.log D| + max |A_re| |B_re|) / (-Real.log q)) * |u₀| := by
              gcongr; exact (abs_add_le _ _).trans (by gcongr)
      have hsplit : (Real.log D + w.re) / (-Real.log q) * Real.log t =
          (Real.log D + w.re) / (-Real.log q) * (Real.log t - u₀) +
          (Real.log D + w.re) / (-Real.log q) * u₀ := by ring
      rw [hcomb_e, ← Real.exp_add, Real.rpow_def_of_pos ht_pos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by rw [hsplit]; dsimp [M_ρ]; linarith)
    rw [norm_div _ (t : ℂ), norm_mul _ (qExpKernelLog _ _), Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le, qExpKernelLog_norm_eq hq0 hq1 ht_pos w]
    calc _ ≤ (C_der2 * Real.exp ((δ / 2) * (Real.log t - u₀))) *
            (K_tail * t ^ (3 / 2 : ℝ) * Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) *
              (C_im * Real.exp ((Real.log t - w.re - Real.log q / 2) ^ 2 / (2 * Real.log q))) /
                t) := by
          have := hK_tail ht.le; gcongr; exact (hder_bound hw_im).trans hder_2
      _ = K_tail * C_im * C_der2 *
            (Real.exp ((δ / 2) * (Real.log t - u₀)) *
              (t ^ (3 / 2 : ℝ) * Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) *
                Real.exp ((Real.log t - w.re - Real.log q / 2) ^ 2 / (2 * Real.log q)) / t)) :=
          by ring
      _ ≤ K_tail * C_im * C_der2 *
            (Real.exp ((1 + δ) * u₀ - (δ / 2) * u₀ + M_ρ) * t ^ (-1 - δ / 2)) := by gcongr
      _ = K_tail_tot * t ^ (-1 - δ / 2) := by dsimp [K_tail_tot]; ring
  refine ⟨fun t ↦ if t ≤ t₀ then K_head else K_tail_tot * t ^ (-1 - δ / 2), ?_, ?_⟩
  · rw [← Set.Ioc_union_Ioi_eq_Ioi ht₀.le]
    refine IntegrableOn.union
      ((integrableOn_const (C := K_head) (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun t ht ↦ by simp [ht.2]) measurableSet_Ioc)
      (IntegrableOn.congr_fun
        ((integrableOn_Ioi_rpow_of_lt (by linarith : (-1 - δ / 2 : ℝ) < -1) ht₀).const_mul
          K_tail_tot)
        (fun t ht ↦ by simp [not_le.mpr (Set.mem_Ioi.mp ht)]) measurableSet_Ioi)
  · intro w hwA hwB hw_im t ht; dsimp only
    by_cases hle : t ≤ t₀
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]; exact hhead_le hwA hwB hw_im ht hle
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
      exact htail_le hwA hwB hw_im (lt_of_not_ge hle)

/-- Continuity of `qBorelMerom` along `(0, ∞)`. -/
lemma analyticAt_qBorelMerom_Ioi {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s : ℝ ↦ qBorelMerom (q : ℂ) a b (s : ℂ)) t := by
  have hqnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  let term : ℕ → ℂ → ℂ := fun l z ↦
    z ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
      ∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) / (z + (q : ℂ) ^ (-(m + 1 : ℤ)))
  have hsep : ∀ z ∈ Metric.ball (t : ℂ) (1 / 2), ∀ m : ℕ,
      (1 / 2 : ℝ) ≤ ‖z + (q : ℂ) ^ (-(m + 1 : ℤ))‖ := fun z hz m ↦ by
    have hdist : |z.re - t| ≤ ‖z - (t : ℂ)‖ := by simpa using Complex.abs_re_le_norm (z - (t : ℂ))
    have hlt : ‖z - (t : ℂ)‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hz_re : -(1 / 2 : ℝ) < z.re := by linarith [(abs_le.mp (hdist.trans hlt.le)).1]
    have hq_ge : 1 ≤ q ^ (-(m + 1 : ℤ)) := by
      rw [zpow_neg, show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      exact one_le_inv_iff₀.mpr ⟨pow_pos hq0 _, pow_le_one₀ hq0.le hq1.le⟩
    have hre_ge : 1 / 2 ≤ (z + (q : ℂ) ^ (-(m + 1 : ℤ))).re := by
      rw [Complex.add_re, ← Complex.ofReal_zpow, Complex.ofReal_re]; linarith
    exact hre_ge.trans (Complex.re_le_norm _)
  have hterm_cont : ∀ l : ℕ, ContinuousOn (term l) (Metric.ball (t : ℂ) (1 / 2)) := fun l ↦ by
    refine ((continuousOn_id.pow l).mul continuousOn_const).mul ?_
    refine continuousOn_finsetSum _ fun m _ ↦ ContinuousOn.div continuousOn_const
      (continuousOn_id.add continuousOn_const) fun z hz h0 ↦ ?_
    have := hsep z hz m; rw [h0, norm_zero] at this; linarith
  let T : ℝ := t + 1 / 2
  let u : ℕ → ℝ := fun l ↦
    (M / (q * (1 / 2))) * (q ^ (l.choose 2) * (D * T / q) ^ l / TauCeti.qPochhammer q q l)
  have hqp_pos : ∀ l : ℕ, 0 < TauCeti.qPochhammer q q l := fun l ↦ by
    rw [TauCeti.qPochhammer_def]
    exact Finset.prod_pos fun k _ ↦ by
      have : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le; nlinarith
  have hqp_le : ∀ l : ℕ, TauCeti.qPochhammer q q l ≤ 1 := fun l ↦ by
    induction l with
    | zero => simp
    | succ k ihk =>
      rw [TauCeti.qPochhammer_succ]
      have h1 : 1 - q * q ^ k ≤ 1 := sub_le_self 1 (by positivity)
      exact (mul_le_of_le_one_right (hqp_pos k).le h1).trans ihk
  have hu_sum : Summable u := by
    refine (QCalculus.summable_norm_euler_qPochhammerInf (q := q) hqnorm
      (-(D * T / q))).mul_left (M / (q * (1 / 2))) |>.congr fun l ↦ ?_
    have hnn : 0 ≤ q ^ (l.choose 2) * (D * T / q) ^ l / TauCeti.qPochhammer q q l := by
      have := hqp_pos l; dsimp [T]; positivity
    rw [show (-1 : ℝ) ^ l * q ^ (l.choose 2) * (-(D * T / q)) ^ l =
        q ^ (l.choose 2) * (D * T / q) ^ l by
      rw [← mul_rotate, ← mul_pow]; ring_nf, Real.norm_of_nonneg hnn]
  have hbound : ∀ l : ℕ, ∀ z ∈ Metric.ball (t : ℂ) (1 / 2), ‖term l z‖ ≤ u l := fun l z hz ↦ by
    have hz_bd : ‖z‖ ≤ T := by
      have hdist : ‖z - (t : ℂ)‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have htri := norm_sub_le (z - (t : ℂ)) (-(t : ℂ))
      rw [show (z - (t : ℂ)) - -(t : ℂ) = z by ring, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg ht.le] at htri
      dsimp [T]; linarith
    have hinner : ‖∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m) / (z + (q : ℂ) ^ (-(m + 1 : ℤ)))‖ ≤
        (M * D ^ l) / (1 / 2) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ ↦ by
        rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (hsep z hz m)).trans
        ((Finset.sum_div _ _ _).symm.trans_le
          (div_le_div_of_nonneg_right (hsum l) (by positivity))))
    have hchoose_fn : ((l.choose 2 : ℕ) : ℤ) = (l : ℤ) * ((l : ℤ) - 1) / 2 := by
      rw [Nat.choose_two_right, Int.natCast_ediv]; cases l <;> simp
    have hqexp : (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1 : ℤ) =
        ((l.choose 2 : ℕ) : ℤ) - ((l : ℤ) + 1) := by
      rw [hchoose_fn]; obtain ⟨k, hk⟩ := Int.even_mul_pred_self (l : ℤ)
      have h1 : (l : ℤ) * ((l : ℤ) - 1) / 2 = k := by omega
      have h2 : (l : ℤ) * ((l : ℤ) - 3) = 2 * (k - l) := by linarith
      omega
    have hqnorm_pow :
        ‖(q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1)‖ = q ^ (l.choose 2) / (q ^ l * q) := by
      rw [hqexp, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
        zpow_sub₀ hq0.ne', zpow_natCast, zpow_add₀ hq0.ne', zpow_natCast, zpow_one]
    dsimp only [term, u]
    rw [norm_mul, norm_mul, norm_pow, hqnorm_pow]
    calc ‖z‖ ^ l * (q ^ (l.choose 2) / (q ^ l * q)) * ‖∑ m ∈ Finset.range (l + 1), _‖
        ≤ T ^ l * (q ^ (l.choose 2) / (q ^ l * q)) * ((M * D ^ l) / (1 / 2)) := by
          have : 0 ≤ T := by dsimp [T]; positivity
          gcongr
      _ = (M / (q * (1 / 2))) * (q ^ (l.choose 2) * (D * T / q) ^ l) := by
          rw [div_pow, mul_pow]; field_simp [hq0.ne']
      _ ≤ (M / (q * (1 / 2))) *
            (q ^ (l.choose 2) * (D * T / q) ^ l / TauCeti.qPochhammer q q l) := by
          have : 0 ≤ T := by dsimp [T]; positivity
          gcongr; exact le_div_self (by positivity) (hqp_pos l) (hqp_le l)
  have hcont_ball := continuousOn_tsum hterm_cont hu_sum hbound
  rw [show (fun s : ℝ ↦ qBorelMerom (q : ℂ) a b (s : ℂ)) =
      fun s : ℝ ↦ ∑' l : ℕ, term l (s : ℂ) from
    funext fun s ↦ qBorelMerom_def (q : ℂ) a b (s : ℂ)]
  exact (hcont_ball.continuousAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self (by norm_num)))).comp Complex.continuous_ofReal.continuousAt

/-- Coordinate box bounds for a complex ball. -/
lemma ball_re_im_box (w₀ : ℂ) {r : ℝ} (w : ℂ) (hw : w ∈ Metric.ball w₀ r) :
    w₀.re - r ≤ w.re ∧ w.re ≤ w₀.re + r ∧ |w.im| ≤ |w₀.im| + r := by
  have hdist : ‖w - w₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hre : |w.re - w₀.re| ≤ ‖w - w₀‖ := Complex.abs_re_le_norm (w - w₀)
  have him : |w.im - w₀.im| ≤ ‖w - w₀‖ := Complex.abs_im_le_norm (w - w₀)
  refine ⟨by linarith [(abs_le.mp (hre.trans hdist.le)).1],
    by linarith [(abs_le.mp (hre.trans hdist.le)).2], ?_⟩
  calc |w.im| = |(w.im - w₀.im) + w₀.im| := by ring_nf
    _ ≤ |w.im - w₀.im| + |w₀.im| := abs_add_le _ _
    _ ≤ r + |w₀.im| := by linarith
    _ = |w₀.im| + r := by ring

/-- Analyticity of `ySolELog q a b` on the strip/half-plane $\{w : \|e^w\| < q / D\}$
across all Riemann sheets. -/
theorem analyticOnNhd_ySolELog {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l) :
    AnalyticOnNhd ℂ (ySolELog q a b) {w : ℂ | ‖Complex.exp w‖ < q / D} := by
  have hopen : IsOpen {w : ℂ | ‖Complex.exp w‖ < q / D} :=
    isOpen_lt (Complex.continuous_exp.norm) continuous_const
  rw [analyticOnNhd_iff_differentiableOn hopen]
  intro w₀ hw₀
  have hw₀_re : w₀.re < Real.log (q / D) := by
    have h1 : Real.exp w₀.re < q / D := by simpa [Complex.norm_exp] using hw₀
    rwa [← Real.exp_log (div_pos hq0 hD), Real.exp_lt_exp] at h1
  let r : ℝ := min 1 ((Real.log (q / D) - w₀.re) / 2)
  have hr0 : 0 < r := lt_min one_pos (half_pos (sub_pos.mpr hw₀_re))
  have hB : w₀.re + r < Real.log (q / D) := by
    dsimp [r]; linarith [min_le_right (1 : ℝ) ((Real.log (q / D) - w₀.re) / 2)]
  obtain ⟨g, hg_int, hg_bd⟩ := qExpKernelLog_integrand_bound_local
    (A_re := w₀.re - r) (B_re := w₀.re + r) (B_im := |w₀.im| + r)
    hq0 hq1 hM hD (by linarith) hB (by positivity) hsum
  let F : ℂ → ℝ → ℂ := fun w t ↦
    qBorelMerom (q : ℂ) a b (t : ℂ) * qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun w t ↦
    (-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)) * F w t
  have hmeas : ∀ w ∈ Metric.ball w₀ r,
      AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi 0)) := fun w _ ↦ by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    exact (((analyticAt_qBorelMerom_Ioi hq0 hq1 hM hD hsum ht_pos).mul
      (qExpKernelLog_continuousAt q w ht_pos)).div Complex.continuous_ofReal.continuousAt
      (Complex.ofReal_ne_zero.mpr ht_pos.ne')).continuousWithinAt
  have hF_int : Integrable (F w₀) (volume.restrict (Set.Ioi 0)) := by
    have hbox := ball_re_im_box w₀ w₀ (Metric.mem_ball_self hr0)
    refine hg_int.mono' (hmeas w₀ (Metric.mem_ball_self hr0)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h1 := hg_bd hbox.1 hbox.2.1 hbox.2.2 (Set.mem_Ioi.mp ht)
    have hnn : 0 ≤ ‖-((Real.log t : ℂ) - w₀ - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)‖ :=
      norm_nonneg _
    exact (le_mul_of_one_le_left (norm_nonneg _) (by linarith)).trans h1
  have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have hpre_cont : ContinuousAt (fun s : ℝ ↦
        -((Real.log s : ℂ) - w₀ - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)) t :=
      (((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht_pos.ne')).sub
        continuousAt_const).sub continuousAt_const).neg.div_const _
    exact (hpre_cont.mul (((analyticAt_qBorelMerom_Ioi hq0 hq1 hM hD hsum ht_pos).mul
      (qExpKernelLog_continuousAt q w₀ ht_pos)).div Complex.continuous_ofReal.continuousAt
      (Complex.ofReal_ne_zero.mpr ht_pos.ne'))).continuousWithinAt
  have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ w ∈ Metric.ball w₀ r,
      ‖F' w t‖ ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    have hbox := ball_re_im_box w₀ w hw
    dsimp only [F']; rw [norm_mul]
    have hnn : 0 ≤ ‖F w t‖ := norm_nonneg _
    exact (mul_le_mul_of_nonneg_right (by linarith) hnn).trans
      (hg_bd hbox.1 hbox.2.1 hbox.2.2 (Set.mem_Ioi.mp ht))
  have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ w ∈ Metric.ball w₀ r,
      HasDerivAt (F · t) (F' w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w _
    have h_full := ((qExpKernelLog_hasDerivAt hq0 hq1 t w).const_mul
      (qBorelMerom (q : ℂ) a b (t : ℂ))).div_const (t : ℂ)
    exact h_full.congr_deriv (by dsimp [F, F']; ring)
  have hint_deriv :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hr0)
      (Eventually.mono (Metric.ball_mem_nhds w₀ hr0) hmeas) hF_int hF'_meas h_bound hg_int
      h_diff).2
  exact ((hint_deriv.differentiableAt.const_mul (qNormConst q : ℂ)).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by rw [ySolELog_def, qLaplaceELog_def])).differentiableWithinAt

/-- Agreement of `ySolELog` with the rotated Laplace integral `ySolRotE` on the overlapping
strip $\alpha - \pi < \mathrm{Im}(w) < \pi + \alpha$, $\|e^w\| < q / D$. -/
theorem ySolELog_eq_ySolRotE {q M D α : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) (hα0 : 0 < α) (hα : α < Real.pi) {a b : ℕ → ℂ}
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    {w : ℂ} (hw_lo : α - Real.pi < w.im) (hw_hi : w.im < Real.pi + α)
    (hw_rad : ‖Complex.exp w‖ < q / D) :
    ySolELog q a b w = ySolRotE q a b α w := by
  let S : Set ℂ := {ζ : ℂ | α - Real.pi < ζ.im ∧ ζ.im < Real.pi + α ∧ ‖Complex.exp ζ‖ < q / D}
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_lt Complex.continuous_im continuous_const).inter
        (isOpen_lt Complex.continuous_exp.norm continuous_const))
  have hS_eq : S = {ζ : ℂ | α - Real.pi < ζ.im} ∩ {ζ : ℂ | ζ.im < Real.pi + α} ∩
      {ζ : ℂ | ζ.re < Real.log (q / D)} := by
    ext ζ; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Complex.norm_exp]
    rw [← Real.exp_log (div_pos hq0 hD), Real.exp_lt_exp, Real.exp_log (div_pos hq0 hD)]; tauto
  have hS_conv : Convex ℝ S := by
    rw [hS_eq]
    exact ((convex_halfSpace_im_gt (α - Real.pi)).inter
      (convex_halfSpace_im_lt (Real.pi + α))).inter (convex_halfSpace_re_lt (Real.log (q / D)))
  have hf1 : AnalyticOnNhd ℂ (ySolELog q a b) S :=
    (analyticOnNhd_ySolELog hq0 hq1 hM hD hsum).mono fun _ hζ ↦ hζ.2.2
  have hf2 : AnalyticOnNhd ℂ (ySolRotE q a b α) S :=
    (differentiableOn_ySolRotE hq0 hq1 hM hD hα0 hα hsum).analyticOnNhd hS_open
  let w₀ : ℂ := ((Real.log (q / (2 * D)) : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
  have hw₀_re : w₀.re = Real.log (q / (2 * D)) := by simp [w₀]
  have hw₀_im : w₀.im = Real.pi / 2 := by simp [w₀]
  have hw₀_exp : ‖Complex.exp w₀‖ < q / D := by
    rw [Complex.norm_exp, hw₀_re, Real.exp_log (by positivity),
      div_lt_div_iff_of_pos_left hq0 (by positivity) hD]; linarith
  have hw₀_mem : w₀ ∈ S := ⟨by rw [hw₀_im]; linarith, by rw [hw₀_im]; linarith, hw₀_exp⟩
  have hopen0 : IsOpen {ζ : ℂ | 0 < ζ.im ∧ ζ.im < Real.pi ∧ ‖Complex.exp ζ‖ < q / D} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_lt Complex.continuous_im continuous_const).inter
        (isOpen_lt Complex.continuous_exp.norm continuous_const))
  have hw₀_in0 : w₀ ∈ {ζ : ℂ | 0 < ζ.im ∧ ζ.im < Real.pi ∧ ‖Complex.exp ζ‖ < q / D} :=
    ⟨by rw [hw₀_im]; positivity, by rw [hw₀_im]; linarith [Real.pi_pos], hw₀_exp⟩
  have hev : ySolELog q a b =ᶠ[𝓝 w₀] ySolRotE q a b α := by
    filter_upwards [hopen0.mem_nhds hw₀_in0] with ζ hζ
    rw [ySolELog_eq_ySolE hq0 hq1 hM hD hsum
        (abs_lt.mpr ⟨by linarith [hζ.1, Real.pi_pos], hζ.2.1⟩) hζ.2.2,
      ySolRotE_eq_ySolE hq0 hq1 hM hD hα0 hα hsum hζ.1 hζ.2.1 hζ.2.2]
  exact hf1.eqOn_of_preconnected_of_eventuallyEq hf2 hS_conv.isPreconnected hw₀_mem hev
    ⟨hw_lo, hw_hi, hw_rad⟩


end LogCoverE

end Papers.arxiv_2611_12688
