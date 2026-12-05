module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Virginia Worf, "MA(1)
   processes with Laplace innovations conditioned to stay positive", arXiv:2609.08794v1,
   https://arxiv.org/abs/2609.08794v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08794.QSpecialFunctions
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Analytic and Trigonometric Properties of $q$-Exponential and $q$-Trigonometric Functions

Formalizes Lemma 2.8, Corollaries 2.9–2.13 of `arXiv:2609.08794`, and gives a self-contained
first-principles proof of `[AR]` Lemma 12 via the polar phase
$\vartheta_\theta(x) = \sum_{k=0}^\infty \arctan(x (1 - \theta)\theta^k)$ for $0 < \theta < 1$.

## Main declarations

- `norm_qExp_gt_neg_of_re_pos`, `norm_qExp_lt_neg_of_re_neg`: $|e_\theta(-z)| < |e_\theta(z)|$
  for $\mathrm{Re}(z) > 0$ (Lemma 2.8).
- `hasSum_logDeriv_qExp_of_gt_one`, `estimate_pos_e_prime_e`: logarithmic derivative series and
  positivity of $(e_\theta'/e_\theta)(ix) + (e_\theta'/e_\theta)(-ix)$ (Corollary 2.9).
- `meromorphicOn_qCos_of_lt_one`, `meromorphicOn_qSin_of_lt_one`,
  `analyticAt_qCos_of_notMem_qPoleSet`, `analyticAt_qSin_of_notMem_qPoleSet`,
  `meromorphicOrderAt_qCos_qPolePos`, `meromorphicOrderAt_qCos_qPoleNeg`,
  `meromorphicOrderAt_qSin_qPolePos`, `meromorphicOrderAt_qSin_qPoleNeg`: meromorphicity and
  simple poles of $\cos_\theta$ and $\sin_\theta$ for $0 < \theta < 1$ (Corollary 2.10).
- `differentiable_qCos_of_one_le`, `differentiable_qSin_of_one_le`: entireness for $\theta \ge 1$
  (Corollary 2.11).
- `qCos_ne_zero_or_qSin_ne_zero`, `qCos_sq_add_qSin_sq`: no common zeros (Corollary 2.12).
- `qPhase`, `qExp_I_mul_ofReal_polar`: polar formula
  $e_\theta(ix) = |e_\theta(ix)| e^{i \vartheta_\theta(x)}$ and real cosine/sine formulas.
- `qCosFirstZero`, `qTan`, `qArctan`: smallest positive zero $z_c(\theta)$ of $\cos_\theta$,
  strictly increasing bijection $\tan_\theta : [0, z_c(\theta)) \to [0, \infty)$ (`[AR]` Lemma 12),
  its inverse $\arctan_\theta$, and $\arctan_{\theta^{-1}} = \arctan_\theta$ (Corollary 2.13).

## Source correspondence

Section 1.1 (lines 163–168) and Section 2.2 (lines 452–531: `\label{estimate_e_theta_ge_1_prelim}`,
`\label{estimate_pos_e_prime_e}`, `\label{sin_and_cos_prelim_1}`, `\label{sin_and_cos_prelim_2}`,
`\label{sin_and_cos_prelim_3}`, `\label{arctan_cor}`) of `arXiv:2609.08794`.

-/

public section

namespace Papers.arxiv_2609_08794

open Filter Set Topology Complex

/-! ### Nonvanishing, analyticity, and norm comparisons (Lemma 2.8) -/

private lemma norm_lt_one_of_pos_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ‖(θ : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg hθ0.le]; exact hθ1

private lemma norm_inv_lt_one_of_gt_one {θ : ℝ} (hθ : 1 < θ) : ‖((θ⁻¹ : ℝ) : ℂ)‖ < 1 :=
  norm_lt_one_of_pos_of_lt_one (inv_pos.mpr (zero_lt_one.trans hθ)) (inv_lt_one_of_one_lt₀ hθ)

private lemma qPole_eq_ofReal (θ : ℝ) (n : ℕ) :
    ((1 - (θ : ℂ)) * (θ : ℂ) ^ n)⁻¹ = ((((1 - θ) * θ ^ n)⁻¹ : ℝ) : ℂ) := by
  push_cast; rfl

private lemma qPole_of_lt_one_re_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (n : ℕ) :
    0 < (((1 - (θ : ℂ)) * (θ : ℂ) ^ n)⁻¹).re := by
  rw [qPole_eq_ofReal, Complex.ofReal_re]
  exact inv_pos.mpr (mul_pos (sub_pos.mpr hθ1) (pow_pos hθ0 n))

private lemma qZero_of_gt_one_re_neg {θ : ℝ} (hθ : 1 < θ) (n : ℕ) :
    (-((1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) ^ n)⁻¹).re < 0 := by
  rw [qPole_eq_ofReal, ← Complex.ofReal_neg, Complex.ofReal_re]
  exact neg_lt_zero.mpr (inv_pos.mpr (mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hθ))
    (pow_pos (inv_pos.mpr (zero_lt_one.trans hθ)) n)))

lemma not_qPole_of_re_le_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℂ} (hz : z.re ≤ 0)
    (n : ℕ) : z ≠ ((1 - (θ : ℂ)) * (θ : ℂ) ^ n)⁻¹ := fun heq ↦ by
  have hpos := qPole_of_lt_one_re_pos hθ0 hθ1 n; rw [← heq] at hpos; linarith

lemma qExp_ne_zero_of_re_nonneg_of_gt_one {θ : ℝ} (hθ : 1 < θ) {z : ℂ} (hz : 0 ≤ z.re) :
    qExp θ z ≠ 0 := fun h0 ↦ by
  rw [qExp_eq_zero_iff_of_gt_one hθ] at h0; obtain ⟨n, rfl⟩ := h0
  exact absurd (qZero_of_gt_one_re_neg hθ n) (not_lt.mpr hz)

lemma qExp_ne_zero_of_im_ne_zero {θ : ℝ} (hθ : 0 < θ) {z : ℂ} (hz : z.im ≠ 0) :
    qExp θ z ≠ 0 := by
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · refine qExp_ne_zero_of_lt_one hθ hlt fun n heq ↦ hz ?_
    rw [heq, qPole_eq_ofReal, Complex.ofReal_im]
  · rw [qExp_one]; exact Complex.exp_ne_zero z
  · intro h0; rw [qExp_eq_zero_iff_of_gt_one hgt] at h0; obtain ⟨n, rfl⟩ := h0
    apply hz; rw [qPole_eq_ofReal, ← Complex.ofReal_neg, Complex.ofReal_im]

lemma analyticAt_qExp_of_im_ne_zero {θ : ℝ} (hθ : 0 < θ) {z : ℂ} (hz : z.im ≠ 0) :
    AnalyticAt ℂ (qExp θ) z := by
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · refine analyticAt_qExp_of_lt_one hθ hlt fun n heq ↦ hz ?_
    rw [heq, qPole_eq_ofReal, Complex.ofReal_im]
  · simpa only [show qExp 1 = Complex.exp from funext qExp_one] using
      Complex.differentiable_exp.analyticAt z
  · exact (differentiable_qExp_of_gt_one hgt).analyticAt z

lemma qExp_I_mul_ofReal_ne_zero {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : qExp θ (I * (x : ℂ)) ≠ 0 := by
  have hre : (I * (x : ℂ)).re = 0 := by simp
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · exact qExp_ne_zero_of_lt_one hθ hlt (not_qPole_of_re_le_zero hθ hlt hre.le)
  · rw [qExp_one]; exact Complex.exp_ne_zero _
  · exact qExp_ne_zero_of_re_nonneg_of_gt_one hgt hre.ge

lemma qExp_neg_I_mul_ofReal_ne_zero {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    qExp θ (-I * (x : ℂ)) ≠ 0 := by
  rw [show -I * (x : ℂ) = I * ((-x : ℝ) : ℂ) from by push_cast; ring]
  exact qExp_I_mul_ofReal_ne_zero hθ (-x)

lemma analyticAt_qExp_I_mul_ofReal {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    AnalyticAt ℂ (qExp θ) (I * (x : ℂ)) := by
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · exact analyticAt_qExp_of_lt_one hθ hlt (not_qPole_of_re_le_zero hθ hlt (by simp))
  · simpa only [show qExp 1 = Complex.exp from funext qExp_one] using
      Complex.differentiable_exp.analyticAt _
  · exact (differentiable_qExp_of_gt_one hgt).analyticAt _

lemma analyticAt_qExp_neg_I_mul_ofReal {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    AnalyticAt ℂ (qExp θ) (-I * (x : ℂ)) := by
  rw [show -I * (x : ℂ) = I * ((-x : ℝ) : ℂ) from by push_cast; ring]
  exact analyticAt_qExp_I_mul_ofReal hθ (-x)

private lemma multipliable_one_add_mul_pow {θ : ℝ} (hθ : 1 < θ) (w : ℂ) :
    Multipliable fun k : ℕ ↦ 1 + w * (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) ^ k := by
  have hm : Multipliable fun k : ℕ ↦ 1 - (-w * (1 - ((θ⁻¹ : ℝ) : ℂ))) * ((θ⁻¹ : ℝ) : ℂ) ^ k :=
    multipliable_one_sub_of_summable (by
      simpa only [norm_mul, norm_pow] using
        (summable_geometric_of_lt_one (norm_nonneg _) (norm_inv_lt_one_of_gt_one hθ)).mul_left
          ‖-w * (1 - ((θ⁻¹ : ℝ) : ℂ))‖)
  exact hm.congr fun k ↦ by ring

private lemma multipliable_norm_one_add_mul_pow_succ {θ : ℝ} (hθ : 1 < θ) (w : ℂ) :
    Multipliable fun k : ℕ ↦ ‖1 + w * (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) ^ (k + 1)‖ :=
  ((multipliable_one_add_mul_pow hθ (w * ((θ⁻¹ : ℝ) : ℂ))).congr fun k ↦ by
    rw [pow_succ']; ring).norm

private lemma norm_sub_mul_lt_add_mul {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 0 < c) :
    ‖1 - z * (c : ℂ)‖ < ‖1 + z * (c : ℂ)‖ := by
  have hsq : ‖1 - z * (c : ℂ)‖ ^ 2 < ‖1 + z * (c : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im, Complex.add_im, Complex.one_im,
      Complex.mul_im, zero_add, zero_sub]
    nlinarith [mul_pos hz hc]
  nlinarith [norm_nonneg (1 - z * (c : ℂ)), norm_nonneg (1 + z * (c : ℂ))]

private lemma tprod_norm_lt_of_lt {f g : ℕ → ℂ} (hf : Multipliable f) (hg : Multipliable g)
    (hf_s : Multipliable fun k ↦ ‖f (k + 1)‖) (hg_s : Multipliable fun k ↦ ‖g (k + 1)‖)
    (hg0 : (∏' k : ℕ, g k) ≠ 0) (hlt : ∀ k : ℕ, ‖g k‖ < ‖f k‖) :
    ‖∏' k : ℕ, g k‖ < ‖∏' k : ℕ, f k‖ := by
  have hg_split : ‖∏' k : ℕ, g k‖ = ‖g 0‖ * ∏' k : ℕ, ‖g (k + 1)‖ := by
    rw [hg.norm_tprod, tprod_eq_zero_mul' (f := fun k ↦ ‖g k‖) hg_s]
  have hf_split : ‖∏' k : ℕ, f k‖ = ‖f 0‖ * ∏' k : ℕ, ‖f (k + 1)‖ := by
    rw [hf.norm_tprod, tprod_eq_zero_mul' (f := fun k ↦ ‖f k‖) hf_s]
  have hpos_g : 0 < ‖g 0‖ * ∏' k : ℕ, ‖g (k + 1)‖ := hg_split ▸ norm_pos_iff.mpr hg0
  have htail_pos : 0 < ∏' k : ℕ, ‖g (k + 1)‖ := pos_of_mul_pos_right hpos_g (norm_nonneg _)
  have htail_le : (∏' k : ℕ, ‖g (k + 1)‖) ≤ ∏' k : ℕ, ‖f (k + 1)‖ :=
    le_of_tendsto_of_tendsto hg_s.hasProd.tendsto_prod_nat hf_s.hasProd.tendsto_prod_nat
      (Eventually.of_forall fun _ ↦
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ (hlt (k + 1)).le)
  rw [hg_split, hf_split]
  exact (mul_lt_mul_of_pos_right (hlt 0) htail_pos).trans_le
    (mul_le_mul_of_nonneg_left htail_le (norm_nonneg _))

private lemma norm_qExp_gt_neg_of_re_pos_gt_one {θ : ℝ} (hθ : 1 < θ) {z : ℂ} (hz : 0 < z.re) :
    ‖qExp θ (-z)‖ < ‖qExp θ z‖ := by
  by_cases hneg : qExp θ (-z) = 0
  · rw [hneg, norm_zero]; exact norm_pos_iff.mpr (qExp_ne_zero_of_re_nonneg_of_gt_one hθ hz.le)
  rw [qExp_eq_tprod_of_gt_one hθ (-z)] at hneg
  rw [qExp_eq_tprod_of_gt_one hθ (-z), qExp_eq_tprod_of_gt_one hθ z]
  refine tprod_norm_lt_of_lt (multipliable_one_add_mul_pow hθ z)
    (multipliable_one_add_mul_pow hθ (-z)) (multipliable_norm_one_add_mul_pow_succ hθ z)
    (multipliable_norm_one_add_mul_pow_succ hθ (-z)) hneg fun k ↦ ?_
  have hc : 0 < (1 - θ⁻¹) * θ⁻¹ ^ k :=
    mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hθ))
      (pow_pos (inv_pos.mpr (zero_lt_one.trans hθ)) k)
  rw [show 1 + -z * (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) ^ k =
      1 - z * (((1 - θ⁻¹) * θ⁻¹ ^ k : ℝ) : ℂ) by push_cast; ring,
    show 1 + z * (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) ^ k =
      1 + z * (((1 - θ⁻¹) * θ⁻¹ ^ k : ℝ) : ℂ) by push_cast; ring]
  exact norm_sub_mul_lt_add_mul hz hc

/-- Lemma 2.8 (`estimate_e_theta_ge_1_prelim`), right half-plane: for $\theta > 0$ and
$\mathrm{Re}(z) > 0$ (outside the poles of $e_\theta$ when $\theta < 1$),
$|e_\theta(-z)| < |e_\theta(z)|$. -/
theorem norm_qExp_gt_neg_of_re_pos {θ : ℝ} (hθ : 0 < θ) {z : ℂ} (hz_re : 0 < z.re)
    (hz : θ < 1 → ∀ n : ℕ, z ≠ ((1 - (θ : ℂ)) * (θ : ℂ) ^ n)⁻¹) :
    ‖qExp θ (-z)‖ < ‖qExp θ z‖ := by
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · have hinv : 1 < θ⁻¹ := one_lt_inv₀ hθ |>.mpr hlt
    have hz_inv_ne : qExp θ⁻¹ (-z) ≠ 0 := fun h0 ↦ by
      rw [qExp_eq_zero_iff_of_gt_one hinv] at h0; obtain ⟨n, heq⟩ := h0
      exact hz hlt n (by simpa [inv_inv] using congr_arg Neg.neg heq)
    rw [qExp_eq_inv_qExp_inv hθ (-z), qExp_eq_inv_qExp_inv hθ z, neg_neg, norm_inv, norm_inv]
    exact inv_strictAnti₀ (norm_pos_iff.mpr hz_inv_ne)
      (norm_qExp_gt_neg_of_re_pos_gt_one hinv hz_re)
  · rw [qExp_one, qExp_one, Complex.norm_exp, Complex.norm_exp, Complex.neg_re]
    exact Real.exp_lt_exp.mpr (by linarith)
  · exact norm_qExp_gt_neg_of_re_pos_gt_one hgt hz_re

/-- Lemma 2.8 (`estimate_e_theta_ge_1_prelim`), left half-plane: for $\theta > 0$ and
$\mathrm{Re}(z) < 0$ (outside the poles of $e_\theta(-\cdot)$ when $\theta < 1$),
$|e_\theta(z)| < |e_\theta(-z)|$. -/
theorem norm_qExp_lt_neg_of_re_neg {θ : ℝ} (hθ : 0 < θ) {z : ℂ} (hz_re : z.re < 0)
    (hz : θ < 1 → ∀ n : ℕ, -z ≠ ((1 - (θ : ℂ)) * (θ : ℂ) ^ n)⁻¹) :
    ‖qExp θ z‖ < ‖qExp θ (-z)‖ := by
  simpa only [neg_neg] using norm_qExp_gt_neg_of_re_pos hθ (neg_pos.mpr hz_re) hz

/-! ### Logarithmic derivative of $e_\theta$ (Corollary 2.9) -/

private lemma summable_norm_logDeriv_qPochhammerInf_terms {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) :
    Summable fun k : ℕ ↦ ‖-(q ^ k) / (1 - w * q ^ k)‖ := by
  have hlim : Tendsto (fun k : ℕ ↦ ‖1 - w * q ^ k‖) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ 1 - w * q ^ k) atTop (𝓝 1) := by
      simpa using
        tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul w)
    simpa using h0.norm
  have hev : ∀ᶠ k : ℕ in cofinite, ‖‖-(q ^ k) / (1 - w * q ^ k)‖‖ ≤ 2 * ‖q‖ ^ k := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hk
    rw [norm_norm, norm_div, norm_neg, norm_pow]
    calc
      ‖q‖ ^ k / ‖1 - w * q ^ k‖ ≤ ‖q‖ ^ k / (1 / 2) :=
        div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg q) k) (by norm_num) hk.le
      _ = 2 * ‖q‖ ^ k := by ring
  exact Summable.of_norm_bounded_eventually
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2) hev

private lemma logDeriv_qPochhammer_eq_sum {q : ℂ} (w : ℂ) (m : ℕ)
    (hw : ∀ k < m, 1 - w * q ^ k ≠ 0) :
    logDeriv (fun u : ℂ ↦ TauCeti.qPochhammer u q m) w =
      ∑ k ∈ Finset.range m, -(q ^ k) / (1 - w * q ^ k) := by
  rw [show (fun u : ℂ ↦ TauCeti.qPochhammer u q m) = ∏ k ∈ Finset.range m, fun u : ℂ ↦ 1 - u * q ^ k
    from funext fun u ↦ by simp only [Finset.prod_apply, TauCeti.qPochhammer_def], logDeriv_prod]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd : HasDerivAt (fun u : ℂ ↦ 1 - u * q ^ k) (-(q ^ k)) w := by
      simpa using (hasDerivAt_const w (1 : ℂ)).fun_sub ((hasDerivAt_id w).mul_const (q ^ k))
    rw [logDeriv_apply, hd.deriv]
  · exact fun k hk ↦ hw k (Finset.mem_range.mp hk)
  · exact fun k _ ↦ (differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.mul_const (q ^ k))

private lemma hasSum_logDeriv_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) {w : ℂ}
    (hw : TauCeti.qPochhammerInf w q ≠ 0) :
    HasSum (fun k : ℕ ↦ -(q ^ k) / (1 - w * q ^ k))
      (logDeriv (fun u : ℂ ↦ TauCeti.qPochhammerInf u q) w) := by
  let F : ℂ → ℂ := fun u ↦ TauCeti.qPochhammerInf u q
  have hF_diff : Differentiable ℂ F := TauCeti.differentiable_qPochhammerInf_left hq
  have hlogF_cont : ContinuousAt (logDeriv F) 0 := by
    change ContinuousAt (fun u ↦ deriv F u / F u) 0
    exact (hF_diff.analyticAt 0).deriv.continuousAt.div
      hF_diff.continuous.continuousAt (by simp [F])
  have hfactor_ne : ∀ k : ℕ, 1 - w * q ^ k ≠ 0 := fun k hk ↦ hw <| by
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq w (k + 1),
      TauCeti.qPochhammer_eq_zero_iff.mpr ⟨k, Nat.lt_succ_self k, sub_eq_zero.mp hk |>.symm⟩,
      zero_mul]
  have hdiff_qPoch : ∀ m : ℕ, Differentiable ℂ fun u : ℂ ↦ TauCeti.qPochhammer u q m := fun m ↦ by
    rw [show (fun u : ℂ ↦ TauCeti.qPochhammer u q m) = fun u ↦ ∏ k ∈ Finset.range m, (1 - u * q ^ k)
      from funext fun u ↦ TauCeti.qPochhammer_def u q m]
    exact Differentiable.fun_finsetProd fun _ _ ↦
      (differentiable_const (1 : ℂ)).sub (differentiable_id.mul_const _)
  have hsplit : ∀ m : ℕ, logDeriv F w =
      (∑ k ∈ Finset.range m, -(q ^ k) / (1 - w * q ^ k)) +
        logDeriv F (w * q ^ m) * q ^ m := fun m ↦ by
    have hFeq : F = (fun u : ℂ ↦ TauCeti.qPochhammer u q m) * (fun u : ℂ ↦ F (u * q ^ m)) :=
      funext fun u ↦ TauCeti.qPochhammerInf_eq_qPochhammer_mul hq u m
    have hqPoch_ne : TauCeti.qPochhammer w q m ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      exact fun k _ heq ↦ hfactor_ne k (sub_eq_zero.mpr heq.symm)
    have htail_ne : F (w * q ^ m) ≠ 0 := fun h0 ↦ hw <| by
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq w m]
      change TauCeti.qPochhammer w q m * F (w * q ^ m) = 0; rw [h0, mul_zero]
    have hmul_d : DifferentiableAt ℂ (fun u : ℂ ↦ u * q ^ m) w := differentiableAt_id.mul_const _
    have htail_diff : DifferentiableAt ℂ (fun u : ℂ ↦ F (u * q ^ m)) w :=
      (hF_diff.comp (differentiable_id.mul_const (q ^ m))) w
    conv_lhs => rw [hFeq]
    rw [logDeriv_mul w hqPoch_ne htail_ne (hdiff_qPoch m w) htail_diff]
    congr 1
    · exact logDeriv_qPochhammer_eq_sum w m fun k _ ↦ hfactor_ne k
    · have hderiv : deriv (fun u : ℂ ↦ u * q ^ m) w = q ^ m := by
        simpa only [one_mul] using ((hasDerivAt_id' w).mul_const (q ^ m)).deriv
      rw [show (fun u : ℂ ↦ F (u * q ^ m)) = F ∘ (fun u : ℂ ↦ u * q ^ m) from rfl,
        logDeriv_comp (f := F) (g := fun u : ℂ ↦ u * q ^ m) (hF_diff (w * q ^ m)) hmul_d, hderiv]
  have hrem_tendsto : Tendsto (fun m : ℕ ↦ logDeriv F (w * q ^ m) * q ^ m) atTop (𝓝 0) := by
    have hq_t : Tendsto (fun m : ℕ ↦ q ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
    simpa using (hlogF_cont.tendsto.comp (by simpa using hq_t.const_mul w)).mul hq_t
  have hsum_tendsto : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, -(q ^ k) / (1 - w * q ^ k))
      atTop (𝓝 (logDeriv F w)) := by
    rw [show (fun m : ℕ ↦ ∑ k ∈ Finset.range m, -(q ^ k) / (1 - w * q ^ k)) =
        fun m ↦ logDeriv F w - logDeriv F (w * q ^ m) * q ^ m from
      funext fun m ↦ eq_sub_of_add_eq (hsplit m).symm]
    simpa using tendsto_const_nhds.sub hrem_tendsto
  exact (hasSum_iff_tendsto_nat_of_summable_norm
    (summable_norm_logDeriv_qPochhammerInf_terms hq w)).mpr hsum_tendsto

/-- For $\theta > 1$ and $w \in \mathbb{C}$ with $e_\theta(w) \ne 0$, the logarithmic derivative
of $e_\theta$ has the series expansion
$\sum_{k=0}^\infty \frac{(1 - \theta^{-1}) \theta^{-k}}{1 + w (1 - \theta^{-1}) \theta^{-k}}$. -/
theorem hasSum_logDeriv_qExp_of_gt_one {θ : ℝ} (hθ : 1 < θ) {w : ℂ} (hw : qExp θ w ≠ 0) :
    HasSum
      (fun k : ℕ ↦ (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) ^ k /
        (1 + w * (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) ^ k))
      (logDeriv (qExp θ) w) := by
  have hq := norm_inv_lt_one_of_gt_one hθ
  let c : ℂ := 1 - ((θ⁻¹ : ℝ) : ℂ)
  let g : ℂ → ℂ := fun u ↦ -u * c
  have hw' : TauCeti.qPochhammerInf (g w) ((θ⁻¹ : ℝ) : ℂ) ≠ 0 := by rwa [← qExp_of_gt_one hθ w]
  have hdg : HasDerivAt g (-c) w := by simpa [g] using (hasDerivAt_id w).neg.mul_const c
  have hlog : logDeriv (qExp θ) w =
      logDeriv (fun u : ℂ ↦ TauCeti.qPochhammerInf u ((θ⁻¹ : ℝ) : ℂ)) (g w) * (-c) := by
    rw [show qExp θ = (fun u : ℂ ↦ TauCeti.qPochhammerInf u ((θ⁻¹ : ℝ) : ℂ)) ∘ g from
        funext (qExp_of_gt_one hθ),
      logDeriv_comp (TauCeti.differentiable_qPochhammerInf_left hq (g w)) hdg.differentiableAt,
      hdg.deriv]
  rw [hlog]
  refine ((hasSum_logDeriv_qPochhammerInf hq hw').mul_right (-c)).congr_fun fun k ↦ ?_
  dsimp only [g, c]; ring

private lemma logDeriv_inv_fun {f : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℂ f w) (hfw : f w ≠ 0) :
    logDeriv (fun u ↦ (f u)⁻¹) w = -logDeriv f w := by
  rw [logDeriv_apply, logDeriv_apply, deriv_fun_inv'' hf hfw]; field_simp [hfw]

lemma logDeriv_qExp_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {w : ℂ}
    (hw : ∀ n : ℕ, w ≠ ((1 - (θ : ℂ)) * (θ : ℂ) ^ n)⁻¹) :
    logDeriv (qExp θ) w = logDeriv (qExp θ⁻¹) (-w) := by
  have hinv : 1 < θ⁻¹ := one_lt_inv₀ hθ0 |>.mpr hθ1
  have hdiff : DifferentiableAt ℂ (fun u : ℂ ↦ qExp θ⁻¹ (-u)) w :=
    ((differentiable_qExp_of_gt_one hinv) (-w)).comp w differentiableAt_id.neg
  have hne : qExp θ⁻¹ (-w) ≠ 0 := fun h0 ↦ by
    rw [qExp_eq_zero_iff_of_gt_one hinv] at h0; obtain ⟨n, heq⟩ := h0
    exact hw n (by simpa [inv_inv] using congr_arg Neg.neg heq)
  rw [show qExp θ = fun u ↦ (qExp θ⁻¹ (-u))⁻¹ from funext (qExp_eq_inv_qExp_inv hθ0),
    logDeriv_inv_fun hdiff hne, logDeriv_comp_neg, neg_neg]

private lemma logDeriv_qExp_I_add_neg_I_eq_ofReal_of_gt_one {θ : ℝ} (hθ : 1 < θ) (x : ℝ) :
    ∃ r : ℝ, 0 < r ∧
      logDeriv (qExp θ) (I * (x : ℂ)) + logDeriv (qExp θ) (-I * (x : ℂ)) = (r : ℂ) := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr (zero_lt_one.trans hθ)
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have h1 := hasSum_logDeriv_qExp_of_gt_one hθ (qExp_I_mul_ofReal_ne_zero (zero_lt_one.trans hθ) x)
  have h2 :=
    hasSum_logDeriv_qExp_of_gt_one hθ (qExp_neg_I_mul_ofReal_ne_zero (zero_lt_one.trans hθ) x)
  let f : ℕ → ℝ := fun k ↦ 2 * ((1 - θ⁻¹) * θ⁻¹ ^ k) / (1 + ((1 - θ⁻¹) * θ⁻¹ ^ k * x) ^ 2)
  have hf_pos : ∀ k : ℕ, 0 < f k := fun k ↦ div_pos
    (mul_pos two_pos (mul_pos (sub_pos.mpr hinv1) (pow_pos hinv0 k))) (by positivity)
  have hf_summ : Summable f := Summable.of_nonneg_of_le (fun k ↦ (hf_pos k).le) (fun k ↦ by
    have hc : 0 ≤ (1 - θ⁻¹) * θ⁻¹ ^ k := mul_nonneg (sub_pos.mpr hinv1).le (pow_nonneg hinv0.le k)
    calc
      f k ≤ 2 * ((1 - θ⁻¹) * θ⁻¹ ^ k) / 1 :=
        div_le_div_of_nonneg_left (mul_nonneg two_pos.le hc) zero_lt_one
          (le_add_of_nonneg_right (sq_nonneg _))
      _ = 2 * (1 - θ⁻¹) * θ⁻¹ ^ k := by ring)
    ((summable_geometric_of_lt_one hinv0.le hinv1).mul_left (2 * (1 - θ⁻¹)))
  refine ⟨∑' k : ℕ, f k, hf_summ.tsum_pos (fun k ↦ (hf_pos k).le) 0 (hf_pos 0), ?_⟩
  refine ((h1.add h2).congr_fun fun k ↦ ?_).unique (Complex.hasSum_ofReal.mpr hf_summ.hasSum)
  let c : ℝ := (1 - θ⁻¹) * θ⁻¹ ^ k
  have hne1 : 1 + I * ((c * x : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by simpa using congr_arg Complex.re h0
  have hne2 : 1 - I * ((c * x : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by simpa using congr_arg Complex.re h0
  have ht1 : (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) ^ k /
        (1 + I * (x : ℂ) * (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) ^ k) =
      (c : ℂ) / (1 + I * ((c * x : ℝ) : ℂ)) := by
    dsimp [c]; congr 1 <;> push_cast <;> ring
  have ht2 : (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) ^ k /
        (1 + -I * (x : ℂ) * (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) ^ k) =
      (c : ℂ) / (1 - I * ((c * x : ℝ) : ℂ)) := by
    dsimp [c]; congr 1 <;> push_cast <;> ring
  symm
  rw [ht1, ht2, div_add_div _ _ hne1 hne2,
    show (1 + I * ((c * x : ℝ) : ℂ)) * (1 - I * ((c * x : ℝ) : ℂ)) =
      ((1 + (c * x) ^ 2 : ℝ) : ℂ) by
      rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
      linear_combination -((c * x : ℝ) : ℂ) ^ 2 * Complex.I_sq,
    show (c : ℂ) * (1 - I * ((c * x : ℝ) : ℂ)) + (1 + I * ((c * x : ℝ) : ℂ)) * (c : ℂ) =
      ((2 * c : ℝ) : ℂ) by push_cast; ring]
  push_cast [f, c]; rfl

private lemma logDeriv_qExp_I_add_neg_I_eq_ofReal {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) (x : ℝ) :
    ∃ r : ℝ, 0 < r ∧
      logDeriv (qExp θ) (I * (x : ℂ)) + logDeriv (qExp θ) (-I * (x : ℂ)) = (r : ℂ) := by
  rcases lt_or_gt_of_ne hθ1 with hlt | hgt
  · rw [logDeriv_qExp_of_lt_one hθ hlt (not_qPole_of_re_le_zero hθ hlt (by simp)),
      logDeriv_qExp_of_lt_one hθ hlt (not_qPole_of_re_le_zero hθ hlt (by simp)),
      show -(I * (x : ℂ)) = -I * (x : ℂ) by ring,
      show -(-I * (x : ℂ)) = I * (x : ℂ) by ring, add_comm]
    exact logDeriv_qExp_I_add_neg_I_eq_ofReal_of_gt_one (one_lt_inv₀ hθ |>.mpr hlt) x
  · exact logDeriv_qExp_I_add_neg_I_eq_ofReal_of_gt_one hgt x

/-- Corollary 2.9 (`estimate_pos_e_prime_e`), real-valuedness: for $\theta > 0$ with
$\theta \ne 1$ and $x \in \mathbb{R}$,
$(e_\theta'/e_\theta)(ix) + (e_\theta'/e_\theta)(-ix)$ has zero imaginary part. -/
theorem logDeriv_qExp_I_add_neg_I_im_zero {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) (x : ℝ) :
    (logDeriv (qExp θ) (I * (x : ℂ)) + logDeriv (qExp θ) (-I * (x : ℂ))).im = 0 := by
  obtain ⟨r, _, hr⟩ := logDeriv_qExp_I_add_neg_I_eq_ofReal hθ hθ1 x; rw [hr, Complex.ofReal_im]

/-- Corollary 2.9 (`estimate_pos_e_prime_e`), positivity: for $\theta > 0$ with $\theta \ne 1$
and $x \in \mathbb{R}$, $(e_\theta'/e_\theta)(ix) + (e_\theta'/e_\theta)(-ix)$ has strictly
positive real part. -/
theorem logDeriv_qExp_I_add_neg_I_re_pos {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) (x : ℝ) :
    0 < (logDeriv (qExp θ) (I * (x : ℂ)) + logDeriv (qExp θ) (-I * (x : ℂ))).re := by
  obtain ⟨r, hr_pos, hr⟩ := logDeriv_qExp_I_add_neg_I_eq_ofReal hθ hθ1 x
  rw [hr, Complex.ofReal_re]; exact hr_pos

/-- Corollary 2.9 (`estimate_pos_e_prime_e`) bundled statement: for $\theta > 0$, $\theta \ne 1$,
and $x \in \mathbb{R}$ (in particular $x > 0$),
$(e_\theta'/e_\theta)(ix) + (e_\theta'/e_\theta)(-ix)$ is real and strictly positive. -/
theorem estimate_pos_e_prime_e {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1) (x : ℝ) :
    (logDeriv (qExp θ) (I * (x : ℂ)) + logDeriv (qExp θ) (-I * (x : ℂ))).im = 0 ∧
      0 < (logDeriv (qExp θ) (I * (x : ℂ)) + logDeriv (qExp θ) (-I * (x : ℂ))).re :=
  ⟨logDeriv_qExp_I_add_neg_I_im_zero hθ hθ1 x, logDeriv_qExp_I_add_neg_I_re_pos hθ hθ1 x⟩

/-! ### Meromorphicity, entireness, and non-common zeros of $\cos_\theta$ and $\sin_\theta$
(Corollaries 2.10–2.12) -/

private lemma notMem_qPoleSet_iff_I_mul_not_pole {θ : ℝ} (z : ℂ) :
    z ∉ qPoleSet θ ↔
      (∀ k : ℕ, I * z ≠ ((1 - (θ : ℂ)) * (θ : ℂ) ^ k)⁻¹) ∧
        (∀ k : ℕ, -I * z ≠ ((1 - (θ : ℂ)) * (θ : ℂ) ^ k)⁻¹) := by
  rw [mem_qPoleSet_iff]; push Not
  refine ⟨fun h ↦ ⟨fun k heq ↦ (h k).2 ?_, fun k heq ↦ (h k).1 ?_⟩,
    fun ⟨h1, h2⟩ k ↦ ⟨fun heq ↦ h2 k ?_, fun heq ↦ h1 k ?_⟩⟩
  · rw [qPoleNeg_def]
    simpa [← mul_assoc, Complex.I_sq, div_eq_mul_inv] using congr_arg (-I * ·) heq
  · rw [qPolePos_def]
    simpa [← mul_assoc, Complex.I_sq, div_eq_mul_inv] using congr_arg (I * ·) heq
  · rw [heq, qPolePos_def]; simp [div_eq_mul_inv, ← mul_assoc]
  · rw [heq, qPoleNeg_def]; simp [div_eq_mul_inv, ← mul_assoc]

private lemma analyticAt_qExp_mul_at_neg_pole {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {s z₀ : ℂ}
    {k : ℕ} (hs : s * z₀ = -((1 - (θ : ℂ)) * (θ : ℂ) ^ k)⁻¹) :
    AnalyticAt ℂ (fun z : ℂ ↦ qExp θ (s * z)) z₀ := by
  have hnot : ∀ n : ℕ, s * z₀ ≠ ((1 - (θ : ℂ)) * (θ : ℂ) ^ n)⁻¹ := fun n heq2 ↦ by
    have hre1 : (s * z₀).re < 0 := by rw [hs]; simpa using qPole_of_lt_one_re_pos hθ0 hθ1 k
    rw [heq2] at hre1; exact absurd hre1 (not_lt_of_gt (qPole_of_lt_one_re_pos hθ0 hθ1 n))
  exact (analyticAt_qExp_of_lt_one hθ0 hθ1 hnot).comp
    (((differentiable_const s).mul differentiable_id).analyticAt _)

private lemma meromorphicOrderAt_qExp_mul_at_pole {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {s z₀ : ℂ}
    (hs0 : s ≠ 0) {k : ℕ} (hs : s * z₀ = ((1 - (θ : ℂ)) * (θ : ℂ) ^ k)⁻¹) :
    meromorphicOrderAt (fun z : ℂ ↦ qExp θ (s * z)) z₀ = -1 := by
  have hg : AnalyticAt ℂ (fun z : ℂ ↦ s * z) z₀ :=
    ((differentiable_const s).mul differentiable_id).analyticAt _
  have hg' : deriv (fun z : ℂ ↦ s * z) z₀ ≠ 0 := by
    have hd : HasDerivAt (fun z : ℂ ↦ s * z) s z₀ := by simpa using (hasDerivAt_id z₀).const_mul s
    rwa [hd.deriv]
  change meromorphicOrderAt ((qExp θ) ∘ (fun z : ℂ ↦ s * z)) z₀ = -1
  rw [meromorphicOrderAt_comp_of_deriv_ne_zero hg hg', hs]
  exact meromorphicOrderAt_qExp_pole_of_lt_one hθ0 hθ1 k

private lemma meromorphicOrderAt_smul_add_simple_pole {f g : ℂ → ℂ} {z₀ c : ℂ} (hc : c ≠ 0)
    (hf : meromorphicOrderAt f z₀ = -1) (hg : AnalyticAt ℂ g z₀) :
    meromorphicOrderAt (c • (f + g)) z₀ = -1 := by
  have hm : MeromorphicAt f z₀ :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hf]; decide)
  have hne : meromorphicOrderAt f z₀ ≠ meromorphicOrderAt g z₀ := by
    rw [hf]
    exact (lt_of_lt_of_le (by decide : (-1 : WithTop ℤ) < 0) hg.meromorphicOrderAt_nonneg).ne
  rw [meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hc,
    meromorphicOrderAt_add_of_ne hm hg.meromorphicAt hne, hf]
  exact min_eq_left (le_trans (by decide : (-1 : WithTop ℤ) ≤ 0) hg.meromorphicOrderAt_nonneg)

/-- Corollary 2.10 (`sin_and_cos_prelim_1`): for $0 < \theta < 1$, $\cos_\theta$ is meromorphic
on $\mathbb{C}$. -/
theorem meromorphicOn_qCos_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    MeromorphicOn (qCos θ) univ := by
  rw [show qCos θ = fun z ↦ (2⁻¹ : ℂ) • (qExp θ (I * z) + qExp θ (-I * z)) from
    funext fun z ↦ by rw [qCos_def, smul_eq_mul, div_eq_inv_mul]]
  intro z _
  have hm := meromorphicOn_qExp_of_lt_one hθ0 hθ1
  exact (((hm (I * z) (mem_univ _)).comp_analyticAt
      (((differentiable_const I).mul differentiable_id).analyticAt z)).add
    ((hm (-I * z) (mem_univ _)).comp_analyticAt
      (((differentiable_const (-I)).mul differentiable_id).analyticAt z))).const_smul (2⁻¹ : ℂ)

/-- Corollary 2.10 (`sin_and_cos_prelim_1`): for $0 < \theta < 1$, $\sin_\theta$ is meromorphic
on $\mathbb{C}$. -/
theorem meromorphicOn_qSin_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    MeromorphicOn (qSin θ) univ := by
  rw [show qSin θ = fun z ↦ ((2 * I)⁻¹ : ℂ) • (qExp θ (I * z) - qExp θ (-I * z)) from
    funext fun z ↦ by rw [qSin_def, smul_eq_mul, div_eq_inv_mul]]
  intro z _
  have hm := meromorphicOn_qExp_of_lt_one hθ0 hθ1
  exact (((hm (I * z) (mem_univ _)).comp_analyticAt
      (((differentiable_const I).mul differentiable_id).analyticAt z)).sub
    ((hm (-I * z) (mem_univ _)).comp_analyticAt
      (((differentiable_const (-I)).mul differentiable_id).analyticAt z))).const_smul
    ((2 * I)⁻¹ : ℂ)

/-- For $0 < \theta < 1$, $\cos_\theta$ is analytic outside $Z_\theta$. -/
theorem analyticAt_qCos_of_notMem_qPoleSet {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : z ∉ qPoleSet θ) : AnalyticAt ℂ (qCos θ) z := by
  obtain ⟨h1, h2⟩ := (notMem_qPoleSet_iff_I_mul_not_pole z).mp hz
  rw [show qCos θ = fun w ↦ (qExp θ (I * w) + qExp θ (-I * w)) / 2 from funext (qCos_def θ)]
  exact (((analyticAt_qExp_of_lt_one hθ0 hθ1 h1).comp
      (((differentiable_const I).mul differentiable_id).analyticAt z)).add
    ((analyticAt_qExp_of_lt_one hθ0 hθ1 h2).comp
      (((differentiable_const (-I)).mul differentiable_id).analyticAt z))).div_const

/-- For $0 < \theta < 1$, $\sin_\theta$ is analytic outside $Z_\theta$. -/
theorem analyticAt_qSin_of_notMem_qPoleSet {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : z ∉ qPoleSet θ) : AnalyticAt ℂ (qSin θ) z := by
  obtain ⟨h1, h2⟩ := (notMem_qPoleSet_iff_I_mul_not_pole z).mp hz
  rw [show qSin θ = fun w ↦ (qExp θ (I * w) - qExp θ (-I * w)) / (2 * I) from funext (qSin_def θ)]
  exact (((analyticAt_qExp_of_lt_one hθ0 hθ1 h1).comp
      (((differentiable_const I).mul differentiable_id).analyticAt z)).sub
    ((analyticAt_qExp_of_lt_one hθ0 hθ1 h2).comp
      (((differentiable_const (-I)).mul differentiable_id).analyticAt z))).div_const

/-- For $0 < \theta < 1$, $\cos_\theta$ has a simple pole at $z_k^+$. -/
theorem meromorphicOrderAt_qCos_qPolePos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) :
    meromorphicOrderAt (qCos θ) (qPolePos θ k) = -1 := by
  rw [show qCos θ = (2⁻¹ : ℂ) • ((fun z ↦ qExp θ (-I * z)) + (fun z ↦ qExp θ (I * z))) from
    funext fun z ↦ by rw [Pi.smul_apply, Pi.add_apply, qCos_def, smul_eq_mul, div_eq_inv_mul,
      add_comm]]
  exact meromorphicOrderAt_smul_add_simple_pole (by norm_num)
    (meromorphicOrderAt_qExp_mul_at_pole (k := k) hθ0 hθ1 (neg_ne_zero.mpr Complex.I_ne_zero)
      (by rw [qPolePos_def]; ring_nf; rw [Complex.I_sq]; ring))
    (analyticAt_qExp_mul_at_neg_pole (k := k) hθ0 hθ1
      (by rw [qPolePos_def]; ring_nf; rw [Complex.I_sq]; ring))

/-- For $0 < \theta < 1$, $\cos_\theta$ has a simple pole at $z_k^-$. -/
theorem meromorphicOrderAt_qCos_qPoleNeg {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) :
    meromorphicOrderAt (qCos θ) (qPoleNeg θ k) = -1 := by
  rw [show qCos θ = (2⁻¹ : ℂ) • ((fun z ↦ qExp θ (I * z)) + (fun z ↦ qExp θ (-I * z))) from
    funext fun z ↦ by rw [Pi.smul_apply, Pi.add_apply, qCos_def, smul_eq_mul, div_eq_inv_mul]]
  exact meromorphicOrderAt_smul_add_simple_pole (by norm_num)
    (meromorphicOrderAt_qExp_mul_at_pole (k := k) hθ0 hθ1 Complex.I_ne_zero
      (by rw [qPoleNeg_def]; ring_nf; rw [Complex.I_sq]; ring))
    (analyticAt_qExp_mul_at_neg_pole (k := k) hθ0 hθ1
      (by rw [qPoleNeg_def]; ring_nf; rw [Complex.I_sq]; ring))

/-- For $0 < \theta < 1$, $\sin_\theta$ has a simple pole at $z_k^+$. -/
theorem meromorphicOrderAt_qSin_qPolePos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) :
    meromorphicOrderAt (qSin θ) (qPolePos θ k) = -1 := by
  rw [show qSin θ = ((2 * I)⁻¹ : ℂ) • (-(fun z ↦ qExp θ (-I * z)) + (fun z ↦ qExp θ (I * z))) from
    funext fun z ↦ by rw [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, qSin_def, smul_eq_mul,
      div_eq_inv_mul]; ring]
  exact meromorphicOrderAt_smul_add_simple_pole
    (inv_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero))
    (by
      rw [← meromorphicOrderAt_neg]
      exact meromorphicOrderAt_qExp_mul_at_pole (k := k) hθ0 hθ1 (neg_ne_zero.mpr Complex.I_ne_zero)
        (by rw [qPolePos_def]; ring_nf; rw [Complex.I_sq]; ring))
    (analyticAt_qExp_mul_at_neg_pole (k := k) hθ0 hθ1
      (by rw [qPolePos_def]; ring_nf; rw [Complex.I_sq]; ring))

/-- For $0 < \theta < 1$, $\sin_\theta$ has a simple pole at $z_k^-$. -/
theorem meromorphicOrderAt_qSin_qPoleNeg {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) :
    meromorphicOrderAt (qSin θ) (qPoleNeg θ k) = -1 := by
  rw [show qSin θ = ((2 * I)⁻¹ : ℂ) • ((fun z ↦ qExp θ (I * z)) + -(fun z ↦ qExp θ (-I * z))) from
    funext fun z ↦ by rw [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, qSin_def, smul_eq_mul,
      div_eq_inv_mul, sub_eq_add_neg]]
  exact meromorphicOrderAt_smul_add_simple_pole
    (inv_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero))
    (meromorphicOrderAt_qExp_mul_at_pole (k := k) hθ0 hθ1 Complex.I_ne_zero
      (by rw [qPoleNeg_def]; ring_nf; rw [Complex.I_sq]; ring))
    (analyticAt_qExp_mul_at_neg_pole (k := k) hθ0 hθ1
      (by rw [qPoleNeg_def]; ring_nf; rw [Complex.I_sq]; ring)).neg

private lemma meromorphicOrderAt_lt_zero_iff_qPoleSet {f : ℂ → ℂ} {θ : ℝ}
    (han : ∀ {z : ℂ}, z ∉ qPoleSet θ → AnalyticAt ℂ f z)
    (hpos : ∀ k : ℕ, meromorphicOrderAt f (qPolePos θ k) = -1)
    (hneg : ∀ k : ℕ, meromorphicOrderAt f (qPoleNeg θ k) = -1) (z : ℂ) :
    meromorphicOrderAt f z < 0 ↔ z ∈ qPoleSet θ := by
  refine ⟨fun hlt ↦ by_contra fun hnot ↦
      absurd hlt (not_lt_of_ge (han hnot).meromorphicOrderAt_nonneg), ?_⟩
  rw [mem_qPoleSet_iff]
  rintro ⟨k, rfl | rfl⟩
  · rw [hpos k]; decide
  · rw [hneg k]; decide

/-- Characterization of the poles of $\cos_\theta$ for $0 < \theta < 1$: $\cos_\theta$ has a
negative meromorphic order at $z$ if and only if $z \in Z_\theta$. -/
theorem meromorphicOrderAt_qCos_lt_zero_iff {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (z : ℂ) :
    meromorphicOrderAt (qCos θ) z < 0 ↔ z ∈ qPoleSet θ :=
  meromorphicOrderAt_lt_zero_iff_qPoleSet (analyticAt_qCos_of_notMem_qPoleSet hθ0 hθ1)
    (meromorphicOrderAt_qCos_qPolePos hθ0 hθ1) (meromorphicOrderAt_qCos_qPoleNeg hθ0 hθ1) z

/-- Characterization of the poles of $\sin_\theta$ for $0 < \theta < 1$: $\sin_\theta$ has a
negative meromorphic order at $z$ if and only if $z \in Z_\theta$. -/
theorem meromorphicOrderAt_qSin_lt_zero_iff {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (z : ℂ) :
    meromorphicOrderAt (qSin θ) z < 0 ↔ z ∈ qPoleSet θ :=
  meromorphicOrderAt_lt_zero_iff_qPoleSet (analyticAt_qSin_of_notMem_qPoleSet hθ0 hθ1)
    (meromorphicOrderAt_qSin_qPolePos hθ0 hθ1) (meromorphicOrderAt_qSin_qPoleNeg hθ0 hθ1) z

/-- Corollary 2.11 (`sin_and_cos_prelim_2`): for $\theta \ge 1$, $\cos_\theta$ is entire. -/
theorem differentiable_qCos_of_one_le {θ : ℝ} (hθ : 1 ≤ θ) : Differentiable ℂ (qCos θ) := by
  rw [show qCos θ = fun z ↦ (qExp θ (I * z) + qExp θ (-I * z)) / 2 from funext (qCos_def θ)]
  have hd := differentiable_qExp_of_one_le hθ
  exact ((hd.comp (differentiable_id.const_mul I)).add
    (hd.comp (differentiable_id.const_mul (-I)))).div_const 2

/-- Corollary 2.11 (`sin_and_cos_prelim_2`): for $\theta \ge 1$, $\sin_\theta$ is entire. -/
theorem differentiable_qSin_of_one_le {θ : ℝ} (hθ : 1 ≤ θ) : Differentiable ℂ (qSin θ) := by
  rw [show qSin θ = fun z ↦ (qExp θ (I * z) - qExp θ (-I * z)) / (2 * I) from funext (qSin_def θ)]
  have hd := differentiable_qExp_of_one_le hθ
  exact ((hd.comp (differentiable_id.const_mul I)).sub
    (hd.comp (differentiable_id.const_mul (-I)))).div_const (2 * I)

/-- Pythagorean-type product identity $\cos_\theta(z)^2 + \sin_\theta(z)^2 =
e_\theta(iz) e_\theta(-iz)$. -/
lemma qCos_sq_add_qSin_sq (θ : ℝ) (z : ℂ) :
    qCos θ z ^ 2 + qSin θ z ^ 2 = qExp θ (I * z) * qExp θ (-I * z) := by
  rw [qCos_def, qSin_def]; field_simp [Complex.I_ne_zero]
  rw [show (I : ℂ) ^ 2 = -1 from Complex.I_sq]; ring

/-- Corollary 2.12 (`sin_and_cos_prelim_3`): for $\theta > 0$, $\cos_\theta$ and $\sin_\theta$
have no common zeros on $\mathbb{C}$. -/
theorem qCos_ne_zero_or_qSin_ne_zero {θ : ℝ} (hθ : 0 < θ) (z : ℂ) :
    qCos θ z ≠ 0 ∨ qSin θ z ≠ 0 := by
  by_contra h; push Not at h
  have h1 : qExp θ (I * z) = 0 := by rw [qExp_I_mul, h.1, h.2, mul_zero, add_zero]
  have h2 : qExp θ (-I * z) = 0 := by rw [qExp_neg_I_mul, h.1, h.2, mul_zero, sub_zero]
  have hsum : (I * z).re + (-I * z).re = 0 := by
    rw [← Complex.add_re, show I * z + -I * z = 0 by ring, Complex.zero_re]
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · have hz1 : ¬ (∀ n : ℕ, I * z ≠ ((1 - (θ : ℂ)) * (θ : ℂ) ^ n)⁻¹) := fun hn ↦
      qExp_ne_zero_of_lt_one hθ hlt hn h1
    have hz2 : ¬ (∀ n : ℕ, -I * z ≠ ((1 - (θ : ℂ)) * (θ : ℂ) ^ n)⁻¹) := fun hn ↦
      qExp_ne_zero_of_lt_one hθ hlt hn h2
    push Not at hz1 hz2; obtain ⟨n1, hn1⟩ := hz1; obtain ⟨n2, hn2⟩ := hz2
    have hre1 := qPole_of_lt_one_re_pos hθ hlt n1; rw [← hn1] at hre1
    have hre2 := qPole_of_lt_one_re_pos hθ hlt n2; rw [← hn2] at hre2; linarith
  · rw [qExp_one] at h1; exact Complex.exp_ne_zero _ h1
  · rw [qExp_eq_zero_iff_of_gt_one hgt] at h1 h2; obtain ⟨n1, hn1⟩ := h1; obtain ⟨n2, hn2⟩ := h2
    have hre1 := qZero_of_gt_one_re_neg hgt n1; rw [← hn1] at hre1
    have hre2 := qZero_of_gt_one_re_neg hgt n2; rw [← hn2] at hre2; linarith

lemma qCos_sq_add_qSin_sq_ne_zero_of_real {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    qCos θ (x : ℂ) ^ 2 + qSin θ (x : ℂ) ^ 2 ≠ 0 := by
  rw [qCos_sq_add_qSin_sq]
  exact mul_ne_zero (qExp_I_mul_ofReal_ne_zero hθ x) (qExp_neg_I_mul_ofReal_ne_zero hθ x)

lemma qCos_sq_add_qSin_sq_ne_zero_of_notMem_qPoleSet {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {z : ℂ} (hz : z ∉ qPoleSet θ) :
    qCos θ z ^ 2 + qSin θ z ^ 2 ≠ 0 := by
  obtain ⟨h1, h2⟩ := (notMem_qPoleSet_iff_I_mul_not_pole z).mp hz
  rw [qCos_sq_add_qSin_sq]
  exact mul_ne_zero (qExp_ne_zero_of_lt_one hθ0 hθ1 h1) (qExp_ne_zero_of_lt_one hθ0 hθ1 h2)

/-! ### Polar representation of $e_\theta(ix)$, `[AR]` Lemma 12, and Corollary 2.13 -/

/-- The polar phase $\vartheta_\theta(x)$ of $e_\theta(ix)$ on the real axis:
- for $0 < \theta < 1$: $\sum_{k=0}^\infty \arctan(x(1-\theta)\theta^k)$;
- for $\theta > 1$:
  $\sum_{k=0}^\infty \arctan(x(1-\theta^{-1})\theta^{-k}) = \vartheta_{\theta^{-1}}(x)$;
- for $\theta = 1$ (and default $\theta \le 0$): $x$. -/
noncomputable def qPhase (θ x : ℝ) : ℝ :=
  if 0 < θ ∧ θ < 1 then ∑' k : ℕ, Real.arctan (x * (1 - θ) * θ ^ k)
  else if 1 < θ then ∑' k : ℕ, Real.arctan (x * (1 - θ⁻¹) * θ⁻¹ ^ k)
  else x

lemma qPhase_def (θ x : ℝ) :
    qPhase θ x =
      if 0 < θ ∧ θ < 1 then ∑' k : ℕ, Real.arctan (x * (1 - θ) * θ ^ k)
      else if 1 < θ then ∑' k : ℕ, Real.arctan (x * (1 - θ⁻¹) * θ⁻¹ ^ k)
      else x := by
  unfold qPhase; rfl

lemma qPhase_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (x : ℝ) :
    qPhase θ x = ∑' k : ℕ, Real.arctan (x * (1 - θ) * θ ^ k) := by
  rw [qPhase_def]; split_ifs with h <;> first | rfl | exact absurd ⟨hθ0, hθ1⟩ h

@[simp]
lemma qPhase_one (x : ℝ) : qPhase 1 x = x := by
  rw [qPhase_def]; split_ifs with h1
  · linarith [h1.2]
  · linarith
  · rfl

lemma qPhase_of_gt_one {θ : ℝ} (hθ : 1 < θ) (x : ℝ) :
    qPhase θ x = ∑' k : ℕ, Real.arctan (x * (1 - θ⁻¹) * θ⁻¹ ^ k) := by
  rw [qPhase_def]; split_ifs with h
  · exact absurd h.2 (lt_asymm hθ)
  · rfl

lemma qPhase_inv {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : qPhase θ⁻¹ x = qPhase θ x := by
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · rw [qPhase_of_gt_one (one_lt_inv₀ hθ |>.mpr hlt), qPhase_of_lt_one hθ hlt, inv_inv]
  · simp
  · rw [qPhase_of_lt_one (inv_pos.mpr hθ) (inv_lt_one_of_one_lt₀ hgt), qPhase_of_gt_one hgt]

private lemma summable_arctan_mul_pow {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (x : ℝ) :
    Summable fun k : ℕ ↦ Real.arctan (x * (1 - θ) * θ ^ k) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hθ0.le hθ1).mul_left |x * (1 - θ)|) fun k ↦ ?_
  rw [Real.norm_eq_abs]
  calc
    |Real.arctan (x * (1 - θ) * θ ^ k)| ≤ |x * (1 - θ) * θ ^ k| := Real.abs_arctan_le_abs
    _ = |x * (1 - θ)| * θ ^ k := by rw [abs_mul, abs_of_nonneg (pow_nonneg hθ0.le k)]

@[simp]
lemma qPhase_zero (θ : ℝ) : qPhase θ 0 = 0 := by rw [qPhase_def]; split_ifs <;> simp

@[simp]
lemma qPhase_neg (θ x : ℝ) : qPhase θ (-x) = -qPhase θ x := by
  rw [qPhase_def, qPhase_def]; split_ifs <;> simp only [neg_mul, Real.arctan_neg, tsum_neg]

private lemma strictMono_tsum_arctan {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    StrictMono fun x : ℝ ↦ ∑' k : ℕ, Real.arctan (x * (1 - θ) * θ ^ k) := fun x y hxy ↦ by
  dsimp only
  refine Summable.tsum_lt_tsum (fun k ↦ Real.arctan_mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hxy.le (sub_pos.mpr hθ1).le) (pow_nonneg hθ0.le k)))
    (Real.arctan_strictMono (show x * (1 - θ) * θ ^ 0 < y * (1 - θ) * θ ^ 0 by
      simpa using mul_lt_mul_of_pos_right hxy (sub_pos.mpr hθ1)))
    (summable_arctan_mul_pow hθ0 hθ1 x) (summable_arctan_mul_pow hθ0 hθ1 y)

private lemma continuous_tsum_arctan {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Continuous fun x : ℝ ↦ ∑' k : ℕ, Real.arctan (x * (1 - θ) * θ ^ k) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  let R : ℝ := |x₀| + 1
  have hmem : Set.Ioo (-R) R ∈ 𝓝 x₀ :=
    IsOpen.mem_nhds isOpen_Ioo ⟨by linarith [neg_abs_le x₀], by linarith [le_abs_self x₀]⟩
  have hcontOn : ContinuousOn (fun x : ℝ ↦ ∑' k : ℕ, Real.arctan (x * (1 - θ) * θ ^ k))
      (Set.Icc (-R) R) := by
    refine continuousOn_tsum (fun k ↦ (Real.continuous_arctan.comp
      ((continuous_id.mul_const (1 - θ)).mul_const (θ ^ k))).continuousOn)
      ((summable_geometric_of_lt_one hθ0.le hθ1).mul_left (R * (1 - θ))) fun k x hx ↦ ?_
    rw [Real.norm_eq_abs]
    calc
      |Real.arctan (x * (1 - θ) * θ ^ k)| ≤ |x * (1 - θ) * θ ^ k| := Real.abs_arctan_le_abs
      _ = |x| * (1 - θ) * θ ^ k := by
        rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hθ1), abs_of_pos (pow_pos hθ0 k)]
      _ ≤ R * (1 - θ) * θ ^ k := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (abs_le.mpr hx) (sub_pos.mpr hθ1).le) (pow_nonneg hθ0.le k)
  exact (hcontOn.mono Ioo_subset_Icc_self).continuousAt hmem

private lemma tendsto_tsum_arctan_atTop {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, Real.arctan (x * (1 - θ) * θ ^ k)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt (M / (Real.pi / 4))
  have hMN : M < (N : ℝ) * (Real.pi / 4) := (div_lt_iff₀ (by positivity)).mp hN
  have htend_term : ∀ k : ℕ,
      Tendsto (fun x : ℝ ↦ Real.arctan (x * (1 - θ) * θ ^ k)) atTop (𝓝 (Real.pi / 2)) := by
    intro k
    have hc : 0 < (1 - θ) * θ ^ k := mul_pos (sub_pos.mpr hθ1) (pow_pos hθ0 k)
    have hmul : Tendsto (fun x : ℝ ↦ x * (1 - θ) * θ ^ k) atTop atTop :=
      (Tendsto.atTop_mul_const hc (tendsto_id : Tendsto id atTop atTop)).congr fun x ↦ by
        simp [mul_assoc]
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hmul
  have htend_fin : ∀ m : ℕ, Tendsto
      (fun x : ℝ ↦ ∑ k ∈ Finset.range m, Real.arctan (x * (1 - θ) * θ ^ k))
      atTop (𝓝 ((m : ℝ) * (Real.pi / 2))) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Finset.sum_range_succ, Nat.cast_succ]
      simpa [add_mul] using ih.add (htend_term m)
  have hM_lt : M < (N : ℝ) * (Real.pi / 2) :=
    hMN.trans_le (mul_le_mul_of_nonneg_left (by linarith [Real.pi_pos]) (Nat.cast_nonneg N))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((htend_fin N).eventually (lt_mem_nhds hM_lt))
  refine ⟨max X₀ 0, fun x hx ↦ ?_⟩
  have hnonneg : ∀ k : ℕ, 0 ≤ Real.arctan (x * (1 - θ) * θ ^ k) := fun k ↦
    Real.arctan_nonneg.mpr (mul_nonneg (mul_nonneg ((le_max_right X₀ 0).trans hx)
      (sub_pos.mpr hθ1).le) (pow_nonneg hθ0.le k))
  exact (hX₀ x ((le_max_left X₀ 0).trans hx)).le.trans
    ((summable_arctan_mul_pow hθ0 hθ1 x).sum_le_tsum (Finset.range N) fun k _ ↦ hnonneg k)

private lemma qPhase_prop_of_tsum {P : (ℝ → ℝ) → Prop}
    (htsum : ∀ {θ : ℝ}, 0 < θ → θ < 1 → P fun x ↦ ∑' k : ℕ, Real.arctan (x * (1 - θ) * θ ^ k))
    (hid : P id) (θ : ℝ) : P (qPhase θ) := by
  by_cases h1 : 0 < θ ∧ θ < 1
  · simpa only [show qPhase θ = _ from funext (qPhase_of_lt_one h1.1 h1.2)] using htsum h1.1 h1.2
  · by_cases h2 : 1 < θ
    · simpa only [show qPhase θ = _ from funext (qPhase_of_gt_one h2)] using
        htsum (inv_pos.mpr (zero_lt_one.trans h2)) (inv_lt_one_of_one_lt₀ h2)
    · simpa only [show qPhase θ = id from funext fun x ↦ by rw [qPhase_def]; split_ifs; rfl]
        using hid

lemma strictMono_qPhase (θ : ℝ) : StrictMono (qPhase θ) :=
  qPhase_prop_of_tsum (fun h0 h1 ↦ strictMono_tsum_arctan h0 h1) strictMono_id θ

lemma continuous_qPhase (θ : ℝ) : Continuous (qPhase θ) :=
  qPhase_prop_of_tsum (fun h0 h1 ↦ continuous_tsum_arctan h0 h1) continuous_id θ

lemma tendsto_qPhase_atTop (θ : ℝ) : Tendsto (qPhase θ) atTop atTop :=
  qPhase_prop_of_tsum (P := fun f ↦ Tendsto f atTop atTop)
    (fun h0 h1 ↦ tendsto_tsum_arctan_atTop h0 h1) tendsto_id θ

lemma tendsto_qPhase_atBot (θ : ℝ) : Tendsto (qPhase θ) atBot atBot := by
  rw [show qPhase θ = fun x ↦ -qPhase θ (-x) from funext fun x ↦ by rw [qPhase_neg, neg_neg]]
  exact tendsto_neg_atTop_atBot.comp ((tendsto_qPhase_atTop θ).comp tendsto_neg_atBot_atTop)

lemma surjective_qPhase (θ : ℝ) : Function.Surjective (qPhase θ) := fun y ↦ by
  obtain ⟨b, hb⟩ := eventually_atTop.mp ((tendsto_qPhase_atTop θ).eventually_ge_atTop y)
  obtain ⟨a, ha⟩ := eventually_atBot.mp ((tendsto_qPhase_atBot θ).eventually_le_atBot y)
  exact mem_range_of_exists_le_of_exists_ge (continuous_qPhase θ) ⟨a, ha a le_rfl⟩ ⟨b, hb b le_rfl⟩

lemma bijective_qPhase (θ : ℝ) : Function.Bijective (qPhase θ) :=
  ⟨(strictMono_qPhase θ).injective, surjective_qPhase θ⟩

private noncomputable def qPhaseOrderIso (θ : ℝ) : ℝ ≃o ℝ where
  toEquiv := Equiv.ofBijective (qPhase θ) (bijective_qPhase θ)
  map_rel_iff' := (strictMono_qPhase θ).le_iff_le

private lemma qPhaseOrderIso_symm_eq_invFun (θ y : ℝ) :
    (qPhaseOrderIso θ).symm y = Function.invFun (qPhase θ) y := by
  apply (strictMono_qPhase θ).injective
  have h1 : qPhase θ ((qPhaseOrderIso θ).symm y) = y := (qPhaseOrderIso θ).apply_symm_apply y
  rw [h1, Function.invFun_eq (surjective_qPhase θ y)]

private lemma inv_one_sub_I_mul_ofReal_polar (y : ℝ) :
    (1 - I * (y : ℂ))⁻¹ =
      ((‖(1 - I * (y : ℂ))⁻¹‖ : ℝ) : ℂ) * Complex.exp (I * (Real.arctan y : ℂ)) := by
  have hs : 0 < 1 + y ^ 2 := by positivity
  have hnorm : ‖1 - I * (y : ℂ)‖ = √(1 + y ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    exact congrArg Real.sqrt (by simp; ring)
  have hexp : Complex.exp (I * (Real.arctan y : ℂ)) =
      (((√(1 + y ^ 2))⁻¹ : ℝ) : ℂ) * (1 + I * (y : ℂ)) := by
    rw [mul_comm I _, Complex.exp_ofReal_mul_I, Real.cos_arctan, Real.sin_arctan]; push_cast; ring
  have hsqC : (√(1 + y ^ 2) : ℂ) ^ 2 = 1 + (y : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hs.le]; push_cast; rfl
  rw [norm_inv, hnorm, hexp, Complex.ofReal_inv]
  apply inv_eq_of_mul_eq_one_right
  calc
    (1 - I * (y : ℂ)) * ((√(1 + y ^ 2) : ℂ)⁻¹ * ((√(1 + y ^ 2) : ℂ)⁻¹ * (1 + I * (y : ℂ))))
      = ((1 - I * (y : ℂ)) * (1 + I * (y : ℂ))) * ((√(1 + y ^ 2) : ℂ) ^ 2)⁻¹ := by ring
    _ = (√(1 + y ^ 2) : ℂ) ^ 2 * ((√(1 + y ^ 2) : ℂ) ^ 2)⁻¹ := by
      rw [show (1 - I * (y : ℂ)) * (1 + I * (y : ℂ)) = 1 + (y : ℂ) ^ 2 by
        linear_combination -(y : ℂ) ^ 2 * Complex.I_sq, hsqC]
    _ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 (by exact_mod_cast (Real.sqrt_pos.mpr hs).ne'))

private lemma hasProd_qExp_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {z : ℂ}
    (hz : ∀ n : ℕ, z ≠ ((1 - (θ : ℂ)) * (θ : ℂ) ^ n)⁻¹) :
    HasProd (fun n : ℕ ↦ (1 - z * (1 - (θ : ℂ)) * (θ : ℂ) ^ n)⁻¹) (qExp θ z) := by
  have hq := norm_lt_one_of_pos_of_lt_one hθ0 hθ1
  have hne : TauCeti.qPochhammerInf (z * (1 - (θ : ℂ))) (θ : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq fun n heq ↦
      hz n (by rw [mul_assoc] at heq; exact eq_inv_of_mul_eq_one_left heq)
  have hmt : Multipliable fun n : ℕ ↦ 1 - z * (1 - (θ : ℂ)) * (θ : ℂ) ^ (n + 1) :=
    multipliable_one_sub_of_summable (by
      simpa only [norm_mul, norm_pow, pow_succ] using
        ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_right ‖(θ : ℂ)‖).mul_left
          ‖z * (1 - (θ : ℂ))‖)
  have hm : Multipliable fun n : ℕ ↦ 1 - z * (1 - (θ : ℂ)) * (θ : ℂ) ^ n :=
    multipliable_one_sub_of_summable (by
      simpa only [norm_mul, norm_pow] using
        (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left ‖z * (1 - (θ : ℂ))‖)
  have hpeq : TauCeti.qPochhammerInf (z * (1 - (θ : ℂ))) (θ : ℂ) =
      ∏' n : ℕ, (1 - z * (1 - (θ : ℂ)) * (θ : ℂ) ^ n) := by
    rw [tprod_eq_zero_mul' (f := fun n ↦ 1 - z * (1 - (θ : ℂ)) * (θ : ℂ) ^ n) hmt,
      pow_zero, mul_one, TauCeti.qPochhammerInf_def]
    congr 1; exact tprod_congr fun n ↦ by ring
  have hprod : HasProd (fun n : ℕ ↦ 1 - z * (1 - (θ : ℂ)) * (θ : ℂ) ^ n)
      (TauCeti.qPochhammerInf (z * (1 - (θ : ℂ))) (θ : ℂ)) := hpeq ▸ hm.hasProd
  rw [qExp_of_lt_one hθ1]; rw [HasProd] at hprod ⊢
  simpa only [Finset.prod_inv_distrib] using hprod.inv₀ hne

private lemma qExp_I_mul_ofReal_polar_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (x : ℝ) :
    qExp θ (I * (x : ℂ)) =
      ((‖qExp θ (I * (x : ℂ))‖ : ℝ) : ℂ) * Complex.exp (I * (qPhase θ x : ℂ)) := by
  let f : ℕ → ℂ := fun k ↦ (1 - (I * (x : ℂ)) * (1 - (θ : ℂ)) * (θ : ℂ) ^ k)⁻¹
  have hf : HasProd f (qExp θ (I * (x : ℂ))) :=
    hasProd_qExp_of_lt_one hθ0 hθ1 (not_qPole_of_re_le_zero hθ0 hθ1 (by simp))
  have hnorm_prod :
      HasProd (fun k : ℕ ↦ ((‖f k‖ : ℝ) : ℂ)) ((‖qExp θ (I * (x : ℂ))‖ : ℝ) : ℂ) := by
    simpa only [HasProd, Function.comp_def, Complex.ofReal_prod] using
      (Complex.continuous_ofReal.tendsto _).comp hf.norm
  let α : ℕ → ℝ := fun k ↦ Real.arctan (x * (1 - θ) * θ ^ k)
  have hsum_α : HasSum (fun k : ℕ ↦ I * (α k : ℂ)) (I * (qPhase θ x : ℂ)) :=
    (Complex.hasSum_ofReal.mpr (by rw [qPhase_of_lt_one hθ0 hθ1]; exact
      (summable_arctan_mul_pow hθ0 hθ1 x).hasSum)).const_smul I
  have hexp_prod : HasProd (fun k : ℕ ↦ Complex.exp (I * (α k : ℂ)))
      (Complex.exp (I * (qPhase θ x : ℂ))) := by
    simpa only [HasProd, Function.comp_def, Complex.exp_sum] using
      (Complex.continuous_exp.tendsto _).comp hsum_α
  have hterm : ∀ k : ℕ, ((‖f k‖ : ℝ) : ℂ) * Complex.exp (I * (α k : ℂ)) = f k := fun k ↦ by
    rw [show f k = (1 - I * ((x * (1 - θ) * θ ^ k : ℝ) : ℂ))⁻¹ by
      dsimp only [f]; push_cast; ring_nf]
    exact (inv_one_sub_I_mul_ofReal_polar (x * (1 - θ) * θ ^ k)).symm
  exact hf.unique (by simpa only [hterm] using hnorm_prod.mul hexp_prod)

/-- Polar representation of $e_\theta(ix)$ on the real axis for all $\theta > 0$:
$e_\theta(ix) = |e_\theta(ix)| \exp(i \vartheta_\theta(x))$. -/
theorem qExp_I_mul_ofReal_polar {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    qExp θ (I * (x : ℂ)) =
      ((‖qExp θ (I * (x : ℂ))‖ : ℝ) : ℂ) * Complex.exp (I * (qPhase θ x : ℂ)) := by
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · exact qExp_I_mul_ofReal_polar_of_lt_one hθ hlt x
  · have hnorm : ‖qExp 1 (I * (x : ℂ))‖ = 1 := by rw [qExp_one, Complex.norm_exp]; simp
    rw [hnorm, qPhase_one, qExp_one, Complex.ofReal_one, one_mul]
  · have hpol := qExp_I_mul_ofReal_polar_of_lt_one
      (inv_pos.mpr hθ) (inv_lt_one_of_one_lt₀ hgt) (-x)
    rw [show I * ((-x : ℝ) : ℂ) = -(I * (x : ℂ)) by push_cast; ring] at hpol
    rw [qExp_eq_inv_qExp_inv hθ _, norm_inv, Complex.ofReal_inv]
    conv_lhs => rw [hpol]
    rw [mul_inv, ← Complex.exp_neg, qPhase_neg, qPhase_inv hθ]
    congr 2; push_cast; ring

/-- Polar formula for $\cos_\theta(x)$ on the real axis ($\theta > 0$):
$\mathrm{Re}(\cos_\theta(x)) = |e_\theta(ix)| \cos(\vartheta_\theta(x))$. -/
theorem qCos_ofReal_re_eq_norm_mul_cos {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    (qCos θ (x : ℂ)).re = ‖qExp θ (I * (x : ℂ))‖ * Real.cos (qPhase θ x) := by
  have hre1 : (qExp θ (I * (x : ℂ))).re = (qCos θ (x : ℂ)).re := by
    rw [qExp_I_mul, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      qSin_real_im_zero hθ x]; ring
  have h2 := congr_arg Complex.re (qExp_I_mul_ofReal_polar hθ x)
  rwa [hre1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_comm I (qPhase θ x : ℂ), Complex.exp_ofReal_mul_I_re] at h2

/-- Polar formula for $\sin_\theta(x)$ on the real axis ($\theta > 0$):
$\mathrm{Re}(\sin_\theta(x)) = |e_\theta(ix)| \sin(\vartheta_\theta(x))$. -/
theorem qSin_ofReal_re_eq_norm_mul_sin {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    (qSin θ (x : ℂ)).re = ‖qExp θ (I * (x : ℂ))‖ * Real.sin (qPhase θ x) := by
  have him1 : (qExp θ (I * (x : ℂ))).im = (qSin θ (x : ℂ)).re := by
    rw [qExp_I_mul, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      qCos_real_im_zero hθ x]; ring
  have h2 := congr_arg Complex.im (qExp_I_mul_ofReal_polar hθ x)
  rwa [him1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    mul_comm I (qPhase θ x : ℂ), Complex.exp_ofReal_mul_I_im] at h2

/-- The smallest positive real zero $z_c(\theta)$ of $\cos_\theta$, defined as the unique
solution to $\vartheta_\theta(z_c(\theta)) = \pi / 2$. -/
noncomputable def qCosFirstZero (θ : ℝ) : ℝ := Function.invFun (qPhase θ) (Real.pi / 2)

lemma qCosFirstZero_def (θ : ℝ) :
    qCosFirstZero θ = Function.invFun (qPhase θ) (Real.pi / 2) := by
  unfold qCosFirstZero; rfl

lemma qPhase_qCosFirstZero (θ : ℝ) : qPhase θ (qCosFirstZero θ) = Real.pi / 2 :=
  Function.invFun_eq (surjective_qPhase θ (Real.pi / 2))

@[simp]
lemma qCosFirstZero_one : qCosFirstZero 1 = Real.pi / 2 := by
  have h := qPhase_qCosFirstZero 1; rwa [qPhase_one] at h

lemma qCosFirstZero_inv {θ : ℝ} (hθ : 0 < θ) : qCosFirstZero θ⁻¹ = qCosFirstZero θ := by
  apply (strictMono_qPhase θ).injective
  rw [qPhase_qCosFirstZero, ← qPhase_inv hθ, qPhase_qCosFirstZero]

lemma qCosFirstZero_pos (θ : ℝ) : 0 < qCosFirstZero θ := by
  rw [← (strictMono_qPhase θ).lt_iff_lt, qPhase_zero, qPhase_qCosFirstZero]
  exact Real.pi_div_two_pos

private lemma qPhase_mem_Ioo_of_mem_Ico {θ x : ℝ} (hx : x ∈ Set.Ico 0 (qCosFirstZero θ)) :
    qPhase θ x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨by have h0 : 0 ≤ qPhase θ x := by
        simpa only [qPhase_zero] using (strictMono_qPhase θ).monotone hx.1
      linarith [Real.pi_pos],
    by simpa only [qPhase_qCosFirstZero] using (strictMono_qPhase θ) hx.2⟩

lemma qCos_qCosFirstZero {θ : ℝ} (hθ : 0 < θ) : qCos θ (qCosFirstZero θ : ℂ) = 0 := by
  apply Complex.ext
  · rw [qCos_ofReal_re_eq_norm_mul_cos hθ, qPhase_qCosFirstZero, Real.cos_pi_div_two, mul_zero,
      Complex.zero_re]
  · rw [qCos_real_im_zero hθ, Complex.zero_im]

lemma qCos_ofReal_re_pos_of_mem_Ico {θ : ℝ} (hθ : 0 < θ) {x : ℝ}
    (hx : x ∈ Set.Ico 0 (qCosFirstZero θ)) : 0 < (qCos θ (x : ℂ)).re := by
  rw [qCos_ofReal_re_eq_norm_mul_cos hθ]
  exact mul_pos (norm_pos_iff.mpr (qExp_I_mul_ofReal_ne_zero hθ x))
    (Real.cos_pos_of_mem_Ioo (qPhase_mem_Ioo_of_mem_Ico hx))

lemma qCos_ofReal_ne_zero_of_mem_Ico {θ : ℝ} (hθ : 0 < θ) {x : ℝ}
    (hx : x ∈ Set.Ico 0 (qCosFirstZero θ)) : qCos θ (x : ℂ) ≠ 0 := fun h0 ↦
  absurd (Complex.zero_re ▸ congr_arg Complex.re h0) (qCos_ofReal_re_pos_of_mem_Ico hθ hx).ne'

lemma qCosFirstZero_le_of_pos_of_qCos_eq_zero {θ : ℝ} (hθ : 0 < θ) {x : ℝ} (hx0 : 0 < x)
    (hx : qCos θ (x : ℂ) = 0) : qCosFirstZero θ ≤ x := by
  by_contra hlt; push Not at hlt
  exact qCos_ofReal_ne_zero_of_mem_Ico hθ ⟨hx0.le, hlt⟩ hx

lemma qCosFirstZero_eq_sInf {θ : ℝ} (hθ : 0 < θ) :
    qCosFirstZero θ = sInf {x : ℝ | 0 < x ∧ qCos θ (x : ℂ) = 0} :=
  le_antisymm
    (le_csInf ⟨qCosFirstZero θ, qCosFirstZero_pos θ, qCos_qCosFirstZero hθ⟩
      fun _ ⟨hx0, hx⟩ ↦ qCosFirstZero_le_of_pos_of_qCos_eq_zero hθ hx0 hx)
    (csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨qCosFirstZero_pos θ, qCos_qCosFirstZero hθ⟩)

lemma qSin_ofReal_re_pos_of_mem_Ioo {θ : ℝ} (hθ : 0 < θ) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (qCosFirstZero θ)) : 0 < (qSin θ (x : ℂ)).re := by
  rw [qSin_ofReal_re_eq_norm_mul_sin hθ]
  refine mul_pos (norm_pos_iff.mpr (qExp_I_mul_ofReal_ne_zero hθ x))
    (Real.sin_pos_of_pos_of_lt_pi
      (by simpa only [qPhase_zero] using (strictMono_qPhase θ) hx.1) ?_)
  have hlt := (qPhase_mem_Ioo_of_mem_Ico ⟨hx.1.le, hx.2⟩).2; linarith [Real.pi_pos]

lemma qSin_ofReal_re_nonneg_of_mem_Ico {θ : ℝ} (hθ : 0 < θ) {x : ℝ}
    (hx : x ∈ Set.Ico 0 (qCosFirstZero θ)) : 0 ≤ (qSin θ (x : ℂ)).re := by
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · simp
  · exact (qSin_ofReal_re_pos_of_mem_Ioo hθ ⟨hpos, hx.2⟩).le

lemma qSin_qCosFirstZero_re_pos {θ : ℝ} (hθ : 0 < θ) :
    0 < (qSin θ (qCosFirstZero θ : ℂ)).re := by
  rw [qSin_ofReal_re_eq_norm_mul_sin hθ, qPhase_qCosFirstZero, Real.sin_pi_div_two, mul_one]
  exact norm_pos_iff.mpr (qExp_I_mul_ofReal_ne_zero hθ _)

/-- The real $q$-tangent function $\tan_\theta(x) = \sin_\theta(x) / \cos_\theta(x)$ on
$\mathbb{R}$. -/
noncomputable def qTan (θ x : ℝ) : ℝ := (qSin θ (x : ℂ)).re / (qCos θ (x : ℂ)).re

lemma qTan_def (θ x : ℝ) : qTan θ x = (qSin θ (x : ℂ)).re / (qCos θ (x : ℂ)).re := by
  unfold qTan; rfl

@[simp]
lemma qTan_zero (θ : ℝ) : qTan θ 0 = 0 := by
  rw [qTan_def, Complex.ofReal_zero, qSin_zero, Complex.zero_re, zero_div]

@[simp]
lemma qTan_one (x : ℝ) : qTan 1 x = Real.tan x := by
  rw [qTan_def, qSin_one, qCos_one, Complex.sin_ofReal_re, Complex.cos_ofReal_re,
    Real.tan_eq_sin_div_cos]

lemma qTan_eq_tan_qPhase {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : qTan θ x = Real.tan (qPhase θ x) := by
  rw [qTan_def, qSin_ofReal_re_eq_norm_mul_sin hθ, qCos_ofReal_re_eq_norm_mul_cos hθ,
    mul_div_mul_left _ _ (norm_pos_iff.mpr (qExp_I_mul_ofReal_ne_zero hθ x)).ne',
    Real.tan_eq_sin_div_cos]

lemma qTan_inv {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : qTan θ⁻¹ x = qTan θ x := by
  rw [qTan_eq_tan_qPhase (inv_pos.mpr hθ), qTan_eq_tan_qPhase hθ, qPhase_inv hθ]

@[simp]
lemma qTan_neg {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : qTan θ (-x) = -qTan θ x := by
  rw [qTan_eq_tan_qPhase hθ, qPhase_neg, Real.tan_neg, qTan_eq_tan_qPhase hθ]

lemma continuousOn_qTan {θ : ℝ} (hθ : 0 < θ) :
    ContinuousOn (qTan θ) (Set.Ico 0 (qCosFirstZero θ)) := by
  refine ContinuousOn.congr (fun x hx ↦ ?_) fun x _ ↦ qTan_eq_tan_qPhase hθ x
  have hcos : Real.cos (qPhase θ x) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (qPhase_mem_Ioo_of_mem_Ico hx)).ne'
  exact ((Real.continuousAt_tan.mpr hcos).comp
    (continuous_qPhase θ).continuousAt).continuousWithinAt

lemma strictMonoOn_qTan {θ : ℝ} (hθ : 0 < θ) :
    StrictMonoOn (qTan θ) (Set.Ico 0 (qCosFirstZero θ)) := fun x hx y hy hxy ↦ by
  rw [qTan_eq_tan_qPhase hθ, qTan_eq_tan_qPhase hθ]
  exact Real.strictMonoOn_tan (qPhase_mem_Ioo_of_mem_Ico hx) (qPhase_mem_Ioo_of_mem_Ico hy)
    ((strictMono_qPhase θ) hxy)

lemma nonneg_qTan_of_mem_Ico {θ : ℝ} (hθ : 0 < θ) {x : ℝ}
    (hx : x ∈ Set.Ico 0 (qCosFirstZero θ)) : 0 ≤ qTan θ x := by
  rw [← qTan_zero θ]
  exact (strictMonoOn_qTan hθ).monotoneOn ⟨le_rfl, qCosFirstZero_pos θ⟩ hx hx.1

/-- `[AR]` Lemma 12 for all $\theta > 0$: $\tan_\theta : [0, z_c(\theta)) \to [0, \infty)$ is
bijective and strictly increasing. -/
theorem bijOn_qTan {θ : ℝ} (hθ : 0 < θ) :
    Set.BijOn (qTan θ) (Set.Ico 0 (qCosFirstZero θ)) (Set.Ici 0) := by
  refine ⟨fun x hx ↦ nonneg_qTan_of_mem_Ico hθ hx, (strictMonoOn_qTan hθ).injOn, fun t ht ↦ ?_⟩
  have hval : qPhase θ (Function.invFun (qPhase θ) (Real.arctan t)) = Real.arctan t :=
    Function.invFun_eq (surjective_qPhase θ (Real.arctan t))
  refine ⟨Function.invFun (qPhase θ) (Real.arctan t),
    ⟨(strictMono_qPhase θ).le_iff_le.mp
        (by rw [qPhase_zero, hval]; exact Real.arctan_nonneg.mpr ht),
      (strictMono_qPhase θ).lt_iff_lt.mp (by
        rw [qPhase_qCosFirstZero, hval]; exact Real.arctan_lt_pi_div_two t)⟩,
    by rw [qTan_eq_tan_qPhase hθ, hval, Real.tan_arctan]⟩

/-- The $q$-arctangent function $\arctan_\theta : \mathbb{R} \to (-z_c(\theta), z_c(\theta))$,
whose restriction to $[0, \infty)$ is the inverse of
$\tan_\theta : [0, z_c(\theta)) \to [0, \infty)$. -/
noncomputable def qArctan (θ t : ℝ) : ℝ := Function.invFun (qPhase θ) (Real.arctan t)

lemma qArctan_def (θ t : ℝ) :
    qArctan θ t = Function.invFun (qPhase θ) (Real.arctan t) := by
  unfold qArctan; rfl

lemma qPhase_qArctan (θ t : ℝ) : qPhase θ (qArctan θ t) = Real.arctan t :=
  Function.invFun_eq (surjective_qPhase θ (Real.arctan t))

@[simp]
lemma qArctan_zero (θ : ℝ) : qArctan θ 0 = 0 :=
  (strictMono_qPhase θ).injective (by rw [qPhase_qArctan, Real.arctan_zero, qPhase_zero])

@[simp]
lemma qArctan_one (t : ℝ) : qArctan 1 t = Real.arctan t := by
  have h := qPhase_qArctan 1 t; rwa [qPhase_one] at h

@[simp]
lemma qArctan_neg (θ t : ℝ) : qArctan θ (-t) = -qArctan θ t :=
  (strictMono_qPhase θ).injective (by
    rw [qPhase_qArctan, Real.arctan_neg, qPhase_neg, qPhase_qArctan])

/-- Corollary 2.13 (`arctan_cor`): for $\theta > 0$ and all $t \in \mathbb{R}$ (in particular
$t \ge 0$), $\arctan_{\theta^{-1}}(t) = \arctan_\theta(t)$. -/
theorem qArctan_inv {θ : ℝ} (hθ : 0 < θ) (t : ℝ) : qArctan θ⁻¹ t = qArctan θ t :=
  (strictMono_qPhase θ).injective (by rw [qPhase_qArctan, ← qPhase_inv hθ, qPhase_qArctan])

lemma continuous_qArctan (θ : ℝ) : Continuous (qArctan θ) := by
  rw [show qArctan θ = fun t ↦ (qPhaseOrderIso θ).symm (Real.arctan t) from
    funext fun t ↦ by rw [qArctan_def, qPhaseOrderIso_symm_eq_invFun]]
  exact (qPhaseOrderIso θ).symm.continuous.comp Real.continuous_arctan

lemma strictMono_qArctan (θ : ℝ) : StrictMono (qArctan θ) := fun _ _ hst ↦ by
  rw [← (strictMono_qPhase θ).lt_iff_lt, qPhase_qArctan, qPhase_qArctan]
  exact Real.arctan_strictMono hst

lemma qArctan_nonneg_iff (θ : ℝ) {t : ℝ} : 0 ≤ qArctan θ t ↔ 0 ≤ t := by
  rw [← (strictMono_qPhase θ).le_iff_le, qPhase_zero, qPhase_qArctan, Real.arctan_nonneg]

lemma qArctan_pos_iff (θ : ℝ) {t : ℝ} : 0 < qArctan θ t ↔ 0 < t := by
  rw [← (strictMono_qPhase θ).lt_iff_lt, qPhase_zero, qPhase_qArctan, Real.arctan_pos]

lemma qArctan_lt_qCosFirstZero (θ t : ℝ) : qArctan θ t < qCosFirstZero θ := by
  rw [← (strictMono_qPhase θ).lt_iff_lt, qPhase_qArctan, qPhase_qCosFirstZero]
  exact Real.arctan_lt_pi_div_two t

lemma neg_qCosFirstZero_lt_qArctan (θ t : ℝ) : -qCosFirstZero θ < qArctan θ t := by
  rw [← (strictMono_qPhase θ).lt_iff_lt, qPhase_neg, qPhase_qCosFirstZero, qPhase_qArctan]
  exact Real.neg_pi_div_two_lt_arctan t

lemma qArctan_mem_Ico (θ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    qArctan θ t ∈ Set.Ico 0 (qCosFirstZero θ) :=
  ⟨(qArctan_nonneg_iff θ).mpr ht, qArctan_lt_qCosFirstZero θ t⟩

lemma qArctan_mem_Ioo (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    qArctan θ t ∈ Set.Ioo 0 (qCosFirstZero θ) :=
  ⟨(qArctan_pos_iff θ).mpr ht, qArctan_lt_qCosFirstZero θ t⟩

theorem qTan_qArctan {θ : ℝ} (hθ : 0 < θ) (t : ℝ) : qTan θ (qArctan θ t) = t := by
  rw [qTan_eq_tan_qPhase hθ, qPhase_qArctan, Real.tan_arctan]

theorem qArctan_qTan_of_abs_lt {θ : ℝ} (hθ : 0 < θ) {x : ℝ} (hx : |x| < qCosFirstZero θ) :
    qArctan θ (qTan θ x) = x := by
  apply (strictMono_qPhase θ).injective
  rw [qPhase_qArctan, qTan_eq_tan_qPhase hθ]
  have hx' := abs_lt.mp hx
  exact Real.arctan_tan
    (by simpa only [qPhase_neg, qPhase_qCosFirstZero] using (strictMono_qPhase θ) hx'.1)
    (by simpa only [qPhase_qCosFirstZero] using (strictMono_qPhase θ) hx'.2)

theorem qArctan_qTan {θ : ℝ} (hθ : 0 < θ) {x : ℝ} (hx : x ∈ Set.Ico 0 (qCosFirstZero θ)) :
    qArctan θ (qTan θ x) = x :=
  qArctan_qTan_of_abs_lt hθ (abs_lt.mpr ⟨(neg_lt_zero.mpr (qCosFirstZero_pos θ)).trans_le hx.1,
    hx.2⟩)

theorem bijOn_qArctan (θ : ℝ) :
    Set.BijOn (qArctan θ) (Set.Ici 0) (Set.Ico 0 (qCosFirstZero θ)) := by
  refine ⟨fun t ht ↦ qArctan_mem_Ico θ ht, ((strictMono_qArctan θ).strictMonoOn _).injOn, ?_⟩
  intro x hx
  have hmem := qPhase_mem_Ioo_of_mem_Ico hx
  refine ⟨Real.tan (qPhase θ x), Real.tan_nonneg_of_nonneg_of_le_pi_div_two
      (by simpa only [qPhase_zero] using (strictMono_qPhase θ).monotone hx.1) hmem.2.le,
    (strictMono_qPhase θ).injective (by
      rw [qPhase_qArctan, Real.arctan_tan hmem.1 hmem.2])⟩

end Papers.arxiv_2609_08794
