module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen Petrosyan, "A Weighted Kolmogorov
   Metric under Sub-Cubic Moments: Admissible Parameters and an Obstruction", arXiv:2601.04490
   (v2), https://arxiv.org/abs/2601.04490. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04490.Defs
public import Papers.arxiv_2601_04490.MetricAndWeights
public import Papers.arxiv_2601_04490.CharFunExpansion
public import Mathlib.Data.EReal.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.KatzPetrov
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Empty Admissible Parameter Region, Impossibility Lower Bound, and Exact Rate

This module formalizes Section 2 (`prop:empty`, `rem:arith`) and Section 3 (`thm:lower`,
`cor:exact`) of `esson_born.tex` (`arXiv:2601.04490v2`) inside
`namespace Papers.arxiv_2601_04490` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_04490.threeTerms_isBigO_neg_half_iff`,
  `Papers.arxiv_2601_04490.empty_admissible_region`,
  `Papers.arxiv_2601_04490.not_threeTerms_isBigO_neg_half_of_lt_one`,
  `Papers.arxiv_2601_04490.rem_arith_studentT_example`:
  Proposition 2.1 (`prop:empty`) and Remark 2.2 (`rem:arith`).
* `Papers.arxiv_2601_04490.thm_lower_eventually`,
  `Papers.arxiv_2601_04490.thm_lower_liminf`,
  `Papers.arxiv_2601_04490.thm_lower_exhaustionWeight`:
  Theorem 3.5 (`thm:lower`), impossibility lower bound for polynomially bounded inverse weights.
* `Papers.arxiv_2601_04490.cor_exact_rate`,
  `Papers.arxiv_2601_04490.cor_exact_not_isBigO_neg_half`,
  `Papers.arxiv_2601_04490.cor_exact_not_isBigO_neg_half_exhaustionWeight`,
  `Papers.arxiv_2601_04490.cor_exact_studentT_five_halves`:
  Corollary 3.6 (`cor:exact`), exact $n^{-(\alpha-2)/2 + o(1)}$ rate sandwich and Student-$t$
  ($\nu = 5/2$) witness.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_04490

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology ENNReal Real

/-! ### 1. Empty Admissible Region (Proposition 2.1 and Remark 2.2) -/

private lemma rpow_natCast_isBigO_rpow_natCast_iff {a b : ℝ} :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ a) (fun n : ℕ ↦ (n : ℝ) ^ b) ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨C, hC⟩ := h.bound
    have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (a - b)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop
    obtain ⟨n, hn1, hC_lt, hbound⟩ :=
      ((eventually_ge_atTop 1).and ((htend.eventually (eventually_gt_atTop C)).and hC)).exists
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hn1
    have hnb : 0 < (n : ℝ) ^ b := Real.rpow_pos_of_pos hn_pos b
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hn_pos a).le, Real.norm_of_nonneg hnb.le]
      at hbound
    have hmul := mul_lt_mul_of_pos_right hC_lt hnb
    rw [← Real.rpow_add hn_pos, sub_add_cancel] at hmul
    linarith
  · intro hab
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) a),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) b)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hab

/-- Proposition 2.1 (`\label{prop:empty}`, equivalence): all three truncation-scheme terms
$n^{\beta(1-\delta)-1/2}$, $n^{-\beta\eta}$, and $n^{-\beta q}$ are $O(n^{-1/2})$ if and only if
$\beta(1-\delta) \le 0$, $\beta\eta \ge 1/2$, and $\beta q \ge 1/2$. -/
theorem threeTerms_isBigO_neg_half_iff (β δ η q : ℝ) :
    (Asymptotics.IsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ (β * (1 - δ) - 1 / 2))
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) ∧
      Asymptotics.IsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ (-β * η))
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) ∧
      Asymptotics.IsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ (-β * q))
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ))) ↔
      β * (1 - δ) ≤ 0 ∧ 1 / 2 ≤ β * η ∧ 1 / 2 ≤ β * q := by
  simp only [rpow_natCast_isBigO_rpow_natCast_iff]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

/-- Proposition 2.1: under $\delta \le 1$ and $\eta > 0$ (or $q > 0$), all
three truncation-scheme terms are $O(n^{-1/2})$ only when $\beta > 0$ and $\delta = 1$. -/
theorem empty_admissible_region {β δ η q : ℝ} (hδ1 : δ ≤ 1) (hηq : 0 < η ∨ 0 < q)
    (hO : Asymptotics.IsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ (β * (1 - δ) - 1 / 2))
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) ∧
      Asymptotics.IsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ (-β * η))
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) ∧
      Asymptotics.IsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ (-β * q))
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ))) :
    0 < β ∧ δ = 1 := by
  obtain ⟨h1, h2, h3⟩ := (threeTerms_isBigO_neg_half_iff β δ η q).mp hO
  have hβ : 0 < β := by rcases hηq with hη | hq <;> nlinarith
  exact ⟨hβ, le_antisymm hδ1 (by nlinarith)⟩

/-- Companion to Proposition 2.1: whenever $\delta < 1$ and $\eta > 0$
(or $q > 0$), no choice of $\beta \in \mathbb{R}$ makes all three truncation terms $O(n^{-1/2})$. -/
theorem not_threeTerms_isBigO_neg_half_of_lt_one {β δ η q : ℝ} (hδ1 : δ < 1)
    (hηq : 0 < η ∨ 0 < q) :
    ¬ (Asymptotics.IsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ (β * (1 - δ) - 1 / 2))
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) ∧
      Asymptotics.IsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ (-β * η))
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) ∧
      Asymptotics.IsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ (-β * q))
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ))) := fun hO ↦ by
  linarith [(empty_admissible_region hδ1.le hηq hO).2]

/-- Remark 2.2: for Student-$t$ with $\nu = 5/2$ and $\delta = 2/5$,
$\eta = \nu - 2 - \delta = 1/10$ and $\beta^\star = (2\eta)^{-1} = 5$, giving core exponent
$\beta^\star(1-\delta) - 1/2 = 5/2$ and $n^{\beta^\star(1-\delta)-1/2} \to \infty$. -/
theorem rem_arith_studentT_example :
    let ν : ℝ := 5 / 2
    let δ : ℝ := 2 / 5
    let η : ℝ := ν - 2 - δ
    let βstar : ℝ := (2 * η)⁻¹
    η = 1 / 10 ∧ βstar = 5 ∧ βstar * (1 - δ) - 1 / 2 = 5 / 2 ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (βstar * (1 - δ) - 1 / 2)) atTop atTop := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [show (2 * (5 / 2 - 2 - 2 / 5 : ℝ))⁻¹ * (1 - 2 / 5) - 1 / 2 = 5 / 2 by norm_num]
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 2)).comp tendsto_natCast_atTop_atTop

/-! ### 2. Smooth Compactly Supported Test Function and Rapid Derivative Decay -/

private def bumpChi : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma bumpChi_eq_zero_of_not_mem_Icc {t : ℝ} (ht : t ∉ Icc (5 / 4 : ℝ) (7 / 4)) :
    bumpChi t = 0 := by
  by_contra hne
  have hmem : t ∈ Metric.ball (3 / 2 : ℝ) bumpChi.rOut := by rw [← bumpChi.support_eq]; exact hne
  change t ∈ Metric.ball (3 / 2 : ℝ) (1 / 4) at hmem
  rw [Real.ball_eq_Ioo] at hmem
  exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

private lemma bumpChi_eq_one_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (11 / 8 : ℝ) (13 / 8)) :
    bumpChi t = 1 := by
  refine bumpChi.one_of_mem_closedBall ?_
  change t ∈ Metric.closedBall (3 / 2 : ℝ) (1 / 8)
  rw [Real.closedBall_eq_Icc]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private def psiHat (t : ℝ) : ℝ := bumpChi |t|
private lemma psiHat_nonneg (t : ℝ) : 0 ≤ psiHat t := bumpChi.nonneg
private lemma psiHat_le_one (t : ℝ) : psiHat t ≤ 1 := bumpChi.le_one
private lemma psiHat_neg (t : ℝ) : psiHat (-t) = psiHat t := by simp only [psiHat, abs_neg]
private lemma psiHat_eq_zero_of_abs_lt_one {t : ℝ} (ht : |t| < 1) : psiHat t = 0 :=
  bumpChi_eq_zero_of_not_mem_Icc fun h ↦ by linarith [h.1]
private lemma psiHat_eq_zero_of_two_lt_abs {t : ℝ} (ht : 2 < |t|) : psiHat t = 0 :=
  bumpChi_eq_zero_of_not_mem_Icc fun h ↦ by linarith [h.2]
private lemma continuous_psiHat : Continuous psiHat := bumpChi.continuous.comp continuous_abs

private def psi (x : ℝ) : ℝ := (2 * π)⁻¹ * ∫ t : ℝ, psiHat t * Real.cos (t * x)
private def psiDeriv (x : ℝ) : ℝ :=
  -(π⁻¹ * ∫ t in (1 : ℝ)..2, (t * bumpChi t) * Real.sin (t * x))

private lemma psi_eq_inv_pi_mul_intervalIntegral (x : ℝ) :
    psi x = π⁻¹ * ∫ t in (1 : ℝ)..2, bumpChi t * Real.cos (t * x) := by
  rw [psi]
  have hcont : Continuous (fun t : ℝ ↦ psiHat t * Real.cos (t * x)) :=
    continuous_psiHat.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  have hIcc : ∫ t : ℝ, psiHat t * Real.cos (t * x) =
      ∫ t in Icc (-2 : ℝ) 2, psiHat t * Real.cos (t * x) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      rw [psiHat_eq_zero_of_two_lt_abs (not_le.mp fun hle ↦ ht (abs_le.mp hle)), zero_mul]).symm
  rw [hIcc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
    ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hneg : ∫ t in (-2 : ℝ)..0, psiHat t * Real.cos (t * x) =
      ∫ t in (0 : ℝ)..2, psiHat t * Real.cos (t * x) := by
    simpa only [neg_zero, psiHat_neg, neg_mul, Real.cos_neg] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 2)
        (f := fun t ↦ psiHat t * Real.cos (t * x))).symm
  rw [hneg, ← two_mul, ← intervalIntegral.integral_add_adjacent_intervals (b := (1 : ℝ))
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hzero : ∫ t in (0 : ℝ)..1, psiHat t * Real.cos (t * x) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hnot : |t| ∉ Icc (5 / 4 : ℝ) (7 / 4) := fun h ↦ by
        linarith [(abs_le.mpr ⟨by linarith [ht.1], ht.2⟩ : |t| ≤ 1), h.1]
      rw [psiHat, bumpChi_eq_zero_of_not_mem_Icc hnot, zero_mul], intervalIntegral.integral_zero]
  have hcongr : ∫ t in (1 : ℝ)..2, psiHat t * Real.cos (t * x) =
      ∫ t in (1 : ℝ)..2, bumpChi t * Real.cos (t * x) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
      rw [psiHat, abs_of_nonneg (by linarith [ht.1])]
  rw [hzero, zero_add, hcongr, ← mul_assoc,
    show (2 * π)⁻¹ * 2 = π⁻¹ by field_simp [Real.pi_ne_zero]]

private lemma hasDerivAt_psi (x : ℝ) : HasDerivAt psi (psiDeriv x) x := by
  have hfun : psi = fun y : ℝ ↦ π⁻¹ * ∫ t in Ioc (1 : ℝ) 2, bumpChi t * Real.cos (t * y) := by
    ext y; rw [psi_eq_inv_pi_mul_intervalIntegral, intervalIntegral.integral_of_le (by norm_num)]
  rw [hfun, psiDeriv, intervalIntegral.integral_of_le (by norm_num)]
  have hF := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (1 : ℝ) 2))
    (F := fun y t ↦ bumpChi t * Real.cos (t * y))
    (F' := fun y t ↦ -(t * bumpChi t * Real.sin (t * y))) (x₀ := x) (s := univ)
    (bound := fun _ ↦ (2 : ℝ)) univ_mem
    (Eventually.of_forall fun y ↦
      (bumpChi.continuous.mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable)
    ((bumpChi.continuous.mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const))).continuousOn.integrableOn_Icc
        |>.mono_set Ioc_subset_Icc_self)
    ((continuous_id.mul bumpChi.continuous |>.mul
      (Real.continuous_sin.comp (continuous_id.mul continuous_const))).neg.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht y _ ↦ by
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg bumpChi.nonneg]
      have h1 : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      exact (mul_le_mul (mul_le_mul h1 bumpChi.le_one bumpChi.nonneg (by norm_num))
        (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num))
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (ae_of_all _ fun t y _ ↦ by
      have h1 : HasDerivAt (fun z : ℝ ↦ t * z) t y := by simpa using (hasDerivAt_id y).const_mul t
      convert (h1.cos).const_mul (bumpChi t) using 1; ring)
  convert hF.2.const_mul π⁻¹ using 1
  rw [integral_neg, mul_neg]

private lemma continuous_psiDeriv : Continuous psiDeriv :=
  (continuous_const.mul <|
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((continuous_snd.mul (bumpChi.continuous.comp continuous_snd)).mul
        (Real.continuous_sin.comp (continuous_snd.mul continuous_fst))) 1 2).neg

private lemma deriv_eq_zero_of_eq_zero_outside_Icc {f : ℝ → ℝ}
    (hsupp : ∀ t : ℝ, t ∉ Icc (5 / 4 : ℝ) (7 / 4) → f t = 0) {t : ℝ}
    (ht : t ∉ Icc (5 / 4 : ℝ) (7 / 4)) : deriv f t = 0 := by
  have h0 : f =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds ht) fun s hs ↦ hsupp s hs
  rw [h0.deriv_eq, deriv_const]

private lemma abs_intervalIntegral_trig_le_div_pow (k : ℕ) :
    ∀ (f : ℝ → ℝ), ContDiff ℝ (k : ℕ) f →
      (∀ t : ℝ, t ∉ Icc (5 / 4 : ℝ) (7 / 4) → f t = 0) →
      ∀ x : ℝ, x ≠ 0 →
        |∫ t in (1 : ℝ)..2, f t * Real.sin (t * x)| ≤
            (∫ t in (1 : ℝ)..2, |iteratedDeriv k f t|) / |x| ^ k ∧
          |∫ t in (1 : ℝ)..2, f t * Real.cos (t * x)| ≤
            (∫ t in (1 : ℝ)..2, |iteratedDeriv k f t|) / |x| ^ k := by
  induction k with
  | zero =>
    intro f hf _ x _
    simp only [pow_zero, div_one, iteratedDeriv_zero]
    have hcont : Continuous f := hf.continuous
    refine ⟨(intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
      (intervalIntegral.integral_mono_on (by norm_num)
        ((hcont.mul (Real.continuous_sin.comp
          (continuous_id.mul continuous_const))).abs.intervalIntegrable _ _)
        (hcont.abs.intervalIntegrable _ _) fun t _ ↦ by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)),
      (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
      (intervalIntegral.integral_mono_on (by norm_num)
        ((hcont.mul (Real.continuous_cos.comp
          (continuous_id.mul continuous_const))).abs.intervalIntegrable _ _)
        (hcont.abs.intervalIntegrable _ _) fun t _ ↦ by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))⟩
  | succ k ih =>
    intro f hf hsupp x hx
    have hfd : ContDiff ℝ (k : ℕ) (deriv f) :=
      (contDiff_succ_iff_deriv.mp (by simpa [Nat.cast_add, Nat.cast_one] using hf)).2.2
    have hf1 : f 1 = 0 := hsupp 1 fun h ↦ by norm_num at h
    have hf2 : f 2 = 0 := hsupp 2 fun h ↦ by norm_num at h
    have hf_deriv : ∀ t ∈ uIcc (1 : ℝ) 2, HasDerivAt f (deriv f t) t :=
      fun t _ ↦ (hf.differentiable (by simp) t).hasDerivAt
    have hiter : ∀ t : ℝ, iteratedDeriv k (deriv f) t = iteratedDeriv (k + 1) f t :=
      fun t ↦ (congr_fun (iteratedDeriv_succ' (n := k) (f := f)) t).symm
    obtain ⟨ih_sin, ih_cos⟩ := ih (deriv f) hfd
      (fun t ht ↦ deriv_eq_zero_of_eq_zero_outside_Icc hsupp ht) x hx
    have hxp : 0 < |x| := abs_pos.mpr hx
    constructor
    · have hv : ∀ t ∈ uIcc (1 : ℝ) 2,
          HasDerivAt (fun s : ℝ ↦ -Real.cos (s * x) / x) (Real.sin (t * x)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ s * x) x t := by
          simpa using (hasDerivAt_id t).mul_const x
        convert ((h1.cos).neg).div_const x using 1; field_simp [hx]
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf_deriv hv
        (hfd.continuous.intervalIntegrable _ _)
        ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _)
      rw [hf2, hf1, zero_mul, zero_mul, sub_self, zero_sub] at hibp
      have hsimp : -∫ t in (1 : ℝ)..2, deriv f t * (-Real.cos (t * x) / x) =
          x⁻¹ * ∫ t in (1 : ℝ)..2, deriv f t * Real.cos (t * x) := by
        rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hibp, hsimp, abs_mul, abs_inv]
      exact (mul_le_mul_of_nonneg_left ih_cos (inv_nonneg.mpr hxp.le)).trans_eq
        (by simp_rw [hiter]; rw [pow_succ']; ring)
    · have hv : ∀ t ∈ uIcc (1 : ℝ) 2,
          HasDerivAt (fun s : ℝ ↦ Real.sin (s * x) / x) (Real.cos (t * x)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ s * x) x t := by
          simpa using (hasDerivAt_id t).mul_const x
        convert (h1.sin).div_const x using 1; field_simp [hx]
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf_deriv hv
        (hfd.continuous.intervalIntegrable _ _)
        ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _)
      rw [hf2, hf1, zero_mul, zero_mul, sub_self, zero_sub] at hibp
      have hsimp : -∫ t in (1 : ℝ)..2, deriv f t * (Real.sin (t * x) / x) =
          -(x⁻¹ * ∫ t in (1 : ℝ)..2, deriv f t * Real.sin (t * x)) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hibp, hsimp, abs_neg, abs_mul, abs_inv]
      exact (mul_le_mul_of_nonneg_left ih_sin (inv_nonneg.mpr hxp.le)).trans_eq
        (by simp_rw [hiter]; rw [pow_succ']; ring)

private lemma integrable_abs_psiDeriv_mul_one_add_abs_rpow (m : ℝ) :
    Integrable (fun x : ℝ ↦ |psiDeriv x| * (1 + |x|) ^ m) volume := by
  let g : ℝ → ℝ := fun t ↦ t * bumpChi t
  let n : ℕ := Nat.ceil (max m 0)
  have hg_smooth : ContDiff ℝ ((n + 2 : ℕ)) g := contDiff_id.mul bumpChi.contDiff
  have hg_supp : ∀ t : ℝ, t ∉ Icc (5 / 4 : ℝ) (7 / 4) → g t = 0 := fun t ht ↦ by
    simp only [g, bumpChi_eq_zero_of_not_mem_Icc ht, mul_zero]
  have hm_le_n : m ≤ (n : ℝ) := (le_max_left m 0).trans (Nat.le_ceil (max m 0))
  let C₀ : ℝ := π⁻¹ * ∫ t in (1 : ℝ)..2, |g t|
  let Ck : ℝ := π⁻¹ * ∫ t in (1 : ℝ)..2, |iteratedDeriv (n + 2) g t|
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
    (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ abs_nonneg _)
  have hCk_nn : 0 ≤ Ck := mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
    (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ abs_nonneg _)
  have hbound0 : ∀ x : ℝ, |psiDeriv x| ≤ C₀ := fun x ↦ by
    rw [psiDeriv, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    exact mul_le_mul_of_nonneg_left
      ((intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
        (intervalIntegral.integral_mono_on (by norm_num)
          ((hg_smooth.continuous.mul (Real.continuous_sin.comp
            (continuous_id.mul continuous_const))).abs.intervalIntegrable _ _)
          (hg_smooth.continuous.abs.intervalIntegrable _ _) fun t _ ↦ by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)))
      (inv_nonneg.mpr Real.pi_pos.le)
  have hboundk : ∀ x : ℝ, x ≠ 0 → |psiDeriv x| ≤ Ck / |x| ^ (n + 2) := fun x hx ↦ by
    rw [psiDeriv, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    exact (mul_le_mul_of_nonneg_left
      (abs_intervalIntegral_trig_le_div_pow (n + 2) g hg_smooth hg_supp x hx).1
      (inv_nonneg.mpr Real.pi_pos.le)).trans_eq (by dsimp only [Ck]; ring)
  let M : ℝ := max (2 * C₀ * (2 : ℝ) ^ n) (2 * Ck * (2 : ℝ) ^ n)
  have hcont : Continuous (fun x : ℝ ↦ |psiDeriv x| * (1 + |x|) ^ m) :=
    continuous_psiDeriv.abs.mul ((continuous_const.add continuous_abs).rpow_const fun x ↦
      Or.inl (by dsimp only [Pi.add_apply]; linarith [abs_nonneg x]))
  refine (integrable_inv_one_add_sq.const_mul M).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have h1x : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
  have h1x_pos : 0 < 1 + |x| := by linarith
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg h1x_pos.le m))]
  have hpow_le : (1 + |x|) ^ m ≤ (1 + |x|) ^ n := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h1x hm_le_n
  rcases le_or_gt |x| 1 with hx1 | hx1
  · have hinv : (1 / 2 : ℝ) ≤ (1 + x ^ 2)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by positivity) (by nlinarith [sq_abs x])
    calc |psiDeriv x| * (1 + |x|) ^ m
        ≤ C₀ * (2 : ℝ) ^ n := mul_le_mul (hbound0 x)
          (hpow_le.trans (pow_le_pow_left₀ h1x_pos.le (by linarith) n))
          (Real.rpow_nonneg h1x_pos.le m) hC₀_nn
      _ = (2 * C₀ * (2 : ℝ) ^ n) * (1 / 2) := by ring
      _ ≤ M * (1 + x ^ 2)⁻¹ := mul_le_mul (le_max_left _ _) hinv (by norm_num)
          (le_trans (by positivity) (le_max_left _ _))
  · have hx_ne : x ≠ 0 := by intro h; subst h; rw [abs_zero] at hx1; linarith
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx_ne
    have hpow2 : (1 + |x|) ^ n ≤ (2 : ℝ) ^ n * |x| ^ n :=
      (pow_le_pow_left₀ h1x_pos.le (by linarith) n).trans_eq (mul_pow _ _ _)
    have hinv : (x ^ 2)⁻¹ ≤ 2 * (1 + x ^ 2)⁻¹ := by
      rw [← inv_le_inv₀ (by positivity) (by positivity), inv_inv,
        show (2 * (1 + x ^ 2)⁻¹)⁻¹ = (1 + x ^ 2) / 2 by field_simp]
      nlinarith [sq_abs x]
    have hcancel : (Ck / |x| ^ (n + 2)) * ((2 : ℝ) ^ n * |x| ^ n) =
        Ck * (2 : ℝ) ^ n * (x ^ 2)⁻¹ := by
      rw [pow_add, sq_abs]
      field_simp [pow_ne_zero n (abs_ne_zero.mpr hx_ne), hx2_pos.ne']
    calc |psiDeriv x| * (1 + |x|) ^ m
        ≤ (Ck / |x| ^ (n + 2)) * ((2 : ℝ) ^ n * |x| ^ n) :=
          mul_le_mul (hboundk x hx_ne) (hpow_le.trans hpow2)
            (Real.rpow_nonneg h1x_pos.le m) (div_nonneg hCk_nn (pow_nonneg (abs_nonneg _) _))
      _ = Ck * (2 : ℝ) ^ n * (x ^ 2)⁻¹ := hcancel
      _ ≤ (2 * Ck * (2 : ℝ) ^ n) * (1 + x ^ 2)⁻¹ := by
          have := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ Ck * (2 : ℝ) ^ n); linarith
      _ ≤ M * (1 + x ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (by positivity))

private lemma integrable_psiDeriv : Integrable psiDeriv volume :=
  (by simpa only [Real.rpow_zero, mul_one] using
    integrable_abs_psiDeriv_mul_one_add_abs_rpow 0 : Integrable (fun x ↦ |psiDeriv x|) volume).mono'
    continuous_psiDeriv.aestronglyMeasurable (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs])

/-! ### 3. Parseval Identity and CDF Integration by Parts via Fubini -/

private lemma charFun_re_eq_integral_cos (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    (charFun μ t).re = ∫ x : ℝ, Real.cos (t * x) ∂μ := by
  rw [charFun_apply_real]
  have hint : Integrable (fun x : ℝ ↦ Complex.exp ((t * x : ℝ) * Complex.I)) μ :=
    Integrable.of_bound ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const)).aestronglyMeasurable) 1
      (ae_of_all _ fun x ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hre := Complex.reCLM.integral_comp_comm hint
  simp_rw [← Complex.ofReal_mul]
  simpa only [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re] using hre.symm

private lemma integral_psi_eq_parseval (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫ x : ℝ, psi x ∂μ =
      (2 * π)⁻¹ * ∫ t in Icc (-2 : ℝ) 2, psiHat t * (charFun μ t).re := by
  have hpsi_Icc : ∀ x : ℝ,
      psi x = (2 * π)⁻¹ * ∫ t in Icc (-2 : ℝ) 2, psiHat t * Real.cos (t * x) := fun x ↦ by
    rw [psi]; congr 1
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      rw [psiHat_eq_zero_of_two_lt_abs (not_le.mp fun hle ↦ ht (abs_le.mp hle)), zero_mul]).symm
  simp_rw [hpsi_Icc]; rw [integral_const_mul]; congr 1
  have : IsFiniteMeasure (volume.restrict (Icc (-2 : ℝ) 2)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hint_prod : Integrable (Function.uncurry fun x t : ℝ ↦ psiHat t * Real.cos (t * x))
      (μ.prod (volume.restrict (Icc (-2 : ℝ) 2))) :=
    Integrable.of_bound
      (((continuous_psiHat.comp continuous_snd).mul
        (Real.continuous_cos.comp (continuous_snd.mul continuous_fst))).aestronglyMeasurable) 1
      (ae_of_all _ fun p ↦ by
        rw [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_of_nonneg (psiHat_nonneg _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (psiHat_le_one _)).trans
          (Real.abs_cos_le_one _))
  rw [integral_integral_swap hint_prod]
  exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by
    rw [integral_const_mul, charFun_re_eq_integral_cos]

private lemma integral_psi_sub_gaussianReal (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫ x : ℝ, psi x ∂μ - ∫ x : ℝ, psi x ∂(gaussianReal 0 1) =
      (2 * π)⁻¹ * ∫ t in Icc (-2 : ℝ) 2,
        psiHat t * ((charFun μ t).re - Real.exp (-(t ^ 2 / 2))) := by
  rw [integral_psi_eq_parseval μ, integral_psi_eq_parseval (gaussianReal 0 1), ← mul_sub]
  congr 1
  have hgauss : ∀ t : ℝ, (charFun (gaussianReal 0 1) t).re = Real.exp (-(t ^ 2 / 2)) := fun t ↦ by
    rw [charFun_gaussianReal]
    have h : (t : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - (((1 : NNReal) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 =
        ((-(t ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [h, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hint (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      IntegrableOn (fun t : ℝ ↦ psiHat t * (charFun ρ t).re) (Icc (-2 : ℝ) 2) volume :=
    (continuous_psiHat.mul (Complex.continuous_re.comp (continuous_charFun (μ := ρ))))
      |>.continuousOn.integrableOn_Icc
  rw [← integral_sub (hint μ) (hint (gaussianReal 0 1))]
  exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by rw [hgauss t, mul_sub]

private lemma integral_sub_zero_eq_cdf_fubini {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf'_cont : Continuous f') (hf'_int : Integrable f' volume)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫ x : ℝ, f x ∂μ - f 0 =
      (∫ t in Ioi (0 : ℝ), (1 - cdf μ t) * f' t) - ∫ t in Iio (0 : ℝ), cdf μ t * f' t := by
  let Fp : ℝ → ℝ → ℝ := fun x t ↦ if t < x then f' t else 0
  let Fn : ℝ → ℝ → ℝ := fun x t ↦ if x ≤ t then f' t else 0
  have hf_pt : ∀ x : ℝ, f x - f 0 = (∫ t in Ioi (0 : ℝ), Fp x t) - ∫ t in Iio (0 : ℝ), Fn x t := by
    intro x
    have hftc : f x - f 0 = ∫ t in (0 : ℝ)..x, f' t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hf t)
        (hf'_cont.intervalIntegrable _ _)).symm
    rcases le_or_gt 0 x with hx | hx
    · have h2 : ∫ t in Iio (0 : ℝ), Fn x t = 0 := setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr (by linarith [mem_Iio.mp ht]))
      have h1 : ∫ t in Ioi (0 : ℝ), Fp x t = ∫ t in Ioc 0 x, f' t := by
        rw [setIntegral_congr_fun measurableSet_Ioi (g := Set.indicator (Iio x) f')
          (fun t _ ↦ by by_cases htx : t < x <;> simp [Fp, htx]),
          setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
            setIntegral_congr_set Ioo_ae_eq_Ioc]
      rw [h1, h2, sub_zero, hftc, intervalIntegral.integral_of_le hx]
    · have h1 : ∫ t in Ioi (0 : ℝ), Fp x t = 0 := setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr (by linarith [mem_Ioi.mp ht]))
      have h2 : ∫ t in Iio (0 : ℝ), Fn x t = ∫ t in Ioc x 0, f' t := by
        rw [setIntegral_congr_fun measurableSet_Iio (g := Set.indicator (Ici x) f')
          (fun t _ ↦ by by_cases hxt : x ≤ t <;> simp [Fn, hxt]),
          setIntegral_indicator measurableSet_Ici, Iio_inter_Ici,
            setIntegral_congr_set Ico_ae_eq_Ioc]
      rw [h1, h2, zero_sub, hftc, intervalIntegral.integral_symm,
        intervalIntegral.integral_of_le hx.le]
  have hdom (s : Set ℝ) : Integrable (fun p : ℝ × ℝ ↦ |f' p.2|) (μ.prod (volume.restrict s)) :=
    ((integrable_const (1 : ℝ)).mul_prod hf'_int.abs.integrableOn).congr
      (ae_of_all _ fun p ↦ by simp)
  have hint_pos : Integrable (Function.uncurry Fp) (μ.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (hdom _).mono' (((hf'_cont.comp continuous_snd).aestronglyMeasurable.indicator
      (measurableSet_lt measurable_snd measurable_fst)).congr
        (ae_of_all _ fun p ↦ by by_cases h : p.2 < p.1 <;> simp [Function.uncurry, Fp, h]))
      (ae_of_all _ fun p ↦ by by_cases h : p.2 < p.1 <;> simp [Function.uncurry, Fp, h])
  have hint_neg : Integrable (Function.uncurry Fn) (μ.prod (volume.restrict (Iio (0 : ℝ)))) :=
    (hdom _).mono' (((hf'_cont.comp continuous_snd).aestronglyMeasurable.indicator
      (measurableSet_le measurable_fst measurable_snd)).congr
        (ae_of_all _ fun p ↦ by by_cases h : p.1 ≤ p.2 <;> simp [Function.uncurry, Fn, h]))
      (ae_of_all _ fun p ↦ by by_cases h : p.1 ≤ p.2 <;> simp [Function.uncurry, Fn, h])
  have hf_int : Integrable f μ := by
    refine Integrable.of_bound
      (continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt).aestronglyMeasurable
      (|f 0| + ∫ t : ℝ, |f' t|) (ae_of_all _ fun x ↦ ?_)
    have h1 : f x = f 0 + ∫ t in (0 : ℝ)..x, f' t := by
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hf t)
        (hf'_cont.intervalIntegrable (a := 0) (b := x))]
    have h2 : |∫ t in (0 : ℝ)..x, f' t| ≤ ∫ t : ℝ, |f' t| := by
      rcases le_or_gt 0 x with hx | hx
      · rw [intervalIntegral.integral_of_le hx]
        exact abs_integral_le_integral_abs.trans
          (setIntegral_le_integral hf'_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _))
      · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hx.le]
        exact abs_integral_le_integral_abs.trans
          (setIntegral_le_integral hf'_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _))
    rw [Real.norm_eq_abs, h1]; linarith [abs_add_le (f 0) (∫ t in (0 : ℝ)..x, f' t)]
  rw [← show ∫ x : ℝ, (f x - f 0) ∂μ = ∫ x : ℝ, f x ∂μ - f 0 by
    rw [integral_sub hf_int (integrable_const _), integral_const, probReal_univ, one_smul]]
  simp_rw [hf_pt]
  have hsub := integral_sub hint_pos.integral_prod_left hint_neg.integral_prod_left
  have hswap1 := integral_integral_swap hint_pos
  have hswap2 := integral_integral_swap hint_neg
  dsimp only [Function.uncurry] at hsub hswap1 hswap2
  rw [hsub, hswap1, hswap2]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hind : (fun x : ℝ ↦ Fp x t) = Set.indicator (Ioi t) (fun _ ↦ f' t) := by
      ext x; by_cases h : t < x <;> simp [Fp, h]
    rw [hind, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, cdf_eq_real,
      show Ioi t = (Iic t)ᶜ by ext y; simp, probReal_compl_eq_one_sub measurableSet_Iic]
  · refine setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
    have hind : (fun x : ℝ ↦ Fn x t) = Set.indicator (Iic t) (fun _ ↦ f' t) := by
      ext x; by_cases h : x ≤ t <;> simp [Fn, h]
    rw [hind, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, cdf_eq_real]

private lemma integral_sub_eq_neg_integral_deriv_mul_cdf_sub {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf'_cont : Continuous f') (hf'_int : Integrable f' volume)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∫ x : ℝ, f x ∂μ - ∫ x : ℝ, f x ∂ν = -∫ t : ℝ, f' t * (cdf μ t - cdf ν t) := by
  have hμ := integral_sub_zero_eq_cdf_fubini hf hf'_cont hf'_int μ
  have hν := integral_sub_zero_eq_cdf_fubini hf hf'_cont hf'_int ν
  have hint_pos (ρ : Measure ℝ) : IntegrableOn (fun t : ℝ ↦ (1 - cdf ρ t) * f' t) (Ioi 0) volume :=
    hf'_int.abs.integrableOn.mono'
      ((aestronglyMeasurable_const.sub (monotone_cdf ρ).measurable.aestronglyMeasurable).mul
        hf'_cont.aestronglyMeasurable) (ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (cdf_le_one ρ t))]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [cdf_nonneg ρ t]))
  have hint_neg (ρ : Measure ℝ) : IntegrableOn (fun t : ℝ ↦ cdf ρ t * f' t) (Iio 0) volume :=
    hf'_int.abs.integrableOn.mono'
      ((monotone_cdf ρ).measurable.aestronglyMeasurable.mul hf'_cont.aestronglyMeasurable)
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cdf_nonneg ρ t)]
        exact mul_le_of_le_one_left (abs_nonneg _) (cdf_le_one ρ t))
  have hint_all : Integrable (fun t : ℝ ↦ -(f' t * (cdf μ t - cdf ν t))) volume :=
    hf'_int.abs.mono' ((hf'_cont.aestronglyMeasurable.mul
      ((monotone_cdf μ).measurable.sub (monotone_cdf ν).measurable).aestronglyMeasurable).neg)
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_neg, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (abs_sub_le_iff.mpr ⟨by linarith [cdf_le_one μ t, cdf_nonneg ν t],
            by linarith [cdf_le_one ν t, cdf_nonneg μ t]⟩))
  have hcomb : ∫ x : ℝ, f x ∂μ - ∫ x : ℝ, f x ∂ν =
      (∫ t in Ioi (0 : ℝ), -(f' t * (cdf μ t - cdf ν t))) +
        ∫ t in Iio (0 : ℝ), -(f' t * (cdf μ t - cdf ν t)) := by
    rw [show ∫ x : ℝ, f x ∂μ - ∫ x : ℝ, f x ∂ν =
        ((∫ t in Ioi (0 : ℝ), (1 - cdf μ t) * f' t) - ∫ t in Ioi (0 : ℝ), (1 - cdf ν t) * f' t) -
        ((∫ t in Iio (0 : ℝ), cdf μ t * f' t) - ∫ t in Iio (0 : ℝ), cdf ν t * f' t) by linarith,
      ← integral_sub (hint_pos μ) (hint_pos ν), ← integral_sub (hint_neg μ) (hint_neg ν),
      sub_eq_add_neg, ← integral_neg]
    congr 1 <;> exact setIntegral_congr_fun (by measurability) fun t _ ↦ by ring
  rw [hcomb, ← setIntegral_union
    (Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [mem_Ioi.mp ht1, mem_Iio.mp ht2])
    measurableSet_Iio hint_all.integrableOn hint_all.integrableOn,
    setIntegral_congr_set (by
      rw [ae_eq_univ, show (Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ = {(0 : ℝ)} by
        ext t; simp only [mem_compl_iff, mem_union, mem_Ioi, mem_Iio, mem_singleton_iff, not_or,
          not_lt]; exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩,
        Real.volume_singleton]), setIntegral_univ, integral_neg]

/-! ### 4. Theorem 3.5 (Impossibility Lower Bound) -/

private lemma integral_psiHat_mul_rpow_exp_pos {α : ℝ} (hα : 0 ≤ α) :
    0 < ∫ t in Icc (-2 : ℝ) 2, psiHat t * |t| ^ α * Real.exp (-(t ^ 2 / 2)) := by
  let g : ℝ → ℝ := fun t ↦ psiHat t * |t| ^ α * Real.exp (-(t ^ 2 / 2))
  have hg_cont : ContinuousOn g (Icc (-2 : ℝ) 2) :=
    ((continuous_psiHat.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hα)).mul
      (Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg)).continuousOn
  have hsub : Icc (11 / 8 : ℝ) (13 / 8) ⊆ Icc (-2 : ℝ) 2 := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 : (1 / 4 : ℝ) * Real.exp (-2) ≤ ∫ t in Icc (11 / 8 : ℝ) (13 / 8), g t := by
    rw [← show ∫ _ in Icc (11 / 8 : ℝ) (13 / 8), Real.exp (-2) = (1 / 4 : ℝ) * Real.exp (-2) by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]; norm_num]
    refine setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      (hg_cont.mono hsub).integrableOn_Icc measurableSet_Icc fun t ht ↦ ?_
    have habs : |t| = t := abs_of_pos (by linarith [ht.1])
    dsimp only [g]
    rw [psiHat, habs, bumpChi_eq_one_of_mem_Icc ht, one_mul]
    exact (one_mul _).symm.trans_le <| mul_le_mul (Real.one_le_rpow (by linarith [ht.1]) hα)
      (Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])) (Real.exp_pos _).le
      (Real.rpow_nonneg (by linarith [ht.1]) α)
  have h2 : ∫ t in Icc (11 / 8 : ℝ) (13 / 8), g t ≤ ∫ t in Icc (-2 : ℝ) 2, g t :=
    setIntegral_mono_set hg_cont.integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦
        mul_nonneg (mul_nonneg (psiHat_nonneg t) (Real.rpow_nonneg (abs_nonneg t) α))
          (Real.exp_pos _).le)
      (Eventually.of_forall hsub)
  exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.exp_pos _)) (h1.trans h2)

private lemma aemeasurable_stdPartialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P) (n : ℕ) :
    AEMeasurable (stdPartialSum X P n) P := by
  rw [stdPartialSum_def]
  exact (Finset.aemeasurable_fun_sum (Finset.range n) fun j _ ↦
    ((hident j).aemeasurable_fst).sub aemeasurable_const).const_mul _

private lemma isProbabilityMeasure_map_stdPartialSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P) (n : ℕ) :
    IsProbabilityMeasure (P.map (stdPartialSum X P n)) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable (aemeasurable_stdPartialSum hident n)
    MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- Theorem 3.5 (`\label{thm:lower}`, eventual form): under Assumption 3.2
(`HasSymmetricRegVarTail`) for i.i.d. variables and any positive weight $w : \mathbb{R} \to (0, 1]$
with polynomially bounded inverse $w(x) \ge C_w^{-1} (1 + |x|)^{-m}$, the $w$-weighted Kolmogorov
distance from `stdPartialSum X P n` to `gaussianReal 0 1` is eventually at least
$c n^{-(\alpha - 2) / 2}$ for some $c > 0$. -/
theorem thm_lower_eventually {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {α c₀ : ℝ}
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hX : HasSymmetricRegVarTail (X 0) P α c₀)
    {w : ℝ → ℝ} (hw_pos : ∀ x : ℝ, 0 < w x) (hw_le : ∀ x : ℝ, w x ≤ 1)
    {C_w m : ℝ} (hCw : 0 < C_w) (hw_low : ∀ x : ℝ, C_w⁻¹ * (1 + |x|) ^ (-m) ≤ w x) :
    ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      c ≤ (n : ℝ) ^ ((α - 2) / 2) *
        sSup (Set.range fun t : ℝ ↦
          w t * |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t|) := by
  obtain ⟨_, _, hvar, hα2, hα3, hc₀, _⟩ := hasSymmetricRegVarTail_iff.mp hX
  set κs : ℝ := kappaStar α c₀ (√Var[X 0; P])
  have hκs : 0 < κs := kappaStar_pos hα2 (by linarith) hc₀ (Real.sqrt_pos.mpr hvar)
  set Iψ : ℝ := ∫ t in Icc (-2 : ℝ) 2, psiHat t * |t| ^ α * Real.exp (-(t ^ 2 / 2))
  have hIψ : 0 < Iψ := integral_psiHat_mul_rpow_exp_pos (by linarith)
  have hint_m : Integrable (fun x : ℝ ↦ |psiDeriv x| * (1 + |x|) ^ m) volume :=
    integrable_abs_psiDeriv_mul_one_add_abs_rpow m
  set C₁ : ℝ := C_w * (∫ x : ℝ, |psiDeriv x| * (1 + |x|) ^ m) + 1
  have hC₁_pos : 0 < C₁ := by
    have hnn : 0 ≤ ∫ x : ℝ, |psiDeriv x| * (1 + |x|) ^ m :=
      integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) m)
    linarith [mul_nonneg hCw.le hnn]
  obtain ⟨N₀, hN₀1, hN₀⟩ := lem_cfZn_uniform_abs hind hident hX (1 / 2) (by norm_num)
  refine ⟨(4 * π)⁻¹ * κs * Iψ / C₁, by positivity, N₀, hN₀1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one (hN₀1.trans hn)
  set μn : Measure ℝ := P.map (stdPartialSum X P n)
  have : IsProbabilityMeasure μn := isProbabilityMeasure_map_stdPartialSum hident n
  set dw : ℝ := sSup (Set.range fun t : ℝ ↦ w t * |cdf μn t - cdf (gaussianReal 0 1) t|)
  have hdiff_le (x : ℝ) : |cdf μn x - cdf (gaussianReal 0 1) x| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [cdf_le_one μn x, cdf_nonneg (gaussianReal 0 1) x],
      by linarith [cdf_le_one (gaussianReal 0 1) x, cdf_nonneg μn x]⟩
  have hbdd : BddAbove (Set.range fun t : ℝ ↦ w t * |cdf μn t - cdf (gaussianReal 0 1) t|) :=
    ⟨1, by rintro _ ⟨t,
      rfl⟩; exact (mul_le_of_le_one_left (abs_nonneg _) (hw_le t)).trans (hdiff_le t)⟩
  have hdw_nn : 0 ≤ dw := Real.sSup_nonneg
    (by rintro _ ⟨t, rfl⟩; exact mul_nonneg (hw_pos t).le (abs_nonneg _))
  have hpt : ∀ x : ℝ, |cdf μn x - cdf (gaussianReal 0 1) x| ≤ C_w * (1 + |x|) ^ m * dw := fun x ↦ by
    have h1x : 0 < 1 + |x| := by positivity
    have hle : C_w⁻¹ * (1 + |x|) ^ (-m) * |cdf μn x - cdf (gaussianReal 0 1) x| ≤ dw :=
      (mul_le_mul_of_nonneg_right (hw_low x) (abs_nonneg _)).trans (le_csSup hbdd ⟨x, rfl⟩)
    have hpow : (1 + |x|) ^ m * (1 + |x|) ^ (-m) = 1 := by
      rw [← Real.rpow_add h1x, add_neg_cancel, Real.rpow_zero]
    have hmul := mul_le_mul_of_nonneg_left hle (mul_pos hCw (Real.rpow_pos_of_pos h1x m)).le
    have hlhs : (C_w * (1 + |x|) ^ m) *
        (C_w⁻¹ * (1 + |x|) ^ (-m) * |cdf μn x - cdf (gaussianReal 0 1) x|) =
        |cdf μn x - cdf (gaussianReal 0 1) x| := by
      rw [show (C_w * (1 + |x|) ^ m) * (C_w⁻¹ * (1 + |x|) ^ (-m) *
          |cdf μn x - cdf (gaussianReal 0 1) x|) = (C_w * C_w⁻¹) *
          ((1 + |x|) ^ m * (1 + |x|) ^ (-m)) * |cdf μn x - cdf (gaussianReal 0 1) x| by ring,
        mul_inv_cancel₀ hCw.ne', hpow]; ring
    rwa [hlhs] at hmul
  have hparseval_low :
      (4 * π)⁻¹ * κs * Iψ * (n : ℝ) ^ (1 - α / 2) ≤
        ∫ x : ℝ, psi x ∂μn - ∫ x : ℝ, psi x ∂(gaussianReal 0 1) := by
    rw [integral_psi_sub_gaussianReal μn]
    have hint_lhs : IntegrableOn
        (fun t : ℝ ↦ (1 / 2 : ℝ) * κs * (n : ℝ) ^ (1 - α / 2) *
          (psiHat t * |t| ^ α * Real.exp (-(t ^ 2 / 2)))) (Icc (-2 : ℝ) 2) volume :=
      ((continuous_psiHat.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))).mul
        (Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg)).continuousOn
        |>.integrableOn_Icc.const_mul _
    have hint_rhs : IntegrableOn
        (fun t : ℝ ↦ psiHat t * ((charFun μn t).re - Real.exp (-(t ^ 2 / 2))))
        (Icc (-2 : ℝ) 2) volume :=
      (continuous_psiHat.mul ((Complex.continuous_re.comp (continuous_charFun (μ := μn))).sub
        (Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg))).continuousOn
        |>.integrableOn_Icc
    have hint_le := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc fun t ht ↦ by
      by_cases ht1 : 1 ≤ |t|
      · have herr := (abs_le.mp (hN₀ n hn t ht1 (abs_le.mpr ht))).1
        have hmul := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) * Real.exp (-(t ^ 2 / 2)) *
            (κs * |t| ^ α * (n : ℝ) ^ (1 - α / 2)) ≤
            (charFun μn t).re - Real.exp (-(t ^ 2 / 2)) by linarith) (psiHat_nonneg t)
        linarith
      · rw [psiHat_eq_zero_of_abs_lt_one (not_le.mp ht1)]; simp
    rw [integral_const_mul] at hint_le
    exact (show (4 * π)⁻¹ * κs * Iψ * (n : ℝ) ^ (1 - α / 2) =
        (2 * π)⁻¹ * ((1 / 2 : ℝ) * κs * (n : ℝ) ^ (1 - α / 2) * Iψ) by ring).trans_le
      (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * π)))
  have hibp_up : ∫ x : ℝ, psi x ∂μn - ∫ x : ℝ, psi x ∂(gaussianReal 0 1) ≤ C₁ * dw := by
    have hint_abs : Integrable
        (fun x : ℝ ↦ |psiDeriv x * (cdf μn x - cdf (gaussianReal 0 1) x)|) volume :=
      integrable_psiDeriv.abs.mono'
        (continuous_abs.comp_aestronglyMeasurable
          (continuous_psiDeriv.aestronglyMeasurable.mul
            ((monotone_cdf μn).measurable.sub
              (monotone_cdf (gaussianReal 0 1)).measurable).aestronglyMeasurable))
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hdiff_le x))
    calc ∫ x : ℝ, psi x ∂μn - ∫ x : ℝ, psi x ∂(gaussianReal 0 1)
        ≤ |∫ x : ℝ, psi x ∂μn - ∫ x : ℝ, psi x ∂(gaussianReal 0 1)| := le_abs_self _
      _ = |∫ x : ℝ, psiDeriv x * (cdf μn x - cdf (gaussianReal 0 1) x)| := by
            rw [integral_sub_eq_neg_integral_deriv_mul_cdf_sub hasDerivAt_psi continuous_psiDeriv
              integrable_psiDeriv μn (gaussianReal 0 1), abs_neg]
      _ ≤ ∫ x : ℝ, |psiDeriv x * (cdf μn x - cdf (gaussianReal 0 1) x)| :=
            abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, (C_w * dw) * (|psiDeriv x| * (1 + |x|) ^ m) :=
            integral_mono hint_abs (hint_m.const_mul _) fun x ↦ by
              rw [abs_mul]
              exact (mul_le_mul_of_nonneg_left (hpt x) (abs_nonneg _)).trans_eq (by ring)
      _ = (C_w * ∫ x : ℝ, |psiDeriv x| * (1 + |x|) ^ m) * dw := by rw [integral_const_mul]; ring
      _ ≤ C₁ * dw := by dsimp only [C₁]; nlinarith [hdw_nn]
  have hpow_cancel : (n : ℝ) ^ ((α - 2) / 2) * (n : ℝ) ^ (1 - α / 2) = 1 := by
    rw [← Real.rpow_add hn_pos, show (α - 2) / 2 + (1 - α / 2) = 0 by ring, Real.rpow_zero]
  have hmul := mul_le_mul_of_nonneg_left (hparseval_low.trans hibp_up)
    (mul_pos (inv_pos.mpr hC₁_pos) (Real.rpow_pos_of_pos hn_pos ((α - 2) / 2))).le
  exact (show (4 * π)⁻¹ * κs * Iψ / C₁ = (C₁⁻¹ * (n : ℝ) ^ ((α - 2) / 2)) *
      ((4 * π)⁻¹ * κs * Iψ * (n : ℝ) ^ (1 - α / 2)) by
      calc (4 * π)⁻¹ * κs * Iψ / C₁
          = C₁⁻¹ * ((4 * π)⁻¹ * κs * Iψ) *
              ((n : ℝ) ^ ((α - 2) / 2) * (n : ℝ) ^ (1 - α / 2)) := by rw [hpow_cancel]; ring
        _ = _ := by ring).trans_le (hmul.trans_eq (by field_simp [hC₁_pos.ne']))

/-- Theorem 3.5 (`\label{thm:lower}`, `EReal` `liminf` form): under Assumption 3.2 and polynomial
inverse weight growth,
$\liminf_{n \to \infty} n^{(\alpha - 2) / 2} \sup_{t \in \mathbb{R}} w(t) |F_n(t) - \Phi(t)|
\ge c > 0$. -/
theorem thm_lower_liminf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {α c₀ : ℝ}
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hX : HasSymmetricRegVarTail (X 0) P α c₀)
    {w : ℝ → ℝ} (hw_pos : ∀ x : ℝ, 0 < w x) (hw_le : ∀ x : ℝ, w x ≤ 1)
    {C_w m : ℝ} (hCw : 0 < C_w) (hw_low : ∀ x : ℝ, C_w⁻¹ * (1 + |x|) ^ (-m) ≤ w x) :
    ∃ c : ℝ, 0 < c ∧
      (c : EReal) ≤ Filter.liminf
        (fun n : ℕ ↦
          (((n : ℝ) ^ ((α - 2) / 2) *
            sSup (Set.range fun t : ℝ ↦
              w t * |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t|) : ℝ) :
            EReal)) atTop := by
  obtain ⟨c, hc, N₀, _, hN₀⟩ := thm_lower_eventually hind hident hX hw_pos hw_le hCw hw_low
  refine ⟨c, hc, Filter.le_liminf_of_le (by isBoundedDefault) ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with n hn
  exact EReal.coe_le_coe_iff.mpr (hN₀ n hn)

/-- Theorem 3.5 (`\label{thm:lower}`, exhaustion-weight specialization): for every regular locally
bounded exhaustion $h$ and every $q \ge 0$, both the eventual lower bound and the `EReal` `liminf`
lower bound hold for `weightedKolmogorovMeasureDist h q`. -/
theorem thm_lower_exhaustionWeight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {α c₀ : ℝ}
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hX : HasSymmetricRegVarTail (X 0) P α c₀)
    {h : ℝ → ℝ} {c₁ c₂ t₀ q : ℝ} (hh : IsRegularExhaustion h c₁ c₂ t₀)
    (hlb : IsLocallyBoundedExhaustion h) (hq : 0 ≤ q) :
    ∃ c > 0,
      (∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
        c ≤ (n : ℝ) ^ ((α - 2) / 2) *
          weightedKolmogorovMeasureDist h q (P.map (stdPartialSum X P n)) (gaussianReal 0 1)) ∧
      (c : EReal) ≤ Filter.liminf
        (fun n : ℕ ↦
          (((n : ℝ) ^ ((α - 2) / 2) *
            weightedKolmogorovMeasureDist h q (P.map (stdPartialSum X P n))
              (gaussianReal 0 1) : ℝ) : EReal)) atTop := by
  obtain ⟨_, hh0, _⟩ := isRegularExhaustion_iff.mp hh
  obtain ⟨C₁, hC₁, _, _, hweq⟩ :=
    exists_weightEquiv_of_isRegularExhaustion_of_isLocallyBounded hh hlb hq
  obtain ⟨c, hc, N₀, hN₀1, hN₀⟩ := thm_lower_eventually hind hident hX
    (fun x ↦ exhaustionWeight_pos (hh0 x) q) (fun x ↦ exhaustionWeight_le_one (hh0 x) hq)
    (inv_pos.mpr hC₁) (fun x ↦ by rw [inv_inv]; exact (hweq x).1)
  have hN₀' : ∀ n ≥ N₀,
      c ≤ (n : ℝ) ^ ((α - 2) / 2) *
        weightedKolmogorovMeasureDist h q (P.map (stdPartialSum X P n)) (gaussianReal 0 1) := by
    intro n hn
    simpa only [weightedKolmogorovMeasureDist_def, weightedKolmogorovDist_def] using hN₀ n hn
  refine ⟨c, hc, ⟨N₀, hN₀1, hN₀'⟩, Filter.le_liminf_of_le (by isBoundedDefault) ?_⟩
  filter_upwards [eventually_ge_atTop N₀] with n hn
  exact EReal.coe_le_coe_iff.mpr (hN₀' n hn)

/-! ### 5. Corollary 3.6 (Exact Rate, Unattainability of `O(n^{-1/2})`, Student-$t$ Witness) -/

private lemma cdf_map_stdPartialSum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P) (n : ℕ) (t : ℝ) :
    cdf (P.map (stdPartialSum X P n)) t =
      P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ t} := by
  have : IsProbabilityMeasure (P.map (stdPartialSum X P n)) :=
    isProbabilityMeasure_map_stdPartialSum hident n
  rw [cdf_eq_real, Measure.real,
    Measure.map_apply_of_aemeasurable (aemeasurable_stdPartialSum hident n) measurableSet_Iic,
    stdPartialSum_def]
  rfl

/-- Corollary 3.6 (`\label{cor:exact}`, exact rate sandwich): under Assumption 3.2 and regular
locally bounded exhaustion $h$, for every $q > 0$ and every $\delta \in (0, \alpha - 2)$,
$c n^{-(\alpha - 2)/2} \le d_{K,h,q}(\mathcal{L}(Z_n), \Phi) \le \sup_t |F_n(t) - \Phi(t)|
\le C n^{-\delta / 2}$ eventually. -/
theorem cor_exact_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {α c₀ : ℝ}
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hX : HasSymmetricRegVarTail (X 0) P α c₀)
    {h : ℝ → ℝ} {c₁ c₂ t₀ q δ : ℝ} (hh : IsRegularExhaustion h c₁ c₂ t₀)
    (hlb : IsLocallyBoundedExhaustion h) (hq : 0 < q) (hδ0 : 0 < δ) (hδα : δ < α - 2) :
    ∃ c > 0, ∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      c * (n : ℝ) ^ (-((α - 2) / 2)) ≤
        weightedKolmogorovMeasureDist h q (P.map (stdPartialSum X P n)) (gaussianReal 0 1) ∧
      weightedKolmogorovMeasureDist h q (P.map (stdPartialSum X P n)) (gaussianReal 0 1) ≤
        sSup (Set.range fun t : ℝ ↦
          |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t|) ∧
      sSup (Set.range fun t : ℝ ↦
          |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t|) ≤
        C * (n : ℝ) ^ (-(δ / 2)) := by
  obtain ⟨_, hh0, _⟩ := isRegularExhaustion_iff.mp hh
  obtain ⟨_, _, hvar, _, hα3, _, _⟩ := hasSymmetricRegVarTail_iff.mp hX
  obtain ⟨c, hc, ⟨N₀, hN₀1, hN₀⟩, _⟩ :=
    thm_lower_exhaustionWeight hind hident hX hh hlb hq.le
  have hint_δ : Integrable (fun ω ↦ |X 0 ω| ^ (2 + δ)) P :=
    integrable_rpow_of_hasSymmetricRegVarTail hX (by linarith) (by linarith)
  set C₀ : ℝ := 96 * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) / (√Var[X 0; P]) ^ (2 + δ)
  have hC₀_nn : 0 ≤ C₀ := div_nonneg
    (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  refine ⟨c, hc, C₀ + 1, by linarith, N₀, hN₀1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := hN₀1.trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hn1
  refine ⟨?_, weightedKolmogorovMeasureDist_le_sSup_abs_cdf_sub hh0 hq.le _ _, ?_⟩
  · have hcancel : (n : ℝ) ^ ((α - 2) / 2) * (n : ℝ) ^ (-((α - 2) / 2)) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    exact (mul_le_mul_of_nonneg_right (hN₀ n hn) (Real.rpow_nonneg hn_pos.le _)).trans_eq
      (by rw [mul_right_comm, hcancel, one_mul])
  · simp_rw [cdf_map_stdPartialSum_eq hident]
    exact (sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_rpow
        hδ0 (by linarith : δ ≤ 1) hind hident hint_δ hvar hn1).trans <|
      (show 96 * (∫ ω, |X 0 ω - P[X 0]| ^ (2 + δ) ∂P) /
            ((√Var[X 0; P]) ^ (2 + δ) * (n : ℝ) ^ (δ / 2)) = C₀ * (n : ℝ) ^ (-(δ / 2)) by
          rw [Real.rpow_neg hn_pos.le, div_mul_eq_div_div, div_eq_mul_inv]).trans_le
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn_pos.le _))

/-- Corollary 3.6(i): for $\alpha \in (2, 3)$ and any weight
$w : \mathbb{R} \to (0, 1]$ with polynomially bounded inverse, the $w$-weighted Kolmogorov
distance is not $O(n^{-1/2})$. -/
theorem cor_exact_not_isBigO_neg_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {α c₀ : ℝ}
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hX : HasSymmetricRegVarTail (X 0) P α c₀)
    {w : ℝ → ℝ} (hw_pos : ∀ x : ℝ, 0 < w x) (hw_le : ∀ x : ℝ, w x ≤ 1)
    {C_w m : ℝ} (hCw : 0 < C_w) (hw_low : ∀ x : ℝ, C_w⁻¹ * (1 + |x|) ^ (-m) ≤ w x) :
    ¬ Asymptotics.IsBigO atTop
        (fun n : ℕ ↦ sSup (Set.range fun t : ℝ ↦
          w t * |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t|))
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) := by
  intro hO
  obtain ⟨_, _, _, _, hα3, _, _⟩ := hasSymmetricRegVarTail_iff.mp hX
  obtain ⟨c, hc, N₀, hN₀1, hN₀⟩ := thm_lower_eventually hind hident hX hw_pos hw_le hCw hw_low
  obtain ⟨M, hM⟩ := hO.bound
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((3 - α) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < (3 - α) / 2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hMc, hbound⟩ :=
    ((eventually_ge_atTop N₀).and ((htend.eventually (eventually_gt_atTop (M / c))).and hM)).exists
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one (hN₀1.trans hn)
  have hd_nn : 0 ≤ sSup (Set.range fun t : ℝ ↦
      w t * |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t|) :=
    Real.sSup_nonneg (by rintro _ ⟨t, rfl⟩; exact mul_nonneg (hw_pos t).le (abs_nonneg _))
  rw [Real.norm_of_nonneg hd_nn, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hbound
  have h1 : c ≤ M * (n : ℝ) ^ ((α - 2) / 2 + (-1 / 2)) :=
    (hN₀ n hn).trans <| (mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hn_pos.le _)).trans_eq
      (by rw [← mul_assoc, mul_comm ((n : ℝ) ^ ((α - 2) / 2)) M, mul_assoc, ← Real.rpow_add hn_pos])
  have hpow : (n : ℝ) ^ ((α - 2) / 2 + (-1 / 2)) * (n : ℝ) ^ ((3 - α) / 2) = 1 := by
    rw [← Real.rpow_add hn_pos, show (α - 2) / 2 + (-1 / 2) + (3 - α) / 2 = 0 by ring,
      Real.rpow_zero]
  have hmul : c * (n : ℝ) ^ ((3 - α) / 2) ≤ M :=
    (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)).trans_eq
      (by rw [mul_assoc, hpow, mul_one])
  have hlt : M < c * (n : ℝ) ^ ((3 - α) / 2) := by
    have h := mul_lt_mul_of_pos_left hMc hc; rwa [mul_div_cancel₀ _ hc.ne'] at h
  linarith

/-- Corollary 3.6(i) (`\label{cor:exact}`, exhaustion-weight specialization): for every regular
locally bounded exhaustion $h$ and every $q \ge 0$, `weightedKolmogorovMeasureDist h q` is not
$O(n^{-1/2})$ under Assumption 3.2. -/
theorem cor_exact_not_isBigO_neg_half_exhaustionWeight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {α c₀ : ℝ}
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hX : HasSymmetricRegVarTail (X 0) P α c₀)
    {h : ℝ → ℝ} {c₁ c₂ t₀ q : ℝ} (hh : IsRegularExhaustion h c₁ c₂ t₀)
    (hlb : IsLocallyBoundedExhaustion h) (hq : 0 ≤ q) :
    ¬ Asymptotics.IsBigO atTop
        (fun n : ℕ ↦
          weightedKolmogorovMeasureDist h q (P.map (stdPartialSum X P n)) (gaussianReal 0 1))
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) := by
  obtain ⟨_, hh0, _⟩ := isRegularExhaustion_iff.mp hh
  obtain ⟨C₁, hC₁, _, _, hweq⟩ :=
    exists_weightEquiv_of_isRegularExhaustion_of_isLocallyBounded hh hlb hq
  simpa only [weightedKolmogorovMeasureDist_def, weightedKolmogorovDist_def] using
    cor_exact_not_isBigO_neg_half hind hident hX
      (fun x ↦ exhaustionWeight_pos (hh0 x) q) (fun x ↦ exhaustionWeight_le_one (hh0 x) hq)
      (inv_pos.mpr hC₁) (fun x ↦ by rw [inv_inv]; exact (hweq x).1)

private lemma hasSymmetricRegVarTail_eval_infinitePi {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {α c₀ : ℝ} (hρ : HasSymmetricRegVarTail id ρ α c₀) :
    HasSymmetricRegVarTail (fun ω : ℕ → ℝ ↦ ω 0) (Measure.infinitePi fun _ : ℕ ↦ ρ) α c₀ := by
  obtain ⟨_, hsymm, hvar, hα2, hα3, hc₀, htend⟩ := hasSymmetricRegVarTail_iff.mp hρ
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  have hmp : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω 0) P ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) 0
  have hident : IdentDistrib (fun ω : ℕ → ℝ ↦ ω 0) id P ρ :=
    ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id, hmp.map_eq.trans Measure.map_id.symm⟩
  refine hasSymmetricRegVarTail_iff.mpr ⟨(measurable_pi_apply 0).aemeasurable, ?_, ?_, hα2, hα3,
    hc₀, ?_⟩
  · have hneg : P.map (fun ω : ℕ → ℝ ↦ -ω 0) = ρ.map (fun y : ℝ ↦ -y) := by
      rw [← hmp.map_eq, Measure.map_map (g :=
        fun y : ℝ ↦ -y) measurable_neg (measurable_pi_apply 0)]
      rfl
    rw [hneg, hmp.map_eq]
    simpa only [Measure.map_id, id_eq] using hsymm
  · rwa [hident.variance_eq]
  · refine htend.congr fun x ↦ ?_
    congr 1
    have hm : MeasurableSet {y : ℝ | x < |y|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    rw [show {ω : ℕ → ℝ | x < |ω 0|} = (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' {y : ℝ | x < |y|} from rfl,
      Measure.real, Measure.real, hmp.measure_preimage hm.nullMeasurableSet]
    simp only [id_eq]

/-- Corollary 3.6(ii): active non-vacuous Student-$t$ witness at
$\nu = 5/2$. On the i.i.d. product space
`(ℕ → ℝ, Measure.infinitePi (fun _ ↦ studentTMeasure (5/2)))` with coordinate projections
`X j ω := ω j`, for every regular locally bounded exhaustion $h$, every $q > 0$, and every
$\delta \in (0, 1/2)$, both the weighted and uniform Kolmogorov distances satisfy
$c n^{-1/4} \le d_{K,h,q} \le \sup_t |F_n - \Phi| \le C n^{-\delta/2}$ eventually, and
$d_{K,h,q}$ is not $O(n^{-1/2})$. -/
theorem cor_exact_studentT_five_halves {h : ℝ → ℝ} {c₁ c₂ t₀ q δ : ℝ}
    (hh : IsRegularExhaustion h c₁ c₂ t₀) (hlb : IsLocallyBoundedExhaustion h)
    (hq : 0 < q) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ studentTMeasure (5 / 2)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    (∃ c > 0, ∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      c * (n : ℝ) ^ (-1 / 4 : ℝ) ≤
        weightedKolmogorovMeasureDist h q (P.map (stdPartialSum X P n)) (gaussianReal 0 1) ∧
      weightedKolmogorovMeasureDist h q (P.map (stdPartialSum X P n)) (gaussianReal 0 1) ≤
        sSup (Set.range fun t : ℝ ↦
          |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t|) ∧
      sSup (Set.range fun t : ℝ ↦
          |cdf (P.map (stdPartialSum X P n)) t - cdf (gaussianReal 0 1) t|) ≤
        C * (n : ℝ) ^ (-(δ / 2))) ∧
    ¬ Asymptotics.IsBigO atTop
        (fun n : ℕ ↦
          weightedKolmogorovMeasureDist h q (P.map (stdPartialSum X P n)) (gaussianReal 0 1))
        (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ)) := by
  dsimp only
  let ρ : Measure ℝ := studentTMeasure (5 / 2)
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_studentTMeasure (by norm_num)
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hmp (j : ℕ) : MeasurePreserving (X j) P ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩
  obtain ⟨c₀, _, hρ⟩ := hasSymmetricRegVarTail_studentTMeasure
    (by norm_num : (2 : ℝ) < 5 / 2) (by norm_num : (5 / 2 : ℝ) < 3)
  have hX : HasSymmetricRegVarTail (X 0) P (5 / 2) c₀ :=
    hasSymmetricRegVarTail_eval_infinitePi hρ
  refine ⟨?_, cor_exact_not_isBigO_neg_half_exhaustionWeight hind hident hX hh hlb hq.le⟩
  simpa only [show -((5 / 2 - 2 : ℝ) / 2) = -1 / 4 by norm_num] using
    cor_exact_rate hind hident hX hh hlb hq hδ0 (by linarith : δ < 5 / 2 - 2)

end Papers.arxiv_2601_04490
