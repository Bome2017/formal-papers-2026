module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2609_28336.SampleStats

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Empirical Quantile Thresholds, Mills' Ratio, and Gaussian CDF Ratio Bounds

This module proves the foundational quantile and Gaussian tail lemmas from Appendix H of Ma,
Verchand, Gao, and Samworth (`arXiv:2609.28336v1`):

- `empirical_quantile_property_lower` and `empirical_quantile_property_upper`
  (`lemma:empirical-quantile-property`), plus simultaneous-threshold inclusions
  `subset_union_Zmax_of_QnMinus` and `subset_union_Zmin_of_QnPlus`.
- `mills_ratio_bounds_nonneg`, `mills_ratio_bounds` (`lemma:mills-ratio`),
  `gaussianQ_le_half_exp`, and `one_third_exp_neg_sq_le_gaussianQ`.
- `gaussian_cdf_ratio_a` and `gaussian_cdf_ratio_b` (`lemma:gaussian-cdf-ratio`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

/-! ### Empirical Quantile Threshold Properties -/

section EmpiricalQuantile

variable {n : ℕ}

/-- Lower half of Lemma `lemma:empirical-quantile-property`: for `a : ℝ` and `0 < p`,
`P(empCdf z a ≥ p) ≤ P(QnMinus z p ≤ a) ≤ P(empCdf z a ≥ p) + P(Zmax z ≤ a)`. -/
lemma empirical_quantile_property_lower (μ : Measure (Fin n → RStar))
    (a : ℝ) {p : ℝ} (hp : 0 < p) :
    μ {z | p ≤ empCdf z a} ≤ μ {z | QnMinus z p ≤ (a : EReal)} ∧
      μ {z | QnMinus z p ≤ (a : EReal)} ≤
        μ {z | p ≤ empCdf z a} + μ {z | Zmax z ≤ (a : EReal)} := by
  have hsub1 : {z : Fin n → RStar | p ≤ empCdf z a} ⊆ {z | QnMinus z p ≤ (a : EReal)} := by
    intro z hz
    change p ≤ empCdf z a at hz
    change QnMinus z p ≤ (a : EReal)
    rw [QnMinus_le_coe_iff hp a]
    exact Or.inl ⟨hz.trans (empCdf_le_pHat z a), hz⟩
  have hsub2 : {z : Fin n → RStar | QnMinus z p ≤ (a : EReal)} ⊆
      {z | p ≤ empCdf z a} ∪ {z | Zmax z ≤ (a : EReal)} := by
    intro z hz
    change QnMinus z p ≤ (a : EReal) at hz
    rw [QnMinus_le_coe_iff hp a] at hz
    rcases hz with ⟨_, hcdf⟩ | ⟨_, hzmax⟩
    · exact Or.inl hcdf
    · exact Or.inr hzmax
  exact ⟨measure_mono hsub1, (measure_mono hsub2).trans (measure_union_le _ _)⟩

/-- Upper half of Lemma `lemma:empirical-quantile-property`: for `a : ℝ` and `0 ≤ p`,
`P(empSurv z a > p) ≤ P(QnPlus z p > a) ≤ P(empSurv z a > p) + P(Zmin z > a)`. -/
lemma empirical_quantile_property_upper (μ : Measure (Fin n → RStar))
    (a : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    μ {z | p < empSurv z a} ≤ μ {z | (a : EReal) < QnPlus z p} ∧
      μ {z | (a : EReal) < QnPlus z p} ≤
        μ {z | p < empSurv z a} + μ {z | (a : EReal) < Zmin z} := by
  have hsub1 : {z : Fin n → RStar | p < empSurv z a} ⊆ {z | (a : EReal) < QnPlus z p} := by
    intro z hz
    change p < empSurv z a at hz
    change (a : EReal) < QnPlus z p
    rw [coe_lt_QnPlus_iff hp a]
    exact Or.inl ⟨hz.trans_le (empSurv_le_pHat z a), hz⟩
  have hsub2 : {z : Fin n → RStar | (a : EReal) < QnPlus z p} ⊆
      {z | p < empSurv z a} ∪ {z | (a : EReal) < Zmin z} := by
    intro z hz
    change (a : EReal) < QnPlus z p at hz
    rw [coe_lt_QnPlus_iff hp a] at hz
    rcases hz with ⟨_, hsurv⟩ | ⟨_, hzmin⟩
    · exact Or.inl hsurv
    · exact Or.inr hzmin
  exact ⟨measure_mono hsub1, (measure_mono hsub2).trans (measure_union_le _ _)⟩

/-- Simultaneous threshold inclusion for `QnMinus`: if `∀ t ≥ 0, 0 < p t` and `a t ≤ θ`, then
`{z | ∃ t ≥ 0, QnMinus z (p t) ≤ a t} ⊆ {z | ∃ t ≥ 0, p t ≤ empCdf z (a t)} ∪ {z | Zmax z ≤ θ}`. -/
lemma subset_union_Zmax_of_QnMinus (p a : ℝ → ℝ) {θ : ℝ}
    (hp : ∀ t ≥ 0, 0 < p t) (ha : ∀ t ≥ 0, a t ≤ θ) :
    {z : Fin n → RStar | ∃ t ≥ 0, QnMinus z (p t) ≤ (a t : EReal)} ⊆
      {z | ∃ t ≥ 0, p t ≤ empCdf z (a t)} ∪ {z | Zmax z ≤ (θ : EReal)} := by
  rintro z ⟨t, ht0, hq⟩
  rw [QnMinus_le_coe_iff (hp t ht0) (a t)] at hq
  rcases hq with ⟨_, hcdf⟩ | ⟨_, hzmax⟩
  · exact Or.inl ⟨t, ht0, hcdf⟩
  · exact Or.inr (hzmax.trans (EReal.coe_le_coe_iff.mpr (ha t ht0)))

/-- Simultaneous threshold inclusion for `QnPlus`: if `∀ t ≥ 0, 0 ≤ p t` and `θ ≤ b t`, then
`{z | ∃ t ≥ 0, b t < QnPlus z (p t)} ⊆ {z | ∃ t ≥ 0, p t < empSurv z (b t)} ∪ {z | θ < Zmin z}`. -/
lemma subset_union_Zmin_of_QnPlus (p b : ℝ → ℝ) {θ : ℝ}
    (hp : ∀ t ≥ 0, 0 ≤ p t) (hb : ∀ t ≥ 0, θ ≤ b t) :
    {z : Fin n → RStar | ∃ t ≥ 0, (b t : EReal) < QnPlus z (p t)} ⊆
      {z | ∃ t ≥ 0, p t < empSurv z (b t)} ∪ {z | (θ : EReal) < Zmin z} := by
  rintro z ⟨t, ht0, hq⟩
  rw [coe_lt_QnPlus_iff (hp t ht0) (b t)] at hq
  rcases hq with ⟨_, hsurv⟩ | ⟨_, hzmin⟩
  · exact Or.inl ⟨t, ht0, hsurv⟩
  · exact Or.inr ((EReal.coe_le_coe_iff.mpr (hb t ht0)).trans_lt hzmin)

end EmpiricalQuantile

/-! ### Mills' Ratio and Gaussian CDF Ratio Inequalities -/

section MillsAndCdfRatio

/-- Standard Gaussian upper tail `1 - Φ(x)` agrees with `gaussianQ x`. -/
lemma one_sub_cdf_gaussianReal_eq_gaussianQ (x : ℝ) :
    1 - cdf (gaussianReal 0 1) x = gaussianQ x :=
  (gaussianQ_eq_one_sub_cdf x).symm

/-- Middle two-sided Komatsu–Birnbaum–Mitrinović bounds (`lemma:mills-ratio`) for all `x ≥ 0`:
`2 φ(x) / (x + √(4 + x^2)) ≤ 1 - Φ(x) ≤ 2 φ(x) / (x + √(2 + x^2))`. -/
lemma mills_ratio_bounds_nonneg {x : ℝ} (hx : 0 ≤ x) :
    2 * gaussianPDFReal 0 1 x / (x + Real.sqrt (4 + x ^ 2)) ≤ gaussianQ x ∧
      gaussianQ x ≤ 2 * gaussianPDFReal 0 1 x / (x + Real.sqrt (2 + x ^ 2)) := by
  constructor
  · have hlt := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ x
    rw [add_comm (x ^ 2) 4, add_comm (Real.sqrt (4 + x ^ 2)) x] at hlt
    exact hlt.le
  · have hmit := gaussianQ_le_mitrinovic hx
    have hpi : (2 : ℝ) < 8 / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]
      nlinarith [Real.pi_lt_four]
    have hsqrt : Real.sqrt (2 + x ^ 2) ≤ Real.sqrt (x ^ 2 + 8 / Real.pi) :=
      Real.sqrt_le_sqrt (by linarith)
    have hden : 0 < x + Real.sqrt (2 + x ^ 2) := by positivity
    have hφ : 0 ≤ 2 * gaussianPDFReal 0 1 x :=
      mul_nonneg zero_le_two (gaussianPDFReal_nonneg 0 1 x)
    exact hmit.trans (div_le_div_of_nonneg_left hφ hden (by linarith))

/-- Full chain of Mills' ratio bounds (`lemma:mills-ratio`) for `x > 0`:
`φ(x)/(x + 1/x) ≤ 2φ(x)/(x + √(4 + x^2)) ≤ 1 - Φ(x) ≤ 2φ(x)/(x + √(2 + x^2)) ≤ φ(x)/x`. -/
lemma mills_ratio_bounds {x : ℝ} (hx : 0 < x) :
    gaussianPDFReal 0 1 x / (x + 1 / x) ≤
        2 * gaussianPDFReal 0 1 x / (x + Real.sqrt (4 + x ^ 2)) ∧
      2 * gaussianPDFReal 0 1 x / (x + Real.sqrt (4 + x ^ 2)) ≤ gaussianQ x ∧
      gaussianQ x ≤ 2 * gaussianPDFReal 0 1 x / (x + Real.sqrt (2 + x ^ 2)) ∧
      2 * gaussianPDFReal 0 1 x / (x + Real.sqrt (2 + x ^ 2)) ≤ gaussianPDFReal 0 1 x / x := by
  obtain ⟨hmid1, hmid2⟩ := mills_ratio_bounds_nonneg hx.le
  have hφ : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
  have hleft : gaussianPDFReal 0 1 x / (x + 1 / x) ≤
      2 * gaussianPDFReal 0 1 x / (x + Real.sqrt (4 + x ^ 2)) := by
    have hden1 : 0 < x + 1 / x := by positivity
    have hden2 : 0 < x + Real.sqrt (4 + x ^ 2) := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have hsq : Real.sqrt (4 + x ^ 2) ≤ x + 2 / x := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hxx : x * (2 / x) = 2 := mul_div_cancel₀ 2 hx.ne'
      have hsq2 : (x + 2 / x) ^ 2 = x ^ 2 + 4 + (2 / x) ^ 2 := by
        calc
          (x + 2 / x) ^ 2 = x ^ 2 + 2 * (x * (2 / x)) + (2 / x) ^ 2 := by ring
          _ = x ^ 2 + 4 + (2 / x) ^ 2 := by rw [hxx]; ring
      nlinarith [sq_nonneg (2 / x)]
    have hle_sum : x + Real.sqrt (4 + x ^ 2) ≤ 2 * (x + 1 / x) := by
      have h2x : (2 : ℝ) / x = 2 * (1 / x) := by ring
      linarith
    exact mul_le_mul_of_nonneg_left hle_sum hφ |>.trans_eq (by ring)
  have hright : 2 * gaussianPDFReal 0 1 x / (x + Real.sqrt (2 + x ^ 2)) ≤
      gaussianPDFReal 0 1 x / x := by
    have hden1 : 0 < x + Real.sqrt (2 + x ^ 2) := by positivity
    rw [div_le_div_iff₀ hden1 hx]
    have hx_le : x ≤ Real.sqrt (2 + x ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      linarith
    nlinarith
  exact ⟨hleft, hmid1, hmid2, hright⟩

/-- Simplified Chernoff upper bound `1 - Φ(x) ≤ (1/2) exp(-x^2/2)` for `x ≥ 0`. -/
lemma gaussianQ_le_half_exp {x : ℝ} (hx : 0 ≤ x) :
    gaussianQ x ≤ (1 / 2) * Real.exp (-x ^ 2 / 2) :=
  gaussianQ_le_half_mul_exp_neg_sq_div_two hx

/-- Coarser exponential lower bound `(1/3) exp(-t^2) ≤ gaussianQ t` for `t ≥ 0`
(used in the proofs of `prop:all-param-known` and `prop:all-param-known-2`). -/
lemma one_third_exp_neg_sq_le_gaussianQ {t : ℝ} (ht : 0 ≤ t) :
    (1 / 3 : ℝ) * Real.exp (-t ^ 2) ≤ gaussianQ t := by
  have hmid := (mills_ratio_bounds_nonneg ht).1
  have hφ : gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(t ^ 2 / 2) = -t ^ 2 / 2 by ring]
  have hden_pos : 0 < t + Real.sqrt (4 + t ^ 2) := by positivity
  have hsp_pos : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hpi_lt : Real.sqrt (2 * Real.pi) < 2.52 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [Real.pi_lt_d2]
  have hsqrt : Real.sqrt (4 + t ^ 2) ≤ 2 + t ^ 2 / 4 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (t ^ 2)]⟩
  have hexp_ge : 1 + t ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (t ^ 2 / 2)]
  have hquad : 2.52 * (t + (2 + t ^ 2 / 4)) ≤ 6 * (1 + t ^ 2 / 2) := by
    nlinarith [sq_nonneg (10 * t - 6)]
  have hprod :
      Real.sqrt (2 * Real.pi) * (t + Real.sqrt (4 + t ^ 2)) ≤ 6 * Real.exp (t ^ 2 / 2) := by
    calc
      Real.sqrt (2 * Real.pi) * (t + Real.sqrt (4 + t ^ 2))
        ≤ 2.52 * (t + (2 + t ^ 2 / 4)) := by gcongr
      _ ≤ 6 * (1 + t ^ 2 / 2) := hquad
      _ ≤ 6 * Real.exp (t ^ 2 / 2) := by gcongr
  have hlhs : (1 / 3 : ℝ) * Real.exp (-t ^ 2) ≤
      2 * gaussianPDFReal 0 1 t / (t + Real.sqrt (4 + t ^ 2)) := by
    have h2φ : 2 * gaussianPDFReal 0 1 t / (t + Real.sqrt (4 + t ^ 2)) =
        2 * Real.exp (-t ^ 2 / 2) / (Real.sqrt (2 * Real.pi) * (t + Real.sqrt (4 + t ^ 2))) := by
      rw [hφ]
      field_simp [hsp_pos.ne', hden_pos.ne']
    rw [h2φ, le_div_iff₀ (mul_pos hsp_pos hden_pos)]
    have hexp_mul : Real.exp (-t ^ 2) * Real.exp (t ^ 2 / 2) = Real.exp (-t ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1; ring
    calc
      (1 / 3 : ℝ) * Real.exp (-t ^ 2) * (Real.sqrt (2 * Real.pi) * (t + Real.sqrt (4 + t ^ 2)))
        ≤ (1 / 3 : ℝ) * Real.exp (-t ^ 2) * (6 * Real.exp (t ^ 2 / 2)) := by gcongr
      _ = 2 * (Real.exp (-t ^ 2) * Real.exp (t ^ 2 / 2)) := by ring
      _ = 2 * Real.exp (-t ^ 2 / 2) := by rw [hexp_mul]
  exact hlhs.trans hmid

/-- Part (a) of Lemma `lemma:gaussian-cdf-ratio`: for `t ≥ 0` and `b ∈ [0, 1]`,
`1 + b * (t + 1) / (2 * √(exp 1)) ≤ (1 - Φ(t - b)) / (1 - Φ(t))`. -/
lemma gaussian_cdf_ratio_a {t b : ℝ} (ht : 0 ≤ t) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    1 + b * (t + 1) / (2 * Real.sqrt (Real.exp 1)) ≤ gaussianQ (t - b) / gaussianQ t := by
  let c : ℝ := (t + 1) / (2 * Real.sqrt (Real.exp 1))
  let g : ℝ → ℝ := fun x ↦ gaussianQ (t - x) / gaussianQ t - c * x
  have hqt_pos : 0 < gaussianQ t := gaussianQ_pos t
  have hratio_lb : (t + 1) / 2 ≤ gaussianPDFReal 0 1 t / gaussianQ t := by
    have hupper := (mills_ratio_bounds_nonneg ht).2
    have hden_pos : 0 < t + Real.sqrt (2 + t ^ 2) := by positivity
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (2 + t ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg t])
    have hmul : (t + 1) * gaussianQ t ≤ 2 * gaussianPDFReal 0 1 t := by
      calc
        (t + 1) * gaussianQ t ≤ (t + Real.sqrt (2 + t ^ 2)) * gaussianQ t := by gcongr
        _ ≤ (t + Real.sqrt (2 + t ^ 2)) *
              (2 * gaussianPDFReal 0 1 t / (t + Real.sqrt (2 + t ^ 2))) := by
          gcongr
        _ = 2 * gaussianPDFReal 0 1 t := mul_div_cancel₀ _ hden_pos.ne'
    rw [div_le_div_iff₀ two_pos hqt_pos]
    linarith
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (gaussianPDFReal 0 1 (t - x) / gaussianQ t - c) x := by
    intro x
    have hsub : HasDerivAt (fun y : ℝ ↦ t - y) (-1) x := (hasDerivAt_id x).const_sub t
    have hcomp0 := (hasDerivAt_gaussianQ (t - x)).comp x hsub
    rw [mul_neg, mul_one, neg_neg] at hcomp0
    have hdiv := hcomp0.div_const (gaussianQ t)
    have hlin : HasDerivAt (fun y : ℝ ↦ c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    exact hdiv.sub hlin
  have hg_cont : ContinuousOn g (Set.Icc 0 b) :=
    fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 b)) :=
    fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt
  have hg_mono : MonotoneOn g (Set.Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hg_cont hg_diff ?_
    rw [interior_Icc]
    intro x hx
    rw [(hg_deriv x).deriv]
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : x ≤ 1 := hx.2.le.trans hb1
    have hpdf_eq : gaussianPDFReal 0 1 (t - x) =
        gaussianPDFReal 0 1 t * Real.exp (t * x - x ^ 2 / 2) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hsq_exp : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
      have h : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [← h, Real.sqrt_sq (Real.exp_pos _).le]
    have hexp_ge : (Real.sqrt (Real.exp 1))⁻¹ ≤ Real.exp (t * x - x ^ 2 / 2) := by
      have harg : (-1 / 2 : ℝ) ≤ t * x - x ^ 2 / 2 := by
        nlinarith [mul_nonneg ht hx0, sq_nonneg x]
      calc
        (Real.sqrt (Real.exp 1))⁻¹ = Real.exp (-1 / 2 : ℝ) := by
          rw [hsq_exp, ← Real.exp_neg]
          congr 1; ring
        _ ≤ Real.exp (t * x - x ^ 2 / 2) := Real.exp_le_exp.mpr harg
    have hprod : c ≤ gaussianPDFReal 0 1 (t - x) / gaussianQ t := by
      rw [hpdf_eq, mul_div_right_comm]
      have hsq_e_pos : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
      calc
        c = ((t + 1) / 2) * (Real.sqrt (Real.exp 1))⁻¹ := by
          dsimp [c]; ring
        _ ≤ (gaussianPDFReal 0 1 t / gaussianQ t) * Real.exp (t * x - x ^ 2 / 2) :=
          mul_le_mul hratio_lb hexp_ge (inv_nonneg.mpr hsq_e_pos.le)
            (div_nonneg (gaussianPDFReal_nonneg 0 1 t) hqt_pos.le)
    linarith
  have hg0b := hg_mono ⟨le_rfl, hb0⟩ ⟨hb0, le_rfl⟩ hb0
  have hg0 : g 0 = 1 := by
    dsimp [g]
    rw [sub_zero, div_self hqt_pos.ne', mul_zero, sub_zero]
  rw [hg0] at hg0b
  dsimp [g, c] at hg0b
  linarith [show b * (t + 1) / (2 * Real.sqrt (Real.exp 1)) =
    (t + 1) / (2 * Real.sqrt (Real.exp 1)) * b by ring]

/-- Part (b) of Lemma `lemma:gaussian-cdf-ratio`: for `0 ≤ b` and `b ≤ t`,
`(1 / √2) * exp(t * b / 2) ≤ (1 - Φ(t - b)) / (1 - Φ(t))`. -/
lemma gaussian_cdf_ratio_b {t b : ℝ} (hb0 : 0 ≤ b) (hbt : b ≤ t) :
    (1 / Real.sqrt 2) * Real.exp (t * b / 2) ≤ gaussianQ (t - b) / gaussianQ t := by
  have ht0 : 0 ≤ t := hb0.trans hbt
  have htb0 : 0 ≤ t - b := sub_nonneg.mpr hbt
  have hlo := (mills_ratio_bounds_nonneg htb0).1
  have hhi := (mills_ratio_bounds_nonneg ht0).2
  have hqt_pos : 0 < gaussianQ t := gaussianQ_pos t
  have hφt_pos : 0 < gaussianPDFReal 0 1 t := gaussianPDFReal_pos 0 1 t one_ne_zero
  have hden1 : 0 < t - b + Real.sqrt (4 + (t - b) ^ 2) := by positivity
  have hden2 : 0 < t + Real.sqrt (2 + t ^ 2) := by positivity
  have hden_le : t - b + Real.sqrt (4 + (t - b) ^ 2) ≤ t + Real.sqrt (4 + t ^ 2) := by
    have hsq_le : (t - b) ^ 2 ≤ t ^ 2 := by
      have : (t - b) ^ 2 - t ^ 2 = -b * (2 * t - b) := by ring
      nlinarith
    exact add_le_add (by linarith) (Real.sqrt_le_sqrt (by linarith))
  have hsqrt2 : t + Real.sqrt (4 + t ^ 2) ≤ Real.sqrt 2 * (t + Real.sqrt (2 + t ^ 2)) := by
    have h1 : t ≤ Real.sqrt 2 * t := by
      have hle : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      nlinarith
    have h2 : Real.sqrt (4 + t ^ 2) ≤ Real.sqrt 2 * Real.sqrt (2 + t ^ 2) := by
      rw [← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
    linarith
  have hfrac_den : 1 / Real.sqrt 2 ≤
      (t + Real.sqrt (2 + t ^ 2)) / (t - b + Real.sqrt (4 + (t - b) ^ 2)) := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr two_pos) hden1, one_mul]
    exact hden_le.trans (hsqrt2.trans_eq (mul_comm _ _))
  have hfrac_φ :
      Real.exp (t * b / 2) ≤ gaussianPDFReal 0 1 (t - b) / gaussianPDFReal 0 1 t := by
    have harg : t * b / 2 ≤ t * b - b ^ 2 / 2 := by nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hbt)]
    have hr :
        gaussianPDFReal 0 1 (t - b) / gaussianPDFReal 0 1 t = Real.exp (t * b - b ^ 2 / 2) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        TauCeti.Probability.gaussianPDFReal_zero_one, mul_div_mul_left _ _ (by positivity),
        ← Real.exp_sub]
      congr 1; ring
    rw [hr]
    exact Real.exp_le_exp.mpr harg
  calc
    (1 / Real.sqrt 2) * Real.exp (t * b / 2)
      ≤ ((t + Real.sqrt (2 + t ^ 2)) / (t - b + Real.sqrt (4 + (t - b) ^ 2))) *
          (gaussianPDFReal 0 1 (t - b) / gaussianPDFReal 0 1 t) :=
        mul_le_mul hfrac_den hfrac_φ (Real.exp_pos _).le (by positivity)
    _ = (2 * gaussianPDFReal 0 1 (t - b) / (t - b + Real.sqrt (4 + (t - b) ^ 2))) /
          (2 * gaussianPDFReal 0 1 t / (t + Real.sqrt (2 + t ^ 2))) := by
        field_simp [hden1.ne', hden2.ne', hφt_pos.ne']
    _ ≤ gaussianQ (t - b) / gaussianQ t :=
        div_le_div₀ (gaussianQ_pos (t - b)).le hlo hqt_pos hhi

end MillsAndCdfRatio

end Papers.arxiv_2609_28336
