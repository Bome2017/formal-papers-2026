module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, "On the Constant and Extremal
   Function for Weighted Hardy Inequality in $L_p$", arXiv:2606.09067,
   https://arxiv.org/abs/2606.09067. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2606_09067.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lower-Bound Extremal Function Analysis and Pointwise Kernel Estimate

Positivity, admissibility, antiderivative, weighted-power derivative, differential inequality
(Lemma 3.2), and lower-bound kernel inequality for the almost extremal function $f^*$ from
Section 3 of Ivan Gadjev, *On the Constant and Extremal Function for Weighted Hardy Inequality in
$L_p$* (`arXiv:2606.09067`).

## Main declarations

- `Papers.arxiv_2606_09067.lowerStarConst`: the unscaled lower-bound constant
  $c_1^*(p, \epsilon)$ satisfying $c_1(p, \epsilon) = \pi^2 c_1^*(p, \epsilon)$.
- `Papers.arxiv_2606_09067.extremalFun_pos`,
  `Papers.arxiv_2606_09067.extremalFun_right_eq_zero`,
  `Papers.arxiv_2606_09067.isAdmissibleHardy_extremalFun`,
  `Papers.arxiv_2606_09067.hardyRHS_extremalFun_pos`,
  `Papers.arxiv_2606_09067.integral_extremalFun`: Remark 3.1 and the exact antiderivative of
  $f^*$ on $[1, b]$.
- `Papers.arxiv_2606_09067.hasDerivAt_weighted_extremalFun`,
  `Papers.arxiv_2606_09067.lemma_3_2`: explicit formula for $[x^\epsilon (f^*(x))^{p-1}]'$ and
  the differential lower bound of Lemma 3.2.
- `Papers.arxiv_2606_09067.lowerKernel_extremalFun_ge`: pointwise lower bound on the integral
  kernel $M(t) t^\epsilon (f^*(t))^{p-1}$ for $t \in (1, b)$.

## Source correspondence

- Section 3, Remark 3.1: `extremalFun_pos`, `extremalFun_right_eq_zero`,
  `isAdmissibleHardy_extremalFun`, `hardyRHS_extremalFun_pos`, `integral_extremalFun`.
- Lemma 3.2: `lowerStarConst`,
  `hasDerivAt_weighted_extremalFun`, `lemma_3_2`.
- Section 3 kernel estimate: `lowerKernel_extremalFun_ge`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_09067

open MeasureTheory Set Real Filter Topology

public section

/-- Unscaled lower-bound constant $c_1^*(p, \epsilon)$ from Section 3 and Lemma 3.2. -/
@[expose] noncomputable def lowerStarConst (p ε : ℝ) : ℝ :=
  if p ≤ 3 then betaParam p ε ^ 2 * (p - 7 / 8)
  else betaParam p ε ^ 2 * (2 * p ^ 2 - 4 * p + 1)

theorem lowerStarConst_def (p ε : ℝ) :
    lowerStarConst p ε =
      if p ≤ 3 then betaParam p ε ^ 2 * (p - 7 / 8)
      else betaParam p ε ^ 2 * (2 * p ^ 2 - 4 * p + 1) := rfl

lemma lowerRateConst_eq_pi_sq_mul_lowerStarConst (p ε : ℝ) :
    lowerRateConst p ε = Real.pi ^ 2 * lowerStarConst p ε := by
  rw [lowerRateConst_def, lowerStarConst_def]
  split_ifs <;> ring

lemma lowerStarConst_pos {p ε : ℝ} (hp : 2 ≤ p) (hε : ε < p - 1) : 0 < lowerStarConst p ε := by
  rw [lowerStarConst_def]
  have hβ : 0 < betaParam p ε := betaParam_pos (by linarith) hε
  split_ifs with hp3
  · have : 0 < p - 7 / 8 := by linarith
    positivity
  · have : 0 < 2 * p ^ 2 - 4 * p + 1 := by nlinarith
    positivity

private lemma one_lt_thresholdRatio {p ε : ℝ} (hp : 2 ≤ p) (hε : ε < p - 1) :
    1 < thresholdRatio p ε := by
  rw [thresholdRatio_def, Real.one_lt_exp_iff]
  have hβ : 0 < betaParam p ε := betaParam_pos (by linarith) hε
  have hp1 : 0 < p - 1 := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  positivity

private lemma eigenFreq_mul_log_mem_Ioo {a b p ε : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 1 < p) (hε : ε < p - 1) :
    eigenFreq a b p ε * Real.log (b / a) ∈ Ioo (Real.pi / 2) Real.pi := by
  have hspec := eigenFreq_spec ha hab hp hε
  have hlog : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  refine ⟨?_, (lt_div_iff₀ hlog).mp hspec.1.2⟩
  have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.log (b / a))).mp hspec.1.1
  linarith

/-! ### Remark 3.1: Positivity, Admissibility, and Antiderivative of $f^*$ -/

private lemma trig_combo_pos_of_mem_Ico {A θb θ : ℝ} (hA : 0 < A)
    (hθb : θb ∈ Ioo (Real.pi / 2) Real.pi) (htan : Real.tan θb + A = 0)
    (hθ : θ ∈ Ico 0 θb) : 0 < A * Real.cos θ + Real.sin θ := by
  by_cases hle : θ ≤ Real.pi / 2
  · have hcos_nonneg : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hle⟩
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
    · simp [hA]
    · have hlt_pi : θ < Real.pi := lt_of_le_of_lt hle (half_lt_self Real.pi_pos)
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hlt_pi
      nlinarith
  · push Not at hle
    have hcos_b : Real.cos θb < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hθb.1 (by linarith [Real.pi_pos, hθb.2])
    have hb_zero : A * Real.cos θb + Real.sin θb = 0 := by
      rw [Real.tan_eq_sin_div_cos] at htan
      have hmul := congrArg (· * Real.cos θb) htan
      rw [zero_mul, add_mul, div_mul_cancel₀ _ hcos_b.ne] at hmul
      linarith
    let φ : ℝ → ℝ := fun t => A * Real.cos t + Real.sin t
    have hcont : Continuous φ :=
      (continuous_const.mul Real.continuous_cos).add Real.continuous_sin
    have hanti : StrictAntiOn φ (Icc (Real.pi / 2) Real.pi) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun t ht => ?_
      rw [interior_Icc] at ht
      have hder : HasDerivAt φ (A * (-Real.sin t) + Real.cos t) t :=
        ((Real.hasDerivAt_cos t).const_mul A).add (Real.hasDerivAt_sin t)
      rw [hder.deriv]
      have ht_pos : 0 < t := lt_trans (half_pos Real.pi_pos) ht.1
      have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos ht.2
      have hcos_t : Real.cos t < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [Real.pi_pos, ht.2])
      nlinarith
    have hmem1 : θ ∈ Icc (Real.pi / 2) Real.pi := ⟨le_of_lt hle, le_of_lt (lt_trans hθ.2 hθb.2)⟩
    have hmem2 : θb ∈ Icc (Real.pi / 2) Real.pi := ⟨le_of_lt hθb.1, le_of_lt hθb.2⟩
    have hgt : φ θb < φ θ := hanti hmem1 hmem2 hθ.2
    linarith

/-- Positivity of $f^*(x)$ on $[a, b)$ (Remark 3.1). -/
theorem extremalFun_pos {a b p ε x : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 1 < p) (hε : ε < p - 1) (hx : x ∈ Ico a b) :
    0 < extremalFun a b p ε x := by
  rw [extremalFun_def]
  have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
  have hrpow : 0 < x ^ (-(1 + ε) / p) := Real.rpow_pos_of_pos hx_pos _
  have hα : 0 < eigenFreq a b p ε := eigenFreq_pos ha hab hp hε
  have hβ : 0 < betaParam p ε := betaParam_pos hp hε
  have hspec := eigenFreq_spec ha hab hp hε
  have hθb := eigenFreq_mul_log_mem_Ioo ha hab hp hε
  have hxa_ge : 1 ≤ x / a := (one_le_div ha).mpr hx.1
  have hxa_lt : x / a < b / a := (div_lt_div_iff_of_pos_right ha).mpr hx.2
  have hxa_pos : 0 < x / a := div_pos hx_pos ha
  have hlog_nonneg : 0 ≤ Real.log (x / a) := Real.log_nonneg hxa_ge
  have hlog_lt : Real.log (x / a) < Real.log (b / a) := Real.log_lt_log hxa_pos hxa_lt
  have hθ : eigenFreq a b p ε * Real.log (x / a) ∈ Ico 0 (eigenFreq a b p ε * Real.log (b / a)) :=
    ⟨mul_nonneg (le_of_lt hα) hlog_nonneg, mul_lt_mul_of_pos_left hlog_lt hα⟩
  have htrig := trig_combo_pos_of_mem_Ico (mul_pos hα hβ) hθb (by linarith [hspec.2]) hθ
  exact mul_pos hrpow htrig

/-- Vanishing of $f^*(x)$ at the right endpoint $x = b$ (Remark 3.1). -/
theorem extremalFun_right_eq_zero {a b p ε : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 1 < p) (hε : ε < p - 1) :
    extremalFun a b p ε b = 0 := by
  rw [extremalFun_def]
  have hspec := eigenFreq_spec ha hab hp hε
  have hθb := eigenFreq_mul_log_mem_Ioo ha hab hp hε
  have hcos_b : Real.cos (eigenFreq a b p ε * Real.log (b / a)) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hθb.1 (by linarith [Real.pi_pos, hθb.2])
  have htan := hspec.2
  rw [Real.tan_eq_sin_div_cos] at htan
  have hmul := congrArg (· * Real.cos (eigenFreq a b p ε * Real.log (b / a))) htan
  rw [zero_mul, add_mul, div_mul_cancel₀ _ hcos_b.ne] at hmul
  have hzero : eigenFreq a b p ε * betaParam p ε *
      Real.cos (eigenFreq a b p ε * Real.log (b / a)) +
      Real.sin (eigenFreq a b p ε * Real.log (b / a)) = 0 := by linarith
  rw [hzero, mul_zero]

private lemma continuousOn_extremalFun {a b p ε : ℝ} (ha : 0 < a) :
    ContinuousOn (extremalFun a b p ε) (Ioi 0) := by
  have h1 : ContinuousOn (fun x : ℝ => x ^ (-(1 + ε) / p)) (Ioi 0) :=
    continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
  have hdiv : ContinuousOn (fun x : ℝ => x / a) (Ioi 0) := continuousOn_id.div_const a
  have hlog : ContinuousOn (fun x : ℝ => Real.log (x / a)) (Ioi 0) :=
    Real.continuousOn_log.comp hdiv fun x hx => ne_of_gt (div_pos hx ha)
  have harg : ContinuousOn (fun x : ℝ => eigenFreq a b p ε * Real.log (x / a)) (Ioi 0) :=
    continuousOn_const.mul hlog
  have htrig : ContinuousOn
      (fun x : ℝ => eigenFreq a b p ε * betaParam p ε *
        Real.cos (eigenFreq a b p ε * Real.log (x / a)) +
        Real.sin (eigenFreq a b p ε * Real.log (x / a))) (Ioi 0) :=
    (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn harg)).add
      (Real.continuous_sin.comp_continuousOn harg)
  have heq : EqOn (extremalFun a b p ε)
      (fun x : ℝ => x ^ (-(1 + ε) / p) *
        (eigenFreq a b p ε * betaParam p ε *
          Real.cos (eigenFreq a b p ε * Real.log (x / a)) +
          Real.sin (eigenFreq a b p ε * Real.log (x / a)))) (Ioi 0) :=
    fun x _ => extremalFun_def a b p ε x
  exact (h1.mul htrig).congr heq

/-- Admissibility of $f^*$ on $(a, b)$ (Remark 3.1). -/
theorem isAdmissibleHardy_extremalFun {a b p ε : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 1 < p) (hε : ε < p - 1) :
    IsAdmissibleHardy a b p ε (extremalFun a b p ε) := by
  rw [isAdmissibleHardy_iff]
  have hcont_f : ContinuousOn (extremalFun a b p ε) (Ioi 0) := continuousOn_extremalFun ha
  have hsub_oo : Ioo a b ⊆ Ioi 0 := fun x hx => lt_trans ha hx.1
  have hsub_cc : Icc a b ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le ha hx.1
  refine ⟨(hcont_f.mono hsub_oo).aestronglyMeasurable measurableSet_Ioo, ?_, ?_⟩
  · intro x hx
    exact le_of_lt (extremalFun_pos ha hab hp hε ⟨le_of_lt hx.1, hx.2⟩)
  · have hcont_pow : ContinuousOn (fun x : ℝ => (extremalFun a b p ε x) ^ p) (Icc a b) :=
      (hcont_f.mono hsub_cc).rpow_const fun _ _ => Or.inr (by linarith)
    have hcont_wt : ContinuousOn (fun x : ℝ => x ^ ε) (Icc a b) :=
      continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (lt_of_lt_of_le ha hx.1))
    exact ((hcont_pow.mul hcont_wt).integrableOn_Icc).mono_set Ioo_subset_Icc_self

/-- Strict positivity of $\int_a^b f^*(x)^p x^\epsilon\,dx$ (Remark 3.1). -/
theorem hardyRHS_extremalFun_pos {a b p ε : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 1 < p) (hε : ε < p - 1) :
    0 < hardyRHS a b p ε (extremalFun a b p ε) := by
  rw [hardyRHS_def]
  have hadm := isAdmissibleHardy_extremalFun ha hab hp hε
  rw [isAdmissibleHardy_iff] at hadm
  have hpos : ∀ x ∈ Ioo a b, 0 < (extremalFun a b p ε x) ^ p * x ^ ε := by
    intro x hx
    have hf : 0 < extremalFun a b p ε x := extremalFun_pos ha hab hp hε ⟨le_of_lt hx.1, hx.2⟩
    have hx_pos : 0 < x := lt_trans ha hx.1
    exact mul_pos (Real.rpow_pos_of_pos hf p) (Real.rpow_pos_of_pos hx_pos ε)
  have hae : 0 ≤ᵐ[volume.restrict (Ioo a b)]
      fun x => (extremalFun a b p ε x) ^ p * x ^ ε :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => le_of_lt (hpos x hx)
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hae hadm.2.2]
  have hsub : Ioo a b ⊆
      Function.support (fun x => (extremalFun a b p ε x) ^ p * x ^ ε) ∩ Ioo a b :=
    fun x hx => ⟨ne_of_gt (hpos x hx), hx⟩
  exact lt_of_lt_of_le (by simp [hab]) (measure_mono hsub)

/-- Exact antiderivative $\int_1^x f^*(u)\,du = \beta x^{1/\beta}\sin(\alpha\ln x)$ for
$x \in [1, b]$ (Section 3). -/
theorem integral_extremalFun {b p ε x : ℝ} (_hb : 1 < b)
    (hp : 1 < p) (hε : ε < p - 1) (hx : x ∈ Icc 1 b) :
    ∫ u in Ioo 1 x, extremalFun 1 b p ε u =
      betaParam p ε * x ^ ((betaParam p ε)⁻¹) *
        Real.sin (eigenFreq 1 b p ε * Real.log x) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx1
  · simp
  · set α := eigenFreq 1 b p ε
    set β := betaParam p ε
    have hβ_pos : 0 < β := betaParam_pos hp hε
    have hβ_ne : β ≠ 0 := hβ_pos.ne'
    have hp_ne : p ≠ 0 := by linarith
    have hinv : β⁻¹ - 1 = -(1 + ε) / p := by
      rw [inv_betaParam hp_ne]
      ring
    let F : ℝ → ℝ := fun u => β * u ^ β⁻¹ * Real.sin (α * Real.log u)
    have hderiv : ∀ u ∈ Ioo 1 x, HasDerivAt F (extremalFun 1 b p ε u) u := by
      intro u hu
      have hu_pos : 0 < u := lt_trans zero_lt_one hu.1
      have hu_ne : u ≠ 0 := hu_pos.ne'
      have h1 : HasDerivAt (fun t : ℝ => t ^ β⁻¹) (β⁻¹ * u ^ (β⁻¹ - 1)) u := by
        simpa using Real.hasDerivAt_rpow_const (Or.inl hu_ne)
      have h2 : HasDerivAt (fun t : ℝ => α * Real.log t) (α * u⁻¹) u :=
        (Real.hasDerivAt_log hu_ne).const_mul α
      have h3 : HasDerivAt (fun t : ℝ => Real.sin (α * Real.log t))
          (Real.cos (α * Real.log u) * (α * u⁻¹)) u :=
        h2.sin
      have h4 : HasDerivAt F
          (β * (β⁻¹ * u ^ (β⁻¹ - 1)) * Real.sin (α * Real.log u) +
            β * u ^ β⁻¹ * (Real.cos (α * Real.log u) * (α * u⁻¹))) u :=
        (h1.const_mul β).mul h3
      have hval : β * (β⁻¹ * u ^ (β⁻¹ - 1)) * Real.sin (α * Real.log u) +
          β * u ^ β⁻¹ * (Real.cos (α * Real.log u) * (α * u⁻¹)) =
          extremalFun 1 b p ε u := by
        rw [extremalFun_def, div_one]
        have hr1 : β * (β⁻¹ * u ^ (β⁻¹ - 1)) = u ^ (-(1 + ε) / p) := by
          rw [← mul_assoc, mul_inv_cancel₀ hβ_ne, one_mul, hinv]
        have hr2 : u ^ β⁻¹ * u⁻¹ = u ^ (-(1 + ε) / p) := by
          rw [← Real.rpow_neg_one u, ← Real.rpow_add hu_pos, ← sub_eq_add_neg, hinv]
        calc
          β * (β⁻¹ * u ^ (β⁻¹ - 1)) * Real.sin (α * Real.log u) +
              β * u ^ β⁻¹ * (Real.cos (α * Real.log u) * (α * u⁻¹))
            = u ^ (-(1 + ε) / p) * Real.sin (α * Real.log u) +
                α * β * (u ^ β⁻¹ * u⁻¹) * Real.cos (α * Real.log u) := by
              rw [hr1]
              ring
          _ = u ^ (-(1 + ε) / p) *
                (α * β * Real.cos (α * Real.log u) + Real.sin (α * Real.log u)) := by
              rw [hr2]
              ring
      exact hval ▸ h4
    have hcont_F : ContinuousOn F (Icc 1 x) := by
      have hc1 : ContinuousOn (fun u : ℝ => β * u ^ β⁻¹) (Icc 1 x) :=
        continuousOn_const.mul (continuousOn_id.rpow_const fun u (hu : u ∈ Icc 1 x) =>
          Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1)))
      have hc2 : ContinuousOn (fun u : ℝ => Real.sin (α * Real.log u)) (Icc 1 x) :=
        Real.continuous_sin.comp_continuousOn
          (continuousOn_const.mul (Real.continuousOn_log.mono fun u (hu : u ∈ Icc 1 x) =>
            ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1)))
      exact hc1.mul hc2
    have hint : IntervalIntegrable (extremalFun 1 b p ε) volume 1 x :=
      ((continuousOn_extremalFun zero_lt_one).mono
        (fun u (hu : u ∈ Icc 1 x) => lt_of_lt_of_le zero_lt_one hu.1)).intervalIntegrable_of_Icc
        (le_of_lt hx1)
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt hx1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hx1) hcont_F hderiv hint]
    simp [F]

/-! ### Derivative Formula and Lemma 3.2 -/

private lemma weighted_extremalFun_eq {b p ε t : ℝ} (hp : 1 < p) (ht : 0 < t)
    (hh : 0 < eigenFreq 1 b p ε * betaParam p ε * Real.cos (eigenFreq 1 b p ε * Real.log t) +
      Real.sin (eigenFreq 1 b p ε * Real.log t)) :
    t ^ ε * (extremalFun 1 b p ε t) ^ (p - 1) =
      t ^ (-(betaParam p ε)⁻¹) *
        (eigenFreq 1 b p ε * betaParam p ε * Real.cos (eigenFreq 1 b p ε * Real.log t) +
          Real.sin (eigenFreq 1 b p ε * Real.log t)) ^ (p - 1) := by
  rw [extremalFun_def, div_one]
  rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos ht _)) (le_of_lt hh),
    ← Real.rpow_mul (le_of_lt ht), ← mul_assoc, ← Real.rpow_add ht]
  congr 2
  rw [inv_betaParam (by linarith : p ≠ 0)]
  field_simp
  ring

/-- Derivative formula for $x^\epsilon (f^*(x))^{p-1}$ on $[1, b)$ (Lemma 3.2). -/
theorem hasDerivAt_weighted_extremalFun {b p ε x : ℝ} (hb : 1 < b)
    (hp : 2 ≤ p) (hε : ε < p - 1) (hx : x ∈ Ico 1 b) :
    HasDerivAt (fun t => t ^ ε * (extremalFun 1 b p ε t) ^ (p - 1))
      ((betaParam p ε)⁻¹ * x ^ (-(1 + (betaParam p ε)⁻¹)) *
        (eigenFreq 1 b p ε * betaParam p ε *
            Real.cos (eigenFreq 1 b p ε * Real.log x) +
          Real.sin (eigenFreq 1 b p ε * Real.log x)) ^ (p - 2) *
        (eigenFreq 1 b p ε * betaParam p ε * (p - 2) *
            Real.cos (eigenFreq 1 b p ε * Real.log x) -
          (1 + eigenFreq 1 b p ε ^ 2 * betaParam p ε ^ 2 * (p - 1)) *
            Real.sin (eigenFreq 1 b p ε * Real.log x)))
      x := by
  set α := eigenFreq 1 b p ε
  set β := betaParam p ε
  have hp1 : 1 < p := by linarith
  have hβ_pos : 0 < β := betaParam_pos hp1 hε
  have hβ_ne : β ≠ 0 := hβ_pos.ne'
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have hx_ne : x ≠ 0 := hx_pos.ne'
  let h : ℝ → ℝ := fun t => α * β * Real.cos (α * Real.log t) + Real.sin (α * Real.log t)
  have hf_pos : 0 < extremalFun 1 b p ε x := extremalFun_pos zero_lt_one hb hp1 hε hx
  have hhx : 0 < h x := by
    rw [extremalFun_def, div_one] at hf_pos
    exact pos_of_mul_pos_right hf_pos (le_of_lt (Real.rpow_pos_of_pos hx_pos _))
  have hcont_h : ContinuousOn h (Ioi 0) := by
    have hlog : ContinuousOn (fun t : ℝ => α * Real.log t) (Ioi 0) :=
      continuousOn_const.mul (Real.continuousOn_log.mono fun t (ht : t ∈ Ioi 0) => ht.ne')
    exact (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hlog)).add
      (Real.continuous_sin.comp_continuousOn hlog)
  have hev_pos : ∀ᶠ t in 𝓝 x, 0 < t ∧ 0 < h t := by
    have h1 : ∀ᶠ t in 𝓝 x, 0 < t := Ioi_mem_nhds hx_pos
    have h2 : ContinuousAt h x := hcont_h.continuousAt (Ioi_mem_nhds hx_pos)
    exact h1.and (h2.eventually (Ioi_mem_nhds hhx))
  have hev_eq : (fun t => t ^ ε * (extremalFun 1 b p ε t) ^ (p - 1)) =ᶠ[𝓝 x]
      (fun t => t ^ (-β⁻¹) * (h t) ^ (p - 1)) :=
    hev_pos.mono fun t ht => weighted_extremalFun_eq hp1 ht.1 ht.2
  have hd_pow : HasDerivAt (fun t : ℝ => t ^ (-β⁻¹)) (-β⁻¹ * x ^ (-β⁻¹ - 1)) x := by
    convert Real.hasDerivAt_rpow_const (Or.inl hx_ne) using 1
  have hd_arg : HasDerivAt (fun t : ℝ => α * Real.log t) (α * x⁻¹) x :=
    (Real.hasDerivAt_log hx_ne).const_mul α
  have hd_h : HasDerivAt h
      (α * β * (-Real.sin (α * Real.log x) * (α * x⁻¹)) +
        Real.cos (α * Real.log x) * (α * x⁻¹)) x :=
    (hd_arg.cos.const_mul (α * β)).add hd_arg.sin
  have hd_hp : HasDerivAt (fun t : ℝ => (h t) ^ (p - 1))
      ((p - 1) * (h x) ^ (p - 1 - 1) *
        (α * β * (-Real.sin (α * Real.log x) * (α * x⁻¹)) +
          Real.cos (α * Real.log x) * (α * x⁻¹))) x := by
    convert hd_h.rpow_const (Or.inl hhx.ne') using 1
    ring
  have hd_prod : HasDerivAt (fun t => t ^ (-β⁻¹) * (h t) ^ (p - 1))
      ((-β⁻¹ * x ^ (-β⁻¹ - 1)) * (h x) ^ (p - 1) +
        x ^ (-β⁻¹) * ((p - 1) * (h x) ^ (p - 1 - 1) *
          (α * β * (-Real.sin (α * Real.log x) * (α * x⁻¹)) +
            Real.cos (α * Real.log x) * (α * x⁻¹)))) x :=
    hd_pow.mul hd_hp
  have hval : (-β⁻¹ * x ^ (-β⁻¹ - 1)) * (h x) ^ (p - 1) +
      x ^ (-β⁻¹) * ((p - 1) * (h x) ^ (p - 1 - 1) *
        (α * β * (-Real.sin (α * Real.log x) * (α * x⁻¹)) +
          Real.cos (α * Real.log x) * (α * x⁻¹))) =
      β⁻¹ * x ^ (-(1 + β⁻¹)) * (h x) ^ (p - 2) *
        (α * β * (p - 2) * Real.cos (α * Real.log x) -
          (1 + α ^ 2 * β ^ 2 * (p - 1)) * Real.sin (α * Real.log x)) := by
    have hexp1 : -β⁻¹ - 1 = -(1 + β⁻¹) := by ring
    have hexp2 : p - 1 - 1 = p - 2 := by ring
    have hpow_h : (h x) ^ (p - 1) = (h x) ^ (p - 2) * h x := by
      have : p - 1 = (p - 2) + 1 := by ring
      rw [this, Real.rpow_add hhx, Real.rpow_one]
    have hpow_x : x ^ (-β⁻¹) * x⁻¹ = x ^ (-(1 + β⁻¹)) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx_pos, ← sub_eq_add_neg, ← hexp1]
    have hα_eq : α = β⁻¹ * (α * β) := by
      rw [mul_left_comm, inv_mul_cancel₀ hβ_ne, mul_one]
    rw [hexp1, hexp2, hpow_h]
    calc
      -β⁻¹ * x ^ (-(1 + β⁻¹)) * ((h x) ^ (p - 2) * h x) +
          x ^ (-β⁻¹) * ((p - 1) * (h x) ^ (p - 2) *
            (α * β * (-Real.sin (α * Real.log x) * (α * x⁻¹)) +
              Real.cos (α * Real.log x) * (α * x⁻¹)))
        = -β⁻¹ * x ^ (-(1 + β⁻¹)) * ((h x) ^ (p - 2) * h x) +
            (x ^ (-β⁻¹) * x⁻¹) * ((p - 1) * (h x) ^ (p - 2) *
              (α * (Real.cos (α * Real.log x) - α * β * Real.sin (α * Real.log x)))) := by
            ring
      _ = -β⁻¹ * x ^ (-(1 + β⁻¹)) * ((h x) ^ (p - 2) * h x) +
            x ^ (-(1 + β⁻¹)) * ((p - 1) * (h x) ^ (p - 2) *
              (β⁻¹ * (α * β) *
                (Real.cos (α * Real.log x) - α * β * Real.sin (α * Real.log x)))) := by
            rw [hpow_x, ← hα_eq]
      _ = β⁻¹ * x ^ (-(1 + β⁻¹)) * (h x) ^ (p - 2) *
            (-h x + α * β * (p - 1) *
              (Real.cos (α * Real.log x) - α * β * Real.sin (α * Real.log x))) := by
            ring
      _ = β⁻¹ * x ^ (-(1 + β⁻¹)) * (h x) ^ (p - 2) *
            (α * β * (p - 2) * Real.cos (α * Real.log x) -
              (1 + α ^ 2 * β ^ 2 * (p - 1)) * Real.sin (α * Real.log x)) := by
            dsimp [h]
            ring
  exact (hval ▸ hd_prod).congr_of_eventuallyEq hev_eq

private lemma bernoulli_rpow_ge {r s : ℝ} (hr : 1 ≤ r) (hs : -1 ≤ s) :
    1 + r * s ≤ (1 + s) ^ r := by
  by_cases hle : 1 + r * s ≤ 0
  · exact le_trans hle (Real.rpow_nonneg (by linarith) r)
  · push Not at hle
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have hq0 : 0 ≤ 1 / r := by positivity
    have hq1 : 1 / r ≤ 1 := (div_le_one hr_pos).mpr hr
    have hconv := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ r * s) hq0 hq1
    have hq_simp : 1 + (1 / r) * (r * s) = 1 + s := by
      field_simp [hr_pos.ne']
    rw [hq_simp] at hconv
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hle) _) hconv (le_of_lt hr_pos)
    rwa [← Real.rpow_mul (le_of_lt hle), one_div_mul_cancel hr_pos.ne', Real.rpow_one] at hpow

private lemma eigenFreq_sq_bound {b p ε : ℝ} (hp : 2 ≤ p) (hε : ε < p - 1)
    (hb : thresholdRatio p ε < b) :
    eigenFreq 1 b p ε ^ 2 * betaParam p ε ^ 2 * (p - 1) < 1 / (2 * (p - 1)) := by
  have hb1 : 1 < b := lt_trans (one_lt_thresholdRatio hp hε) hb
  have hβ : 0 < betaParam p ε := betaParam_pos (by linarith) hε
  have hp1 : 0 < p - 1 := by linarith
  have hspec := eigenFreq_spec zero_lt_one hb1 (by linarith) hε
  have hα_pos : 0 < eigenFreq 1 b p ε := eigenFreq_pos zero_lt_one hb1 (by linarith) hε
  have hlog_gt : Real.sqrt 2 * Real.pi * betaParam p ε * (p - 1) < Real.log b := by
    rw [thresholdRatio_def] at hb
    exact (Real.lt_log_iff_exp_lt (lt_trans zero_lt_one hb1)).mpr hb
  have hlog_pos : 0 < Real.log b := Real.log_pos hb1
  have hα_lt : eigenFreq 1 b p ε < Real.pi / Real.log b := by
    simpa [div_one] using hspec.1.2
  have hprod_lt : eigenFreq 1 b p ε * betaParam p ε * (p - 1) < 1 / Real.sqrt 2 := by
    have h1 : eigenFreq 1 b p ε * betaParam p ε * (p - 1) <
        (Real.pi / Real.log b) * betaParam p ε * (p - 1) := by
      have : 0 < betaParam p ε * (p - 1) := mul_pos hβ hp1
      nlinarith
    have h2 : (Real.pi / Real.log b) * betaParam p ε * (p - 1) <
        (Real.pi / (Real.sqrt 2 * Real.pi * betaParam p ε * (p - 1))) *
          betaParam p ε * (p - 1) := by
      have hdiv : Real.pi / Real.log b <
          Real.pi / (Real.sqrt 2 * Real.pi * betaParam p ε * (p - 1)) :=
        div_lt_div_of_pos_left Real.pi_pos (by positivity) hlog_gt
      have : 0 < betaParam p ε * (p - 1) := mul_pos hβ hp1
      nlinarith
    have h3 : (Real.pi / (Real.sqrt 2 * Real.pi * betaParam p ε * (p - 1))) *
        betaParam p ε * (p - 1) = 1 / Real.sqrt 2 := by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hsq_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [hpi_ne, hsq_ne, hβ.ne', hp1.ne']
    linarith
  have hprod_nonneg : 0 ≤ eigenFreq 1 b p ε * betaParam p ε * (p - 1) := by positivity
  have hsq : (eigenFreq 1 b p ε * betaParam p ε * (p - 1)) ^ 2 < (1 / Real.sqrt 2) ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hprod_nonneg, abs_of_pos (by positivity)]; exact hprod_lt)
  have hsq_two : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  rw [hsq_two] at hsq
  have hdiv := div_lt_div_of_pos_right hsq hp1
  have hlin : (eigenFreq 1 b p ε * betaParam p ε * (p - 1)) ^ 2 / (p - 1) =
      eigenFreq 1 b p ε ^ 2 * betaParam p ε ^ 2 * (p - 1) := by
    field_simp [hp1.ne']
  have hrhs : (1 / 2 : ℝ) / (p - 1) = 1 / (2 * (p - 1)) := by rw [div_div]
  linarith

private lemma lemma_3_2_case1 {b p ε x cStar : ℝ} (hb : 1 < b) (hp : 2 ≤ p) (hε : ε < p - 1)
    (hx : x ∈ Ico 1 b) (hcStar : 0 ≤ cStar)
    (hθ_ge : Real.pi / 2 ≤ eigenFreq 1 b p ε * Real.log x) :
    (eigenFreq 1 b p ε * betaParam p ε * Real.cos (eigenFreq 1 b p ε * Real.log x) +
        Real.sin (eigenFreq 1 b p ε * Real.log x)) ^ (p - 2) *
      (Real.sin (eigenFreq 1 b p ε * Real.log x) -
        (eigenFreq 1 b p ε * betaParam p ε * (p - 2) /
          (1 + eigenFreq 1 b p ε ^ 2 * betaParam p ε ^ 2 * (p - 1))) *
          Real.cos (eigenFreq 1 b p ε * Real.log x)) ≤
      (1 + cStar * eigenFreq 1 b p ε ^ 2) *
        (Real.sin (eigenFreq 1 b p ε * Real.log x)) ^ (p - 1) := by
  set α := eigenFreq 1 b p ε
  set β := betaParam p ε
  set θ := α * Real.log x
  set D := 1 + α ^ 2 * β ^ 2 * (p - 1)
  have hα : 0 < α := eigenFreq_pos zero_lt_one hb (by linarith) hε
  have hβ : 0 < β := betaParam_pos (by linarith) hε
  have hp1 : 0 < p - 1 := by linarith
  have hp2_nn : 0 ≤ p - 2 := by linarith
  have hθb := eigenFreq_mul_log_mem_Ioo zero_lt_one hb (by linarith) hε
  have hθ_lt_pi : θ < Real.pi := by
    have hlog_lt : Real.log x < Real.log (b / 1) := by
      rw [div_one]
      exact Real.log_lt_log (lt_of_lt_of_le zero_lt_one hx.1) hx.2
    exact lt_trans (mul_lt_mul_of_pos_left hlog_lt hα) hθb.2
  rcases eq_or_lt_of_le hθ_ge with hθ_eq | hθ_gt
  · have hsin1 : Real.sin θ = 1 := by rw [← hθ_eq, Real.sin_pi_div_two]
    have hcos0 : Real.cos θ = 0 := by rw [← hθ_eq, Real.cos_pi_div_two]
    rw [hsin1, hcos0]
    simp only [mul_zero, zero_add, Real.one_rpow, sub_zero, mul_one]
    nlinarith [sq_nonneg α]
  · set φ := Real.pi - θ
    have hφ_pos : 0 < φ := by dsimp [φ]; linarith
    have hφ_lt : φ < Real.pi / 2 := by dsimp [φ]; linarith
    have hsin_eq : Real.sin θ = Real.sin φ := by dsimp [φ]; rw [Real.sin_pi_sub]
    have hcos_eq : Real.cos θ = -Real.cos φ := by
      have : θ = Real.pi - φ := by dsimp [φ]; ring
      rw [this, Real.cos_pi_sub]
    have hcos_pos : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ_lt⟩
    have hsin_pos : 0 < Real.sin φ :=
      Real.sin_pos_of_pos_of_lt_pi hφ_pos (lt_trans hφ_lt (half_lt_self Real.pi_pos))
    set y := Real.tan φ
    have hy_eq : y = Real.sin φ / Real.cos φ := Real.tan_eq_sin_div_cos φ
    have hy_pos : 0 < y := by rw [hy_eq]; exact div_pos hsin_pos hcos_pos
    have hf_pos : 0 < extremalFun 1 b p ε x :=
      extremalFun_pos zero_lt_one hb (by linarith) hε hx
    have hcomb_pos : 0 < α * β * Real.cos θ + Real.sin θ := by
      rw [extremalFun_def, div_one] at hf_pos
      exact pos_of_mul_pos_right hf_pos
        (le_of_lt (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hx.1) _))
    have hy_gt : α * β < y := by
      rw [hsin_eq, hcos_eq] at hcomb_pos
      rw [hy_eq, lt_div_iff₀ hcos_pos]
      linarith
    have hy_sub_pos : 0 < y - α * β := by linarith
    have hs_nn : 0 ≤ α * β / (y - α * β) := by positivity
    have hbern := bernoulli_rpow_ge (by linarith : 1 ≤ p - 1)
      (by linarith : -1 ≤ α * β / (y - α * β))
    have hbern_mul : (y - α * β) ^ (p - 2) * (y + α * β * (p - 2)) ≤ y ^ (p - 1) := by
      have h1 : (y - α * β) ^ (p - 1) * (1 + (p - 1) * (α * β / (y - α * β))) ≤
          (y - α * β) ^ (p - 1) * (1 + α * β / (y - α * β)) ^ (p - 1) :=
        mul_le_mul_of_nonneg_left hbern (le_of_lt (Real.rpow_pos_of_pos hy_sub_pos _))
      have h2 : (y - α * β) ^ (p - 1) * (1 + α * β / (y - α * β)) ^ (p - 1) = y ^ (p - 1) := by
        rw [← Real.mul_rpow (le_of_lt hy_sub_pos) (by linarith)]
        congr 1
        field_simp [hy_sub_pos.ne']
        ring
      have h3 : (y - α * β) ^ (p - 1) * (1 + (p - 1) * (α * β / (y - α * β))) =
          (y - α * β) ^ (p - 2) * (y + α * β * (p - 2)) := by
        have hexp : p - 1 = (p - 2) + 1 := by ring
        rw [hexp, Real.rpow_add hy_sub_pos, Real.rpow_one, mul_assoc]
        congr 1
        field_simp [hy_sub_pos.ne']
        ring
      linarith
    have hD_ge_one : 1 ≤ D := by
      dsimp [D]
      have : 0 ≤ α ^ 2 * β ^ 2 * (p - 1) := by positivity
      linarith
    have hterm_le : y + α * β * (p - 2) / D ≤ y + α * β * (p - 2) := by
      have hnum_nonneg : 0 ≤ α * β * (p - 2) := by positivity
      linarith [div_le_self hnum_nonneg hD_ge_one]
    have hy_ineq : (y - α * β) ^ (p - 2) * (y + α * β * (p - 2) / D) ≤
        (1 + cStar * α ^ 2) * y ^ (p - 1) := by
      have hstep1 : (y - α * β) ^ (p - 2) * (y + α * β * (p - 2) / D) ≤
          (y - α * β) ^ (p - 2) * (y + α * β * (p - 2)) :=
        mul_le_mul_of_nonneg_left hterm_le (le_of_lt (Real.rpow_pos_of_pos hy_sub_pos _))
      have hstep2 : y ^ (p - 1) ≤ (1 + cStar * α ^ 2) * y ^ (p - 1) := by
        have : 0 ≤ cStar * α ^ 2 * y ^ (p - 1) := by positivity
        linarith
      linarith
    have hcos_p1 : 0 < (Real.cos φ) ^ (p - 1) := Real.rpow_pos_of_pos hcos_pos _
    have hscaled := mul_le_mul_of_nonneg_left hy_ineq (le_of_lt hcos_p1)
    have hlhs_eq : (Real.cos φ) ^ (p - 1) * ((y - α * β) ^ (p - 2) * (y + α * β * (p - 2) / D)) =
        (α * β * Real.cos θ + Real.sin θ) ^ (p - 2) *
          (Real.sin θ - (α * β * (p - 2) / D) * Real.cos θ) := by
      have hcos_split : (Real.cos φ) ^ (p - 1) = (Real.cos φ) ^ (p - 2) * Real.cos φ := by
        have : p - 1 = (p - 2) + 1 := by ring
        rw [this, Real.rpow_add hcos_pos, Real.rpow_one]
      have hfac1 : Real.cos φ * (y - α * β) = α * β * Real.cos θ + Real.sin θ := by
        rw [hy_eq, hsin_eq, hcos_eq]
        field_simp [hcos_pos.ne']
        ring
      have hfac2 : Real.cos φ * (y + α * β * (p - 2) / D) =
          Real.sin θ - (α * β * (p - 2) / D) * Real.cos θ := by
        rw [hy_eq, hsin_eq, hcos_eq]
        field_simp [hcos_pos.ne']
        ring
      calc
        (Real.cos φ) ^ (p - 1) * ((y - α * β) ^ (p - 2) * (y + α * β * (p - 2) / D))
          = ((Real.cos φ * (y - α * β)) ^ (p - 2)) *
              (Real.cos φ * (y + α * β * (p - 2) / D)) := by
            rw [hcos_split, Real.mul_rpow (le_of_lt hcos_pos) (le_of_lt hy_sub_pos)]
            ring
        _ = (α * β * Real.cos θ + Real.sin θ) ^ (p - 2) *
              (Real.sin θ - (α * β * (p - 2) / D) * Real.cos θ) := by
            rw [hfac1, hfac2]
    have hrhs_eq : (Real.cos φ) ^ (p - 1) * ((1 + cStar * α ^ 2) * y ^ (p - 1)) =
        (1 + cStar * α ^ 2) * (Real.sin θ) ^ (p - 1) := by
      rw [hsin_eq, mul_left_comm, ← Real.mul_rpow (le_of_lt hcos_pos) (le_of_lt hy_pos),
        hy_eq, mul_div_cancel₀ _ hcos_pos.ne']
    rwa [hlhs_eq, hrhs_eq] at hscaled

private lemma lemma_3_2_case2_1 {b p ε y : ℝ} (hp2 : 2 < p) (hp3 : p ≤ 3) (hε : ε < p - 1)
    (hb : thresholdRatio p ε < b) (hy_nn : 0 ≤ y) :
    (y + eigenFreq 1 b p ε * betaParam p ε) ^ (p - 2) *
        (y - eigenFreq 1 b p ε * betaParam p ε * (p - 2) /
          (1 + eigenFreq 1 b p ε ^ 2 * betaParam p ε ^ 2 * (p - 1))) ≤
      (1 + (betaParam p ε ^ 2 * (p - 1) / (4 * (2 * p - 1))) * eigenFreq 1 b p ε ^ 2) *
        y ^ (p - 1) := by
  set α := eigenFreq 1 b p ε
  set β := betaParam p ε
  set D := 1 + α ^ 2 * β ^ 2 * (p - 1)
  set cStar := β ^ 2 * (p - 1) / (4 * (2 * p - 1))
  have hb1 : 1 < b := lt_trans (one_lt_thresholdRatio (by linarith) hε) hb
  have hα : 0 < α := eigenFreq_pos zero_lt_one hb1 (by linarith) hε
  have hβ : 0 < β := betaParam_pos (by linarith) hε
  have hp1 : 0 < p - 1 := by linarith
  have hp2_pos : 0 < p - 2 := by linarith
  have hp21_pos : 0 < 2 * p - 1 := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hcStar : 0 < cStar := by dsimp [cStar]; positivity
  by_cases hy_le : y ≤ α * β * (p - 2) / D
  · have hnonpos : y - α * β * (p - 2) / D ≤ 0 := sub_nonpos.mpr hy_le
    have hpow_nn : 0 ≤ (y + α * β) ^ (p - 2) := Real.rpow_nonneg (by positivity) _
    have hrhs_nn : 0 ≤ (1 + cStar * α ^ 2) * y ^ (p - 1) := by positivity
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hpow_nn hnonpos) hrhs_nn
  · push Not at hy_le
    have hy : 0 < y := lt_of_le_of_lt (by positivity) hy_le
    have hratio_nn : 0 ≤ α * β / y := by positivity
    have hbern := rpow_one_add_le_one_add_mul_self
      (by linarith : -1 ≤ α * β / y) (le_of_lt hp2_pos) (by linarith : p - 2 ≤ 1)
    have hfactor_pos : 0 < 1 - (α * β * (p - 2) / D) * (1 / y) := by
      rw [sub_pos, div_mul_div_comm, mul_one, div_lt_one (mul_pos hD hy)]
      linarith [(div_lt_iff₀ hD).mp hy_le]
    have hmul1 : (1 + α * β / y) ^ (p - 2) * (1 - (α * β * (p - 2) / D) * (1 / y)) ≤
        (1 + (p - 2) * (α * β / y)) * (1 - (α * β * (p - 2) / D) * (1 / y)) :=
      mul_le_mul_of_nonneg_right hbern (le_of_lt hfactor_pos)
    have hsq_lt := eigenFreq_sq_bound (by linarith) hε hb
    have hfrac_lt : α ^ 2 * β ^ 2 * (p - 1) / D < 1 / (2 * p - 1) := by
      have heq1 : α ^ 2 * β ^ 2 * (p - 1) / D = 1 - 1 / D := by
        rw [div_eq_iff hD.ne']
        dsimp [D]
        field_simp [hD.ne']
        ring
      have hD_lt : D < 1 + 1 / (2 * (p - 1)) := by
        dsimp [D]
        linarith
      have hinv_lt : 1 / (1 + 1 / (2 * (p - 1))) < 1 / D :=
        one_div_lt_one_div_of_lt hD hD_lt
      have heq2 : 1 - 1 / (1 + 1 / (2 * (p - 1))) = 1 / (2 * p - 1) := by
        have hden : 0 < 1 + 1 / (2 * (p - 1)) := by positivity
        rw [eq_comm, div_eq_iff hp21_pos.ne']
        field_simp [hp1.ne', hden.ne']
        ring
      linarith
    have hcStar_ge : (β ^ 2 * (p - 1) / 4) * (α ^ 2 * β ^ 2 * (p - 1) / D) ≤ cStar := by
      have : cStar = (β ^ 2 * (p - 1) / 4) * (1 / (2 * p - 1)) := by
        dsimp [cStar]
        rw [div_mul_div_comm, mul_one]
      rw [this]
      exact mul_le_mul_of_nonneg_left (le_of_lt hfrac_lt) (by positivity)
    have hamgm : α * β ^ 3 * (p - 1) / D ≤
        cStar * y / (p - 2) + β ^ 2 * (p - 2) / (D * y) := by
      have ha_nn : 0 ≤ cStar * y / (p - 2) := by positivity
      have hb_nn : 0 ≤ β ^ 2 * (p - 2) / (D * y) := by positivity
      have h2ab : 2 * Real.sqrt (cStar * y / (p - 2)) *
          Real.sqrt (β ^ 2 * (p - 2) / (D * y)) ≤
          cStar * y / (p - 2) + β ^ 2 * (p - 2) / (D * y) := by
        nlinarith [sq_nonneg (Real.sqrt (cStar * y / (p - 2)) -
          Real.sqrt (β ^ 2 * (p - 2) / (D * y))),
          Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
      have hprod_sqrt : 2 * Real.sqrt (cStar * y / (p - 2)) *
          Real.sqrt (β ^ 2 * (p - 2) / (D * y)) = 2 * β * Real.sqrt (cStar / D) := by
        rw [mul_assoc 2, ← Real.sqrt_mul ha_nn]
        have hcancel : (cStar * y / (p - 2)) * (β ^ 2 * (p - 2) / (D * y)) =
            β ^ 2 * (cStar / D) := by
          field_simp [hp2_pos.ne', hD.ne', hy.ne']
        rw [hcancel, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq (le_of_lt hβ)]
        ring
      have hsq_cmp : (α * β ^ 3 * (p - 1) / D) ^ 2 ≤ (2 * β * Real.sqrt (cStar / D)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hrhs_id : (2 * β) ^ 2 * (cStar / D) =
            4 * β ^ 2 / D * cStar := by ring
        rw [hrhs_id]
        have hmul_c := mul_le_mul_of_nonneg_left hcStar_ge (by positivity : 0 ≤ 4 * β ^ 2 / D)
        have hlhs_id : 4 * β ^ 2 / D * ((β ^ 2 * (p - 1) / 4) * (α ^ 2 * β ^ 2 * (p - 1) / D)) =
            (α * β ^ 3 * (p - 1) / D) ^ 2 := by
          field_simp [hD.ne']
        rwa [hlhs_id] at hmul_c
      have hsqrt_cmp : α * β ^ 3 * (p - 1) / D ≤ 2 * β * Real.sqrt (cStar / D) := by
        have habs := abs_le_of_sq_le_sq' hsq_cmp (by positivity : 0 ≤ 2 * β * Real.sqrt (cStar / D))
        exact habs.2
      linarith
    have hlin_le : (1 + (p - 2) * (α * β / y)) * (1 - (α * β * (p - 2) / D) * (1 / y)) ≤
        1 + cStar * α ^ 2 := by
      have hdiff : (1 + cStar * α ^ 2) -
          (1 + (p - 2) * (α * β / y)) * (1 - (α * β * (p - 2) / D) * (1 / y)) =
          (α ^ 2 * (p - 2) / y) *
            ((cStar * y / (p - 2) + β ^ 2 * (p - 2) / (D * y)) - α * β ^ 3 * (p - 1) / D) := by
        have hD_def : D = 1 + α ^ 2 * β ^ 2 * (p - 1) := rfl
        field_simp [hy.ne', hD.ne', hp2_pos.ne']
        rw [hD_def]
        ring
      have hpos_pref : 0 ≤ α ^ 2 * (p - 2) / y := by positivity
      linarith [mul_nonneg hpos_pref (sub_nonneg.mpr hamgm)]
    have hnorm := le_trans hmul1 hlin_le
    have hyp1 : 0 < y ^ (p - 1) := Real.rpow_pos_of_pos hy _
    have hfinal := mul_le_mul_of_nonneg_right hnorm (le_of_lt hyp1)
    have hlhs_rew : ((1 + α * β / y) ^ (p - 2) * (1 - (α * β * (p - 2) / D) * (1 / y))) *
        y ^ (p - 1) = (y + α * β) ^ (p - 2) * (y - α * β * (p - 2) / D) := by
      have hyp_split : y ^ (p - 1) = y ^ (p - 2) * y := by
        have : p - 1 = (p - 2) + 1 := by ring
        rw [this, Real.rpow_add hy, Real.rpow_one]
      have h1 : (1 + α * β / y) ^ (p - 2) * y ^ (p - 2) = (y + α * β) ^ (p - 2) := by
        rw [← Real.mul_rpow (by positivity) (le_of_lt hy)]
        congr 1
        field_simp [hy.ne']
      have h2 : (1 - (α * β * (p - 2) / D) * (1 / y)) * y = y - α * β * (p - 2) / D := by
        field_simp [hy.ne', hD.ne']
      calc
        ((1 + α * β / y) ^ (p - 2) * (1 - (α * β * (p - 2) / D) * (1 / y))) * y ^ (p - 1)
          = ((1 + α * β / y) ^ (p - 2) * y ^ (p - 2)) *
              ((1 - (α * β * (p - 2) / D) * (1 / y)) * y) := by
            rw [hyp_split]
            ring
        _ = (y + α * β) ^ (p - 2) * (y - α * β * (p - 2) / D) := by
            rw [h1, h2]
    rwa [hlhs_rew] at hfinal

private lemma lemma_3_2_case2_2 {b p ε y : ℝ} (hp3 : 3 < p) (hε : ε < p - 1)
    (hb : thresholdRatio p ε < b) (hy_nn : 0 ≤ y) :
    (y + eigenFreq 1 b p ε * betaParam p ε) ^ (p - 2) *
        (y - eigenFreq 1 b p ε * betaParam p ε * (p - 2) /
          (1 + eigenFreq 1 b p ε ^ 2 * betaParam p ε ^ 2 * (p - 1))) ≤
      (1 + (2 * betaParam p ε ^ 2 * (p - 1) * (p - 2)) * eigenFreq 1 b p ε ^ 2) *
        y ^ (p - 1) := by
  set α := eigenFreq 1 b p ε
  set β := betaParam p ε
  set D := 1 + α ^ 2 * β ^ 2 * (p - 1)
  set cStar := 2 * β ^ 2 * (p - 1) * (p - 2)
  have hb1 : 1 < b := lt_trans (one_lt_thresholdRatio (by linarith) hε) hb
  have hα : 0 < α := eigenFreq_pos zero_lt_one hb1 (by linarith) hε
  have hβ : 0 < β := betaParam_pos (by linarith) hε
  have hp1 : 0 < p - 1 := by linarith
  have hp2_pos : 0 < p - 2 := by linarith
  have hp3_pos : 0 < p - 3 := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hcStar : 0 < cStar := by dsimp [cStar]; positivity
  by_cases hy_le : y ≤ α * β * (p - 2) / D
  · have hnonpos : y - α * β * (p - 2) / D ≤ 0 := sub_nonpos.mpr hy_le
    have hpow_nn : 0 ≤ (y + α * β) ^ (p - 2) := Real.rpow_nonneg (by positivity) _
    have hrhs_nn : 0 ≤ (1 + cStar * α ^ 2) * y ^ (p - 1) := by positivity
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hpow_nn hnonpos) hrhs_nn
  · push Not at hy_le
    have hy : 0 < y := lt_of_le_of_lt (by positivity) hy_le
    have hyab : 0 < y + α * β := by positivity
    have hs_ge : -1 ≤ -(α * β / (y + α * β)) := by
      have : α * β / (y + α * β) ≤ 1 := (div_le_one hyab).mpr (by linarith)
      linarith
    have hbern := bernoulli_rpow_ge (by linarith : 1 ≤ p - 2) hs_ge
    have hbern_rew : 1 - α * β * (p - 2) / (y + α * β) ≤ (y / (y + α * β)) ^ (p - 2) := by
      have h1 : 1 + (p - 2) * -(α * β / (y + α * β)) =
          1 - α * β * (p - 2) / (y + α * β) := by ring
      have h2 : 1 + -(α * β / (y + α * β)) = y / (y + α * β) := by
        field_simp [hyab.ne']
        ring
      rwa [h1, h2] at hbern
    have hsq_lt := eigenFreq_sq_bound (by linarith) hε hb
    have hcoeff_gt : 1 / 2 < 1 - α ^ 2 * β ^ 2 * (p - 1) * (p - 3) := by
      have hlt1 : α ^ 2 * β ^ 2 * (p - 1) * (p - 3) < α ^ 2 * β ^ 2 * (p - 1) ^ 2 := by
        have : 0 < α ^ 2 * β ^ 2 * (p - 1) := by positivity
        nlinarith
      have hlt2 : α ^ 2 * β ^ 2 * (p - 1) ^ 2 < 1 / 2 := by
        have := mul_lt_mul_of_pos_right hsq_lt hp1
        have hr : 1 / (2 * (p - 1)) * (p - 1) = 1 / 2 := by
          field_simp [hp1.ne']
        have hl : α ^ 2 * β ^ 2 * (p - 1) * (p - 1) = α ^ 2 * β ^ 2 * (p - 1) ^ 2 := by ring
        linarith
      linarith
    have hcStar_ineq : β ^ 2 * (p - 1) * (p - 2) ≤
        cStar * (1 - α ^ 2 * β ^ 2 * (p - 1) * (p - 3)) := by
      have h1 : β ^ 2 * (p - 1) * (p - 2) = cStar * (1 / 2) := by
        dsimp [cStar]
        ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (le_of_lt hcoeff_gt) (le_of_lt hcStar)
    have hstep_y : β ^ 2 * (p - 2) * (α * β * y * (p - 1) - 1) / (D * y) +
        cStar * α * β * (p - 3) ≤ cStar * y := by
      have h1 : β ^ 2 * (p - 2) * (α * β * y * (p - 1) - 1) / (D * y) ≤
          β ^ 2 * (p - 1) * (p - 2) * α * β / D := by
        rw [div_le_div_iff₀ (mul_pos hD hy) hD]
        have : 0 < β ^ 2 * (p - 2) * D := by positivity
        nlinarith
      have h2 : α * β * (β ^ 2 * (p - 1) * (p - 2) / D + cStar * (p - 3)) ≤
          α * β * (cStar * (p - 2) / D) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_add' _ _ _ hD.ne', div_le_div_iff₀ hD hD]
        have hD_def : D = 1 + α ^ 2 * β ^ 2 * (p - 1) := rfl
        have hident : cStar * (p - 2) -
            (β ^ 2 * (p - 1) * (p - 2) + cStar * (p - 3) * D) =
            cStar * (1 - α ^ 2 * β ^ 2 * (p - 1) * (p - 3)) - β ^ 2 * (p - 1) * (p - 2) := by
          dsimp [cStar]
          rw [hD_def]
          ring
        have hnonneg : 0 ≤ cStar * (1 - α ^ 2 * β ^ 2 * (p - 1) * (p - 3)) -
            β ^ 2 * (p - 1) * (p - 2) := sub_nonneg.mpr hcStar_ineq
        exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hD)
      have h3 : α * β * (cStar * (p - 2) / D) ≤ cStar * y := by
        have hmul := mul_le_mul_of_nonneg_left (le_of_lt hy_le) (le_of_lt hcStar)
        have heq : cStar * (α * β * (p - 2) / D) = α * β * (cStar * (p - 2) / D) := by ring
        linarith
      have heq_rhs : β ^ 2 * (p - 1) * (p - 2) * α * β / D + cStar * α * β * (p - 3) =
          α * β * (β ^ 2 * (p - 1) * (p - 2) / D + cStar * (p - 3)) := by ring
      linarith
    have hlin_le : 1 - (α * β * (p - 2) / D) * (1 / y) ≤
        (1 + cStar * α ^ 2) * (1 - α * β * (p - 2) / (y + α * β)) := by
      have hdiff : (1 + cStar * α ^ 2) * (1 - α * β * (p - 2) / (y + α * β)) -
          (1 - (α * β * (p - 2) / D) * (1 / y)) =
          (α ^ 2 / (y + α * β)) *
            (cStar * y - (β ^ 2 * (p - 2) * (α * β * y * (p - 1) - 1) / (D * y) +
              cStar * α * β * (p - 3))) := by
        have hD_def : D = 1 + α ^ 2 * β ^ 2 * (p - 1) := rfl
        field_simp [hyab.ne', hD.ne', hy.ne']
        rw [hD_def]
        ring
      have hpref : 0 ≤ α ^ 2 / (y + α * β) := by positivity
      linarith [mul_nonneg hpref (sub_nonneg.mpr hstep_y)]
    have hnorm := le_trans hlin_le
      (mul_le_mul_of_nonneg_left hbern_rew (by positivity : 0 ≤ 1 + cStar * α ^ 2))
    have hypab : 0 < (y + α * β) ^ (p - 2) * y := mul_pos (Real.rpow_pos_of_pos hyab _) hy
    have hfinal := mul_le_mul_of_nonneg_right hnorm (le_of_lt hypab)
    have hlhs_rew : (1 - (α * β * (p - 2) / D) * (1 / y)) * ((y + α * β) ^ (p - 2) * y) =
        (y + α * β) ^ (p - 2) * (y - α * β * (p - 2) / D) := by
      have h1 : (1 - (α * β * (p - 2) / D) * (1 / y)) * y = y - α * β * (p - 2) / D := by
        field_simp [hy.ne', hD.ne']
      calc
        (1 - (α * β * (p - 2) / D) * (1 / y)) * ((y + α * β) ^ (p - 2) * y)
          = (y + α * β) ^ (p - 2) * ((1 - (α * β * (p - 2) / D) * (1 / y)) * y) := by ring
        _ = (y + α * β) ^ (p - 2) * (y - α * β * (p - 2) / D) := by rw [h1]
    have hrhs_rew : ((1 + cStar * α ^ 2) * (y / (y + α * β)) ^ (p - 2)) *
        ((y + α * β) ^ (p - 2) * y) = (1 + cStar * α ^ 2) * y ^ (p - 1) := by
      have h1 : (y / (y + α * β)) ^ (p - 2) * (y + α * β) ^ (p - 2) = y ^ (p - 2) := by
        rw [← Real.mul_rpow (by positivity) (le_of_lt hyab), div_mul_cancel₀ _ hyab.ne']
      have h2 : y ^ (p - 2) * y = y ^ (p - 1) := by
        have : p - 1 = (p - 2) + 1 := by ring
        rw [this, Real.rpow_add hy, Real.rpow_one]
      calc
        ((1 + cStar * α ^ 2) * (y / (y + α * β)) ^ (p - 2)) * ((y + α * β) ^ (p - 2) * y)
          = (1 + cStar * α ^ 2) *
              (((y / (y + α * β)) ^ (p - 2) * (y + α * β) ^ (p - 2)) * y) := by ring
        _ = (1 + cStar * α ^ 2) * y ^ (p - 1) := by rw [h1, h2]
    rwa [hlhs_rew, hrhs_rew] at hfinal

private lemma lemma_3_2_simplified {b p ε x : ℝ} (hp : 2 ≤ p) (hε : ε < p - 1)
    (hb : thresholdRatio p ε < b) (hx : x ∈ Ico 1 b) :
    - ((eigenFreq 1 b p ε * betaParam p ε *
          Real.cos (eigenFreq 1 b p ε * Real.log x) +
        Real.sin (eigenFreq 1 b p ε * Real.log x)) ^ (p - 2) *
      (eigenFreq 1 b p ε * betaParam p ε * (p - 2) *
          Real.cos (eigenFreq 1 b p ε * Real.log x) -
        (1 + eigenFreq 1 b p ε ^ 2 * betaParam p ε ^ 2 * (p - 1)) *
          Real.sin (eigenFreq 1 b p ε * Real.log x))) /
      (1 + lowerStarConst p ε * eigenFreq 1 b p ε ^ 2) ≤
    (Real.sin (eigenFreq 1 b p ε * Real.log x)) ^ (p - 1) := by
  set α := eigenFreq 1 b p ε
  set β := betaParam p ε
  set θ := α * Real.log x
  set D := 1 + α ^ 2 * β ^ 2 * (p - 1)
  set c := lowerStarConst p ε
  have hb1 : 1 < b := lt_trans (one_lt_thresholdRatio hp hε) hb
  have hα : 0 < α := eigenFreq_pos zero_lt_one hb1 (by linarith) hε
  have hβ : 0 < β := betaParam_pos (by linarith) hε
  have hc : 0 < c := lowerStarConst_pos hp hε
  have hp1 : 0 < p - 1 := by linarith
  have hp2_nn : 0 ≤ p - 2 := by linarith
  have hp21 : 0 < 2 * p - 1 := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hcD : 0 < 1 + c * α ^ 2 := by positivity
  let cStar : ℝ :=
    if p ≤ 3 then β ^ 2 * (p - 1) / (4 * (2 * p - 1))
    else 2 * β ^ 2 * (p - 1) * (p - 2)
  have hcStar_nn : 0 ≤ cStar := by
    dsimp [cStar]
    split_ifs <;> positivity
  have hθb := eigenFreq_mul_log_mem_Ioo zero_lt_one hb1 (by linarith) hε
  have hθ_nonneg : 0 ≤ θ :=
    mul_nonneg (le_of_lt hα) (Real.log_nonneg hx.1)
  have hθ_lt_pi : θ < Real.pi := by
    have hlog_lt : Real.log x < Real.log (b / 1) := by
      rw [div_one]
      exact Real.log_lt_log (lt_of_lt_of_le zero_lt_one hx.1) hx.2
    exact lt_trans (mul_lt_mul_of_pos_left hlog_lt hα) hθb.2
  have hsin_nn : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ_nonneg (le_of_lt hθ_lt_pi)
  have heqI6 : (α * β * Real.cos θ + Real.sin θ) ^ (p - 2) *
      (Real.sin θ - (α * β * (p - 2) / D) * Real.cos θ) ≤
      (1 + cStar * α ^ 2) * (Real.sin θ) ^ (p - 1) := by
    by_cases hθ_ge : Real.pi / 2 ≤ θ
    · exact lemma_3_2_case1 hb1 hp hε hx hcStar_nn hθ_ge
    · push Not at hθ_ge
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ_nonneg], hθ_ge⟩
      set y := Real.tan θ
      have hy_eq : y = Real.sin θ / Real.cos θ := Real.tan_eq_sin_div_cos θ
      have hy_nn : 0 ≤ y := by rw [hy_eq]; exact div_nonneg hsin_nn (le_of_lt hcos_pos)
      have hy_ineq : (y + α * β) ^ (p - 2) * (y - α * β * (p - 2) / D) ≤
          (1 + cStar * α ^ 2) * y ^ (p - 1) := by
        rcases eq_or_lt_of_le hp with rfl | hp2
        · have hc0 : 0 ≤ cStar * α ^ 2 := mul_nonneg hcStar_nn (sq_nonneg α)
          simp only [sub_self, mul_zero, zero_div, sub_zero, Real.rpow_zero,
            one_mul, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
          nlinarith [hy_nn, hc0]
        · dsimp [cStar]
          split_ifs with hp3
          · exact lemma_3_2_case2_1 hp2 hp3 hε hb hy_nn
          · push Not at hp3
            exact lemma_3_2_case2_2 hp3 hε hb hy_nn
      have hcos_p1 : 0 < (Real.cos θ) ^ (p - 1) := Real.rpow_pos_of_pos hcos_pos _
      have hscaled := mul_le_mul_of_nonneg_left hy_ineq (le_of_lt hcos_p1)
      have hlhs_eq : (Real.cos θ) ^ (p - 1) * ((y + α * β) ^ (p - 2) * (y - α * β * (p - 2) / D)) =
          (α * β * Real.cos θ + Real.sin θ) ^ (p - 2) *
            (Real.sin θ - (α * β * (p - 2) / D) * Real.cos θ) := by
        have hcos_split : (Real.cos θ) ^ (p - 1) = (Real.cos θ) ^ (p - 2) * Real.cos θ := by
          have : p - 1 = (p - 2) + 1 := by ring
          rw [this, Real.rpow_add hcos_pos, Real.rpow_one]
        have hfac1 : Real.cos θ * (y + α * β) = α * β * Real.cos θ + Real.sin θ := by
          rw [hy_eq]
          field_simp [hcos_pos.ne']
          ring
        have hfac2 : Real.cos θ * (y - α * β * (p - 2) / D) =
            Real.sin θ - (α * β * (p - 2) / D) * Real.cos θ := by
          rw [hy_eq]
          field_simp [hcos_pos.ne']
        calc
          (Real.cos θ) ^ (p - 1) * ((y + α * β) ^ (p - 2) * (y - α * β * (p - 2) / D))
            = ((Real.cos θ * (y + α * β)) ^ (p - 2)) *
                (Real.cos θ * (y - α * β * (p - 2) / D)) := by
              rw [hcos_split, Real.mul_rpow (le_of_lt hcos_pos) (by positivity)]
              ring
          _ = (α * β * Real.cos θ + Real.sin θ) ^ (p - 2) *
                (Real.sin θ - (α * β * (p - 2) / D) * Real.cos θ) := by
              rw [hfac1, hfac2]
      have hrhs_eq : (Real.cos θ) ^ (p - 1) * ((1 + cStar * α ^ 2) * y ^ (p - 1)) =
          (1 + cStar * α ^ 2) * (Real.sin θ) ^ (p - 1) := by
        rw [mul_left_comm, ← Real.mul_rpow (le_of_lt hcos_pos) hy_nn,
          hy_eq, mul_div_cancel₀ _ hcos_pos.ne']
      rwa [hlhs_eq, hrhs_eq] at hscaled
  have hsq_lt := eigenFreq_sq_bound hp hε hb
  have hc_ge : β ^ 2 * (p - 1) + cStar * D ≤ c := by
    have hD_le : D ≤ (2 * p - 1) / (2 * (p - 1)) := by
      have : 1 + 1 / (2 * (p - 1)) = (2 * p - 1) / (2 * (p - 1)) := by
        field_simp [hp1.ne']
        ring
      dsimp [D]
      linarith
    have hc_id : β ^ 2 * (p - 1) + cStar * ((2 * p - 1) / (2 * (p - 1))) = c := by
      have hβ_eq : β = betaParam p ε := rfl
      dsimp [cStar, c]
      rw [hβ_eq, lowerStarConst_def]
      split_ifs with hp3
      · have hprod : (betaParam p ε ^ 2 * (p - 1) / (4 * (2 * p - 1))) *
            ((2 * p - 1) / (2 * (p - 1))) = betaParam p ε ^ 2 / 8 := by
          rw [div_mul_div_comm, div_eq_iff (by positivity)]
          ring
        rw [hprod]
        ring
      · have hprod : (2 * betaParam p ε ^ 2 * (p - 1) * (p - 2)) *
            ((2 * p - 1) / (2 * (p - 1))) = betaParam p ε ^ 2 * (p - 2) * (2 * p - 1) := by
          rw [mul_div_assoc', div_eq_iff (by positivity)]
          ring
        rw [hprod]
        ring
    nlinarith
  have hcoeff_le : (1 + cStar * α ^ 2) * D ≤ 1 + c * α ^ 2 := by
    have h1 : (1 + cStar * α ^ 2) * D = 1 + (β ^ 2 * (p - 1) + cStar * D) * α ^ 2 := by
      dsimp [D]
      ring
    nlinarith [sq_nonneg α]
  have hmulD := mul_le_mul_of_nonneg_left heqI6 (le_of_lt hD)
  have hlhs_D : D * ((α * β * Real.cos θ + Real.sin θ) ^ (p - 2) *
      (Real.sin θ - (α * β * (p - 2) / D) * Real.cos θ)) =
      - ((α * β * Real.cos θ + Real.sin θ) ^ (p - 2) *
        (α * β * (p - 2) * Real.cos θ - D * Real.sin θ)) := by
    have : D * (Real.sin θ - (α * β * (p - 2) / D) * Real.cos θ) =
        -(α * β * (p - 2) * Real.cos θ - D * Real.sin θ) := by
      field_simp [hD.ne']
      ring
    calc
      D * ((α * β * Real.cos θ + Real.sin θ) ^ (p - 2) *
          (Real.sin θ - (α * β * (p - 2) / D) * Real.cos θ))
        = (α * β * Real.cos θ + Real.sin θ) ^ (p - 2) *
            (D * (Real.sin θ - (α * β * (p - 2) / D) * Real.cos θ)) := by ring
      _ = - ((α * β * Real.cos θ + Real.sin θ) ^ (p - 2) *
            (α * β * (p - 2) * Real.cos θ - D * Real.sin θ)) := by
          rw [this]
          ring
  have hrhs_D : D * ((1 + cStar * α ^ 2) * (Real.sin θ) ^ (p - 1)) ≤
      (1 + c * α ^ 2) * (Real.sin θ) ^ (p - 1) := by
    have hpow_nn : 0 ≤ (Real.sin θ) ^ (p - 1) := Real.rpow_nonneg hsin_nn _
    have h1 : D * ((1 + cStar * α ^ 2) * (Real.sin θ) ^ (p - 1)) =
        ((1 + cStar * α ^ 2) * D) * (Real.sin θ) ^ (p - 1) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right hcoeff_le hpow_nn
  rw [hlhs_D] at hmulD
  rw [div_le_iff₀ hcD]
  linarith

/-- Differential inequality (Lemma 3.2) for $f^*$ when
$b > b_0$. -/
theorem lemma_3_2 {b p ε x : ℝ} (hp : 2 ≤ p) (hε : ε < p - 1)
    (hb : thresholdRatio p ε < b) (hx : x ∈ Ico 1 b) :
    (Real.sin (eigenFreq 1 b p ε * Real.log x)) ^ (p - 1) ≥
      - (betaParam p ε * x ^ (1 + (betaParam p ε)⁻¹) *
          ((betaParam p ε)⁻¹ * x ^ (-(1 + (betaParam p ε)⁻¹)) *
            (eigenFreq 1 b p ε * betaParam p ε *
                Real.cos (eigenFreq 1 b p ε * Real.log x) +
              Real.sin (eigenFreq 1 b p ε * Real.log x)) ^ (p - 2) *
            (eigenFreq 1 b p ε * betaParam p ε * (p - 2) *
                Real.cos (eigenFreq 1 b p ε * Real.log x) -
              (1 + eigenFreq 1 b p ε ^ 2 * betaParam p ε ^ 2 * (p - 1)) *
                Real.sin (eigenFreq 1 b p ε * Real.log x)))) /
        (1 + lowerStarConst p ε * eigenFreq 1 b p ε ^ 2) := by
  have hβ_ne : betaParam p ε ≠ 0 := (betaParam_pos (by linarith) hε).ne'
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have hcancel : betaParam p ε * x ^ (1 + (betaParam p ε)⁻¹) *
      ((betaParam p ε)⁻¹ * x ^ (-(1 + (betaParam p ε)⁻¹))) = 1 := by
    have hr : x ^ (1 + (betaParam p ε)⁻¹) * x ^ (-(1 + (betaParam p ε)⁻¹)) = 1 := by
      rw [← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero]
    calc
      betaParam p ε * x ^ (1 + (betaParam p ε)⁻¹) *
          ((betaParam p ε)⁻¹ * x ^ (-(1 + (betaParam p ε)⁻¹)))
        = (betaParam p ε * (betaParam p ε)⁻¹) *
            (x ^ (1 + (betaParam p ε)⁻¹) * x ^ (-(1 + (betaParam p ε)⁻¹))) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hβ_ne, hr, mul_one]
  have hsimp := lemma_3_2_simplified hp hε hb hx
  have hrew : betaParam p ε * x ^ (1 + (betaParam p ε)⁻¹) *
      ((betaParam p ε)⁻¹ * x ^ (-(1 + (betaParam p ε)⁻¹)) *
        (eigenFreq 1 b p ε * betaParam p ε *
            Real.cos (eigenFreq 1 b p ε * Real.log x) +
          Real.sin (eigenFreq 1 b p ε * Real.log x)) ^ (p - 2) *
        (eigenFreq 1 b p ε * betaParam p ε * (p - 2) *
            Real.cos (eigenFreq 1 b p ε * Real.log x) -
          (1 + eigenFreq 1 b p ε ^ 2 * betaParam p ε ^ 2 * (p - 1)) *
            Real.sin (eigenFreq 1 b p ε * Real.log x))) =
      (eigenFreq 1 b p ε * betaParam p ε *
          Real.cos (eigenFreq 1 b p ε * Real.log x) +
        Real.sin (eigenFreq 1 b p ε * Real.log x)) ^ (p - 2) *
      (eigenFreq 1 b p ε * betaParam p ε * (p - 2) *
          Real.cos (eigenFreq 1 b p ε * Real.log x) -
        (1 + eigenFreq 1 b p ε ^ 2 * betaParam p ε ^ 2 * (p - 1)) *
          Real.sin (eigenFreq 1 b p ε * Real.log x)) := by
    rw [← mul_assoc, ← mul_assoc, hcancel, one_mul]
  change - _ / _ ≤ _
  rw [hrew]
  exact hsimp

/-! ### Pointwise Lower Bound for the Integral Kernel $M(t)$ -/

/-- Pointwise lower bound on $\int_t^b (\int_1^x f^*(u)\,du)^{p-1} x^{\epsilon - p}\,dx$ for
$t \in (1, b)$ when $b > b_0$ (Section 3). -/
theorem lowerKernel_extremalFun_ge {b p ε t : ℝ} (hp : 2 ≤ p) (hε : ε < p - 1)
    (hb : thresholdRatio p ε < b) (ht : t ∈ Ioo 1 b) :
    betaParam p ε ^ p * (1 + lowerRateConst p ε / Real.log b ^ 2)⁻¹ *
        (t ^ ε * (extremalFun 1 b p ε t) ^ (p - 1)) ≤
      ∫ x in Ioo t b,
        (∫ u in Ioo 1 x, extremalFun 1 b p ε u) ^ (p - 1) * x ^ (ε - p) := by
  set α := eigenFreq 1 b p ε
  set β := betaParam p ε
  set c := lowerStarConst p ε
  have hb1 : 1 < b := lt_trans (one_lt_thresholdRatio hp hε) hb
  have hp1 : 1 < p := by linarith
  have hβ : 0 < β := betaParam_pos hp1 hε
  have hα : 0 < α := eigenFreq_pos zero_lt_one hb1 hp1 hε
  have hc : 0 < c := lowerStarConst_pos hp hε
  have hcα : 0 < 1 + c * α ^ 2 := by positivity
  have hspec := eigenFreq_spec zero_lt_one hb1 hp1 hε
  have hθb := eigenFreq_mul_log_mem_Ioo zero_lt_one hb1 hp1 hε
  let G : ℝ → ℝ := fun s => s ^ ε * (extremalFun 1 b p ε s) ^ (p - 1)
  let G' : ℝ → ℝ := fun x =>
    β⁻¹ * x ^ (-(1 + β⁻¹)) *
      (α * β * Real.cos (α * Real.log x) + Real.sin (α * Real.log x)) ^ (p - 2) *
      (α * β * (p - 2) * Real.cos (α * Real.log x) -
        (1 + α ^ 2 * β ^ 2 * (p - 1)) * Real.sin (α * Real.log x))
  have hf_nn_Icc : ∀ x ∈ Icc t b, 0 ≤ extremalFun 1 b p ε x := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · exact le_of_eq (extremalFun_right_eq_zero zero_lt_one hb1 hp1 hε).symm
    · exact le_of_lt (extremalFun_pos zero_lt_one hb1 hp1 hε
        ⟨le_of_lt (lt_of_lt_of_le ht.1 hx.1), hxb⟩)
  have hsin_nn_Icc : ∀ x ∈ Icc t b, 0 ≤ Real.sin (α * Real.log x) := by
    intro x hx
    have hx_pos : 0 < x := lt_trans zero_lt_one (lt_of_lt_of_le ht.1 hx.1)
    have hθ0 : 0 ≤ α * Real.log x :=
      mul_nonneg (le_of_lt hα) (Real.log_nonneg (le_of_lt (lt_of_lt_of_le ht.1 hx.1)))
    have hθpi : α * Real.log x ≤ Real.pi := by
      have hlog_le : Real.log x ≤ Real.log (b / 1) := by
        rw [div_one]
        exact Real.log_le_log hx_pos hx.2
      exact le_trans (mul_le_mul_of_nonneg_left hlog_le (le_of_lt hα)) (le_of_lt hθb.2)
    exact Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
  have hlhs_eq : ∀ x ∈ Ioo t b,
      (∫ u in Ioo 1 x, extremalFun 1 b p ε u) ^ (p - 1) * x ^ (ε - p) =
        β ^ (p - 1) * x ^ (-(1 + β⁻¹)) * (Real.sin (α * Real.log x)) ^ (p - 1) := by
    intro x hx
    have hx_Icc : x ∈ Icc 1 b := ⟨le_of_lt (lt_trans ht.1 hx.1), le_of_lt hx.2⟩
    have hx_pos : 0 < x := lt_trans zero_lt_one (lt_trans ht.1 hx.1)
    rw [integral_extremalFun hb1 hp1 hε hx_Icc]
    have hsin_nn : 0 ≤ Real.sin (α * Real.log x) :=
      hsin_nn_Icc x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hpow1 : (β * x ^ β⁻¹ * Real.sin (α * Real.log x)) ^ (p - 1) =
        β ^ (p - 1) * (x ^ β⁻¹) ^ (p - 1) * (Real.sin (α * Real.log x)) ^ (p - 1) := by
      rw [Real.mul_rpow (by positivity) hsin_nn,
        Real.mul_rpow (le_of_lt hβ) (le_of_lt (Real.rpow_pos_of_pos hx_pos _))]
    rw [hpow1]
    have hexp : β⁻¹ * (p - 1) + (ε - p) = -(1 + β⁻¹) := by
      rw [inv_betaParam (by linarith : p ≠ 0)]
      field_simp [(by linarith : p ≠ 0)]
      ring
    calc
      β ^ (p - 1) * (x ^ β⁻¹) ^ (p - 1) * (Real.sin (α * Real.log x)) ^ (p - 1) * x ^ (ε - p)
        = β ^ (p - 1) * ((x ^ β⁻¹) ^ (p - 1) * x ^ (ε - p)) *
            (Real.sin (α * Real.log x)) ^ (p - 1) := by ring
      _ = β ^ (p - 1) * x ^ (-(1 + β⁻¹)) * (Real.sin (α * Real.log x)) ^ (p - 1) := by
          rw [← Real.rpow_mul (le_of_lt hx_pos), ← Real.rpow_add hx_pos, hexp]
  have hpointwise : ∀ x ∈ Ioo t b,
      -(β ^ p / (1 + c * α ^ 2)) * G' x ≤
        (∫ u in Ioo 1 x, extremalFun 1 b p ε u) ^ (p - 1) * x ^ (ε - p) := by
    intro x hx
    rw [hlhs_eq x hx]
    have hx_Ico : x ∈ Ico 1 b := ⟨le_of_lt (lt_trans ht.1 hx.1), hx.2⟩
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_Ico.1
    have h32 := lemma_3_2 hp hε hb hx_Ico
    have hpref_pos : 0 < β ^ (p - 1) * x ^ (-(1 + β⁻¹)) :=
      mul_pos (Real.rpow_pos_of_pos hβ _) (Real.rpow_pos_of_pos hx_pos _)
    have hmul := mul_le_mul_of_nonneg_left h32 (le_of_lt hpref_pos)
    have hβ_pow : β ^ (p - 1) * β = β ^ p := by
      have : (p - 1) + 1 = p := by ring
      calc
        β ^ (p - 1) * β = β ^ (p - 1) * β ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = β ^ ((p - 1) + 1) := (Real.rpow_add hβ _ _).symm
        _ = β ^ p := by rw [this]
    have hx_pow : x ^ (-(1 + β⁻¹)) * x ^ (1 + β⁻¹) = 1 := by
      rw [← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero]
    have hlhs_simp : β ^ (p - 1) * x ^ (-(1 + β⁻¹)) *
        (- (β * x ^ (1 + β⁻¹) * G' x) / (1 + c * α ^ 2)) =
        -(β ^ p / (1 + c * α ^ 2)) * G' x := by
      calc
        β ^ (p - 1) * x ^ (-(1 + β⁻¹)) * (- (β * x ^ (1 + β⁻¹) * G' x) / (1 + c * α ^ 2))
          = - (((β ^ (p - 1) * β) * (x ^ (-(1 + β⁻¹)) * x ^ (1 + β⁻¹))) / (1 + c * α ^ 2)) *
              G' x := by ring
        _ = -(β ^ p / (1 + c * α ^ 2)) * G' x := by rw [hβ_pow, hx_pow, mul_one]
    linarith
  have hcont_G' : ContinuousOn G' (Icc t b) := by
    have hc1 : ContinuousOn (fun x : ℝ => β⁻¹ * x ^ (-(1 + β⁻¹))) (Icc t b) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun x (hx : x ∈ Icc t b) =>
        Or.inl (ne_of_gt (lt_trans zero_lt_one (lt_of_lt_of_le ht.1 hx.1))))
    have harg : ContinuousOn (fun x : ℝ => α * Real.log x) (Icc t b) :=
      continuousOn_const.mul (Real.continuousOn_log.mono fun x (hx : x ∈ Icc t b) =>
        ne_of_gt (lt_trans zero_lt_one (lt_of_lt_of_le ht.1 hx.1)))
    have hc2 : ContinuousOn
        (fun x : ℝ => (α * β * Real.cos (α * Real.log x) + Real.sin (α * Real.log x)) ^ (p - 2))
        (Icc t b) :=
      ((continuousOn_const.mul (Real.continuous_cos.comp_continuousOn harg)).add
        (Real.continuous_sin.comp_continuousOn harg)).rpow_const fun _ _ => Or.inr (by linarith)
    have hc3 : ContinuousOn
        (fun x : ℝ => α * β * (p - 2) * Real.cos (α * Real.log x) -
          (1 + α ^ 2 * β ^ 2 * (p - 1)) * Real.sin (α * Real.log x)) (Icc t b) :=
      (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn harg)).sub
        (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn harg))
    exact (hc1.mul hc2).mul hc3
  have hint_G' : IntegrableOn G' (Ioo t b) :=
    hcont_G'.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_rhs : IntegrableOn (fun x => -(β ^ p / (1 + c * α ^ 2)) * G' x) (Ioo t b) :=
    hint_G'.const_mul _
  have hcont_sin_term : ContinuousOn
      (fun x => β ^ (p - 1) * x ^ (-(1 + β⁻¹)) * (Real.sin (α * Real.log x)) ^ (p - 1))
      (Icc t b) := by
    have hc1 : ContinuousOn (fun x : ℝ => β ^ (p - 1) * x ^ (-(1 + β⁻¹))) (Icc t b) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun x (hx : x ∈ Icc t b) =>
        Or.inl (ne_of_gt (lt_trans zero_lt_one (lt_of_lt_of_le ht.1 hx.1))))
    have harg : ContinuousOn (fun x : ℝ => α * Real.log x) (Icc t b) :=
      continuousOn_const.mul (Real.continuousOn_log.mono fun x (hx : x ∈ Icc t b) =>
        ne_of_gt (lt_trans zero_lt_one (lt_of_lt_of_le ht.1 hx.1)))
    have hc2 : ContinuousOn (fun x : ℝ => (Real.sin (α * Real.log x)) ^ (p - 1)) (Icc t b) :=
      (Real.continuous_sin.comp_continuousOn harg).rpow_const fun _ _ => Or.inr (by linarith)
    exact hc1.mul hc2
  have hint_lhs : IntegrableOn
      (fun x => (∫ u in Ioo 1 x, extremalFun 1 b p ε u) ^ (p - 1) * x ^ (ε - p)) (Ioo t b) :=
    (hcont_sin_term.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun x hx => (hlhs_eq x hx).symm) measurableSet_Ioo
  have hmono := MeasureTheory.setIntegral_mono_on hint_rhs hint_lhs measurableSet_Ioo hpointwise
  have hcont_G : ContinuousOn G (Icc t b) := by
    have hc1 : ContinuousOn (fun s : ℝ => s ^ ε) (Icc t b) :=
      continuousOn_id.rpow_const fun s (hs : s ∈ Icc t b) =>
        Or.inl (ne_of_gt (lt_trans zero_lt_one (lt_of_lt_of_le ht.1 hs.1)))
    have hc2 : ContinuousOn (fun s : ℝ => (extremalFun 1 b p ε s) ^ (p - 1)) (Icc t b) :=
      ((continuousOn_extremalFun zero_lt_one).mono fun s (hs : s ∈ Icc t b) =>
        lt_trans zero_lt_one (lt_of_lt_of_le ht.1 hs.1)).rpow_const fun _ _ => Or.inr (by linarith)
    exact hc1.mul hc2
  have hGb : G b = 0 := by
    dsimp [G]
    rw [extremalFun_right_eq_zero zero_lt_one hb1 hp1 hε,
      Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero]
  have hftc : ∫ x in t..b, G' x = G b - G t := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := G) ht.2 ?_
      (hcont_G'.intervalIntegrable_of_Icc (le_of_lt ht.2)) ?_ ?_
    · intro x hx
      exact hasDerivAt_weighted_extremalFun hb1 hp hε ⟨le_of_lt (lt_trans ht.1 hx.1), hx.2⟩
    · exact (hcont_G t ⟨le_rfl, le_of_lt ht.2⟩).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT ht.2))
    · exact (hcont_G b ⟨le_of_lt ht.2, le_rfl⟩).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsLT ht.2))
  have hint_G'_val : ∫ x in Ioo t b, G' x = -G t := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt ht.2), hftc, hGb, zero_sub]
  have hint_rhs_val : ∫ x in Ioo t b, -(β ^ p / (1 + c * α ^ 2)) * G' x =
      (β ^ p * (1 + c * α ^ 2)⁻¹) * G t := by
    rw [MeasureTheory.integral_const_mul, hint_G'_val]
    ring
  have hlog_pos : 0 < Real.log b := Real.log_pos hb1
  have hα_lt : α < Real.pi / Real.log b := by
    simpa [div_one] using hspec.1.2
  have hα_sq : α ^ 2 ≤ Real.pi ^ 2 / Real.log b ^ 2 := by
    have h1 := pow_le_pow_left₀ (le_of_lt hα) (le_of_lt hα_lt) 2
    rwa [div_pow] at h1
  have hden_le : 1 + c * α ^ 2 ≤ 1 + lowerRateConst p ε / Real.log b ^ 2 := by
    rw [lowerRateConst_eq_pi_sq_mul_lowerStarConst]
    have h1 : c * α ^ 2 ≤ c * (Real.pi ^ 2 / Real.log b ^ 2) :=
      mul_le_mul_of_nonneg_left hα_sq (le_of_lt hc)
    have h2 : c * (Real.pi ^ 2 / Real.log b ^ 2) =
        Real.pi ^ 2 * c / Real.log b ^ 2 := by ring
    linarith
  have hinv_le : (1 + lowerRateConst p ε / Real.log b ^ 2)⁻¹ ≤ (1 + c * α ^ 2)⁻¹ :=
    inv_anti₀ hcα hden_le
  have hGt_nn : 0 ≤ G t :=
    mul_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)
      (Real.rpow_nonneg (hf_nn_Icc t ⟨le_rfl, le_of_lt ht.2⟩) _)
  have hpref_le : β ^ p * (1 + lowerRateConst p ε / Real.log b ^ 2)⁻¹ * G t ≤
      β ^ p * (1 + c * α ^ 2)⁻¹ * G t := by
    refine mul_le_mul_of_nonneg_right ?_ hGt_nn
    exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
  linarith [hint_rhs_val]

end

end Papers.arxiv_2606_09067
