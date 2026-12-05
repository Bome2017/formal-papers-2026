module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stathis Chadjiconstantinidis, Apostolos
   Bozikas, "On the cumulative residual interval entropy of doubly truncated random variables",
   arXiv:2603.16037, https://arxiv.org/abs/2603.16037. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16037.HazardComparisons
public import Papers.arxiv_2603_16037.MonotonicityMaps

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Example 1 Closed Forms, Monotonicity Analysis, and Joint Domain Witnesses

Formalization of the analytic content of Example 1 (`ArXiv.tex` L456–491), the `0 < c < 1` Beta
monotonicity boundary analysis, and joint domain witnesses for Theorem 4, Proposition 7, and
Theorem 10 (`MonotonicityMaps.lean`) in Chadjiconstantinidis and Bozikas (`arXiv:2603.16037`).
Table 1 verified numerical bounds and grid monotonicity appear in `Table1ClosedForm.lean` and
`Table1Quadrature.lean`.

## Main declarations

- `crie_powerMeasure`, `crie_betaMeasure_one_scale`, `crie_betaMeasure_one_inv`,
  `crie_betaMeasure_half`, `crie_betaMeasure_one_fifth`, `crie_betaMeasure_one_tenth`:
  exact scaling and polynomial/radical closed forms for `powerMeasure` and `betaMeasure (1/n) 1`.
- `crie_expMeasure_eq_zero`, `crie_expMeasure_table_eq`, `crie_expMeasure_scale`,
  `crie_lomaxMeasure_scale`: shift and scale reductions for `expMeasure` and `lomaxMeasure`.
- `monotoneOn_crie_expMeasure_right`, `antitoneOn_crie_expMeasure_left`,
  `monotoneOn_crie_betaMeasure_one_right`, `monotoneOn_crie_betaMeasure_half_right`,
  `isDCRIE_powerMeasure`, `monotoneOn_crie_powerMeasure_right`: Example 1 monotonicity claims.
- `dtMrl_betaMeasure_half`, `isDCRIE_betaMeasure_half`, `not_antitoneOn_dtMrl_betaMeasure_half`,
  `not_isDCRIE_betaMeasure_one_fifth`: `0 < c < 1` Beta boundary separating `Beta(1/2, 1)`
  (`IsDCRIE` despite non-monotone `dtMrl`) from `Beta(1/5, 1)` (non-`IsDCRIE`).
- `witness_thm4_prop7_sq_uniform`, `witness_thm10_sqrt_exp`, `witness_thm10_bounded_exp`:
  non-vacuous joint domain witnesses on `[0, ∞)` maps (`x ↦ x ^ 2`, `Real.sqrt`,
  `x ↦ 1 - Real.exp (-x)`).

## Source correspondence

- Example 1 (`ArXiv.tex` L456–491), Theorem 4 (`ArXiv.tex` L656–673), Proposition 7
  (`ArXiv.tex` L1009–1012), Theorem 10 (`ArXiv.tex` L1279–1312).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_16037

/-! ### 1. Example 1 Closed Forms and Scaling -/

section ClosedFormsAndScaling

private lemma integral_pow_mul_log_zero_one' (n : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ n * Real.log x = -(1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
  let F : ℝ → ℝ := fun x ↦ x ^ (n + 1) / ((n : ℝ) + 1) * (Real.log x - 1 / ((n : ℝ) + 1))
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hi_log : IntervalIntegrable (fun x : ℝ ↦ x ^ n * Real.log x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hlog := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
    refine hlog.norm.mono'
      ((continuous_pow n).measurable.mul Real.measurable_log).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1.le n)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hx.1.le hx.2)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (x ^ n * Real.log x) x := fun x hx ↦ by
    have hd1 : HasDerivAt (fun z : ℝ ↦ z ^ (n + 1) / ((n : ℝ) + 1)) (x ^ n) x := by
      have hp := ((hasDerivAt_id' x).pow (n + 1)).div_const ((n : ℝ) + 1)
      exact hp.congr_deriv (by simp [hn1])
    have hd2 : HasDerivAt (fun z : ℝ ↦ Real.log z - 1 / ((n : ℝ) + 1)) x⁻¹ x :=
      (Real.hasDerivAt_log hx.1.ne').sub_const _
    refine (hd1.mul hd2).congr_deriv ?_
    have hpow : x ^ (n + 1) * x⁻¹ = x ^ n := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx.1.ne', mul_one]
    have hmul : x ^ (n + 1) / ((n : ℝ) + 1) * x⁻¹ = x ^ n / ((n : ℝ) + 1) := by
      rw [div_mul_eq_mul_div, hpow]
    rw [hmul]; ring
  have hlim0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ),
        F x = (x ^ n / ((n : ℝ) + 1)) * (x * Real.log x) - x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with x _
      dsimp only [F]; rw [pow_succ]; field_simp [hn1]
    have hlim_rhs : Tendsto (fun x : ℝ ↦
        (x ^ n / ((n : ℝ) + 1)) * (x * Real.log x) - x ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
        (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hmul_log : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝 0) (𝓝 0) := by
        simpa only [zero_mul] using Real.continuous_mul_log.tendsto 0
      have h1 : Tendsto (fun x : ℝ ↦ x ^ n / ((n : ℝ) + 1)) (𝓝 0)
          (𝓝 (0 ^ n / ((n : ℝ) + 1))) := ((continuous_pow n).div_const _).tendsto 0
      have h2 : Tendsto (fun x : ℝ ↦ x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) (𝓝 0) (𝓝 0) := by
        convert ((continuous_pow (n + 1)).div_const (((n : ℝ) + 1) ^ 2)).tendsto 0; simp
      simpa only [mul_zero, sub_zero] using (h1.mul hmul_log).sub h2
    exact (hlim_rhs.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm)
  have hlim1 : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (-(1 : ℝ) / ((n : ℝ) + 1) ^ 2)) := by
    have hc : ContinuousWithinAt F (Set.Iio 1) 1 :=
      (((continuous_pow (n + 1)).div_const _).continuousWithinAt).mul
        (((Real.continuousAt_log (by norm_num)).continuousWithinAt).sub continuousWithinAt_const)
    have hval : F 1 = -(1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
      dsimp only [F]; simp only [one_pow, Real.log_one, zero_sub]; field_simp [hn1]
    simpa only [hval] using hc.tendsto
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hi_log hlim0
    hlim1]
  ring

private lemma integral_pow_mul_negMulLog_zero_one (k : ℕ) :
    ∫ v in (0 : ℝ)..1, v ^ k * Real.negMulLog v = 1 / ((k : ℝ) + 2) ^ 2 := by
  have heq : EqOn (fun v : ℝ ↦ v ^ k * Real.negMulLog v)
      (fun v : ℝ ↦ -(v ^ (k + 1) * Real.log v)) (Ioc 0 1) := fun v _ ↦ by
    rw [Real.negMulLog_def]
    dsimp only
    rw [pow_succ]
    ring
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv ↦
      heq (by rw [Set.uIoc_of_le zero_le_one] at hv; exact hv)),
    intervalIntegral.integral_neg, integral_pow_mul_log_zero_one' (k + 1)]
  push_cast; ring

/-- Example 1 (`powerMeasure` scaling):
`crie (powerMeasure a b) τ₁ τ₂ = b * crie (betaMeasure a 1) (τ₁ / b) (τ₂ / b)`. -/
theorem crie_powerMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (τ₁ τ₂ : ℝ) :
    crie (powerMeasure a b) τ₁ τ₂ = b * crie (betaMeasure a 1) (τ₁ / b) (τ₂ / b) := by
  have _ := isProbabilityMeasureBeta ha zero_lt_one
  rw [powerMeasure_def]
  simpa only [add_zero, sub_zero] using
    crie_map_affine (μ := betaMeasure a 1) (b := 0) hb (τ₁ := τ₁) (τ₂ := τ₂)

/-- Scaling invariance of `crie (betaMeasure c 1)` on `[0, 1]`: for `0 < c`, `0 < s`,
`0 ≤ τ₁ ≤ τ₂ ≤ 1`, and `s * τ₂ ≤ 1`,
`crie (betaMeasure c 1) (s * τ₁) (s * τ₂) = s * crie (betaMeasure c 1) τ₁ τ₂`. -/
theorem crie_betaMeasure_one_scale {c s τ₁ τ₂ : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ 1) (hsτ₂ : s * τ₂ ≤ 1) :
    crie (betaMeasure c 1) (s * τ₁) (s * τ₂) = s * crie (betaMeasure c 1) τ₁ τ₂ := by
  rcases hτ.eq_or_lt with rfl | hlt
  · simp [crie_def]
  · rw [crie_def, crie_def, ← intervalIntegral.integral_of_le hτ,
      ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hlt.le hs.le)]
    have hcomp := intervalIntegral.integral_comp_mul_left (fun y : ℝ ↦ Real.negMulLog
      ((survivalFun (betaMeasure c 1) y - survivalFun (betaMeasure c 1) (s * τ₂)) /
        (survivalFun (betaMeasure c 1) (s * τ₁) - survivalFun (betaMeasure c 1) (s * τ₂))))
      (a := τ₁) (b := τ₂) hs.ne'
    rw [smul_eq_mul] at hcomp
    have hcomp' := congrArg (s * ·) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at hcomp'
    rw [← hcomp']
    refine congrArg (s * ·) (intervalIntegral.integral_congr_ae ?_)
    rw [Set.uIoc_of_le hlt.le]
    refine ae_of_all _ fun x hx ↦ ?_
    have hx0 : 0 ≤ x := hτ₁.trans hx.1.le
    have hx1 : x ≤ 1 := hx.2.trans hτ₂
    have hsx0 : 0 ≤ s * x := mul_nonneg hs.le hx0
    have hsx1 : s * x ≤ 1 := (mul_le_mul_of_nonneg_left hx.2 hs.le).trans hsτ₂
    have hst1 : 0 ≤ s * τ₁ := mul_nonneg hs.le hτ₁
    have hst2 : 0 ≤ s * τ₂ := mul_nonneg hs.le (hτ₁.trans hlt.le)
    rw [survivalFun_betaMeasure_one hc hsx0 hsx1,
      survivalFun_betaMeasure_one hc hst1 (by linarith [mul_le_mul_of_nonneg_left hlt.le hs.le]),
      survivalFun_betaMeasure_one hc hst2 hsτ₂,
      survivalFun_betaMeasure_one hc hx0 hx1,
      survivalFun_betaMeasure_one hc hτ₁ (hlt.le.trans hτ₂),
      survivalFun_betaMeasure_one hc (hτ₁.trans hlt.le) hτ₂]
    rw [Real.mul_rpow hs.le hx0, Real.mul_rpow hs.le hτ₁,
      Real.mul_rpow hs.le (hτ₁.trans hlt.le)]
    have hsc : s ^ c ≠ 0 := (Real.rpow_pos_of_pos hs c).ne'
    have hden : τ₂ ^ c - τ₁ ^ c ≠ 0 := sub_ne_zero.mpr (Real.rpow_lt_rpow hτ₁ hlt hc).ne'
    have hsden : s ^ c * τ₂ ^ c - s ^ c * τ₁ ^ c ≠ 0 := by
      rw [← mul_sub]; exact mul_ne_zero hsc hden
    congr 1
    field_simp [hsden, hden]
    ring

/-- Exact finite-sum closed form for `crie (betaMeasure (1 / n) 1) τ₁ τ₂` (`0 < n : ℕ`,
`0 ≤ τ₁ ≤ τ₂ ≤ 1`). -/
theorem crie_betaMeasure_one_inv {n : ℕ} (hn : 0 < n) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ 1) :
    crie (betaMeasure (1 / (n : ℝ)) 1) τ₁ τ₂ =
      (n : ℝ) * (τ₂ ^ (1 / (n : ℝ)) - τ₁ ^ (1 / (n : ℝ))) *
        ∑ k ∈ Finset.range n,
          (Nat.choose (n - 1) k : ℝ) * (τ₂ ^ (1 / (n : ℝ))) ^ (n - 1 - k) *
            (-(τ₂ ^ (1 / (n : ℝ)) - τ₁ ^ (1 / (n : ℝ)))) ^ k / ((k : ℝ) + 2) ^ 2 := by
  rcases hτ.eq_or_lt with rfl | hlt
  · simp [crie_def]
  · have hc : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    set r₁ : ℝ := τ₁ ^ (1 / (n : ℝ))
    set r₂ : ℝ := τ₂ ^ (1 / (n : ℝ))
    set D : ℝ := r₂ - r₁
    have hr₁0 : 0 ≤ r₁ := Real.rpow_nonneg hτ₁ _
    have hr12 : r₁ < r₂ := Real.rpow_lt_rpow hτ₁ hlt hc
    have hD : 0 < D := sub_pos.mpr hr12
    have hr₁_pow : r₁ ^ n = τ₁ := by
      dsimp only [r₁]; rw [one_div]; exact Real.rpow_inv_natCast_pow hτ₁ hn.ne'
    have hr₂_pow : r₂ ^ n = τ₂ := by
      dsimp only [r₂]; rw [one_div]; exact Real.rpow_inv_natCast_pow (hτ₁.trans hlt.le) hn.ne'
    have hpow_img : (fun u : ℝ ↦ u ^ n) '' Ioc r₁ r₂ = Ioc τ₁ τ₂ := by
      ext x
      simp only [Set.mem_image, Set.mem_Ioc]
      refine ⟨?_, fun hx ↦ ⟨x ^ (1 / (n : ℝ)), ?_, ?_⟩⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hr₁_pow ▸ pow_lt_pow_left₀ hu.1 hr₁0 hn.ne',
          (pow_le_pow_left₀ (hr₁0.trans hu.1.le) hu.2 n).trans_eq hr₂_pow⟩
      · exact ⟨Real.rpow_lt_rpow hτ₁ hx.1 hc, Real.rpow_le_rpow (hτ₁.trans hx.1.le) hx.2 hc.le⟩
      · rw [one_div]; exact Real.rpow_inv_natCast_pow (hτ₁.trans hx.1.le) hn.ne'
    have hsub1 : crie (betaMeasure (1 / (n : ℝ)) 1) τ₁ τ₂ =
        ∫ u in Ioc r₁ r₂, ((n : ℝ) * u ^ (n - 1)) * Real.negMulLog ((r₂ - u) / D) := by
      rw [crie_def, ← hpow_img]
      have hd : ∀ u ∈ Ioc r₁ r₂,
          HasDerivWithinAt (fun t : ℝ ↦ t ^ n) ((n : ℝ) * u ^ (n - 1)) (Ioc r₁ r₂) u :=
        fun u _ ↦ (hasDerivAt_pow n u).hasDerivWithinAt
      have hm : MonotoneOn (fun t : ℝ ↦ t ^ n) (Ioc r₁ r₂) :=
        fun a ha b hb hab ↦ pow_le_pow_left₀ (hr₁0.trans ha.1.le) hab n
      rw [integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioc hd hm]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hu0 : 0 ≤ u := hr₁0.trans hu.1.le
      have hun0 : 0 ≤ u ^ n := pow_nonneg hu0 n
      have hun1 : u ^ n ≤ 1 := (pow_le_pow_left₀ hu0 hu.2 n).trans (hr₂_pow.symm ▸ hτ₂)
      have hun_rpow : (u ^ n) ^ (1 / (n : ℝ)) = u := by
        rw [one_div]; exact Real.pow_rpow_inv_natCast hu0 hn.ne'
      rw [smul_eq_mul, survivalFun_betaMeasure_one hc hun0 hun1,
        survivalFun_betaMeasure_one hc hτ₁ (hlt.le.trans hτ₂),
        survivalFun_betaMeasure_one hc (hτ₁.trans hlt.le) hτ₂, hun_rpow]
      congr 2
      dsimp only [D, r₂, r₁]
      ring
    rw [hsub1, ← intervalIntegral.integral_of_le hr12.le]
    have hsub2 := intervalIntegral.integral_comp_mul_add
      (fun u : ℝ ↦ (n : ℝ) * u ^ (n - 1) * Real.negMulLog ((r₂ - u) / D))
      (neg_ne_zero.mpr hD.ne') r₂ (a := (0 : ℝ)) (b := (1 : ℝ))
    simp only [mul_zero, zero_add, mul_one, inv_neg, smul_eq_mul, neg_mul] at hsub2
    rw [show -D + r₂ = r₁ by dsimp [D]; ring, intervalIntegral.integral_symm r₁ r₂,
      mul_neg, neg_neg] at hsub2
    have hmul_sub2 : D * ∫ x in (0 : ℝ)..1,
        (n : ℝ) * (-(D * x) + r₂) ^ (n - 1) * Real.negMulLog ((r₂ - (-(D * x) + r₂)) / D) =
        ∫ x in r₁..r₂, (n : ℝ) * x ^ (n - 1) * Real.negMulLog ((r₂ - x) / D) := by
      rw [hsub2, ← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul]
    rw [← hmul_sub2]
    have hexpand : ∀ v : ℝ,
        (n : ℝ) * (-(D * v) + r₂) ^ (n - 1) * Real.negMulLog ((r₂ - (-(D * v) + r₂)) / D) =
          (n : ℝ) * ∑ k ∈ Finset.range n,
            ((Nat.choose (n - 1) k : ℝ) * r₂ ^ (n - 1 - k) * (-D) ^ k) *
              (v ^ k * Real.negMulLog v) := fun v ↦ by
      rw [show (r₂ - (-(D * v) + r₂)) / D = v by field_simp [hD.ne']; ring,
        show -(D * v) + r₂ = (-D) * v + r₂ by ring, add_pow, Nat.sub_add_cancel hn,
        Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow]
      ring
    simp_rw [hexpand, intervalIntegral.integral_const_mul]
    let g : ℕ → ℝ → ℝ := fun k v ↦
      ((Nat.choose (n - 1) k : ℝ) * r₂ ^ (n - 1 - k) * (-D) ^ k) * (v ^ k * Real.negMulLog v)
    have hg_cont : ∀ k : ℕ, Continuous (g k) := fun k ↦
      continuous_const.mul ((continuous_pow k).mul Real.continuous_negMulLog)
    have hint_sum : ∀ s : Finset ℕ,
        Continuous (fun v ↦ ∑ j ∈ s, g j v) ∧
          ∫ v in (0 : ℝ)..1, (∑ j ∈ s, g j v) = ∑ j ∈ s, ∫ v in (0 : ℝ)..1, g j v := by
      intro s
      refine Finset.induction_on s ⟨by simp only [Finset.sum_empty]; exact continuous_const,
        by simp⟩ fun k s hk ⟨hc, hi⟩ ↦ ?_
      have hadd : (fun v ↦ ∑ j ∈ insert k s, g j v) = fun v ↦ g k v + ∑ j ∈ s, g j v := by
        ext v; exact Finset.sum_insert hk
      refine ⟨hadd ▸ (hg_cont k).add hc, ?_⟩
      rw [hadd, intervalIntegral.integral_add ((hg_cont k).intervalIntegrable 0 1)
        (hc.intervalIntegrable 0 1), Finset.sum_insert hk, hi]
    rw [(hint_sum (Finset.range n)).2, ← mul_assoc, mul_comm D (n : ℝ)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_negMulLog_zero_one k]
    ring

/-- Closed form for `crie (betaMeasure (1 / 2) 1) τ₁ τ₂` (`0 ≤ τ₁ ≤ τ₂ ≤ 1`). -/
theorem crie_betaMeasure_half {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ 1) :
    crie (betaMeasure (1 / 2) 1) τ₁ τ₂ =
      Real.sqrt τ₂ * (Real.sqrt τ₂ - Real.sqrt τ₁) / 2 -
        2 * (Real.sqrt τ₂ - Real.sqrt τ₁) ^ 2 / 9 := by
  have hinv := crie_betaMeasure_one_inv (n := 2) (by decide) hτ₁ hτ hτ₂
  rw [Nat.cast_ofNat] at hinv
  have hsqrt1 : τ₁ ^ (1 / 2 : ℝ) = Real.sqrt τ₁ := (Real.sqrt_eq_rpow τ₁).symm
  have hsqrt2 : τ₂ ^ (1 / 2 : ℝ) = Real.sqrt τ₂ := (Real.sqrt_eq_rpow τ₂).symm
  rw [hinv, hsqrt1, hsqrt2, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
  ring

/-- Closed sum for `crie (betaMeasure (1 / 5) 1) τ₁ τ₂` (`0 ≤ τ₁ ≤ τ₂ ≤ 1`). -/
theorem crie_betaMeasure_one_fifth {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ 1) :
    crie (betaMeasure (1 / 5) 1) τ₁ τ₂ =
      5 * (τ₂ ^ (1 / 5 : ℝ) - τ₁ ^ (1 / 5 : ℝ)) *
        ∑ k ∈ Finset.range 5,
          (Nat.choose 4 k : ℝ) * (τ₂ ^ (1 / 5 : ℝ)) ^ (4 - k) *
            (-(τ₂ ^ (1 / 5 : ℝ) - τ₁ ^ (1 / 5 : ℝ))) ^ k / ((k : ℝ) + 2) ^ 2 := by
  simpa using crie_betaMeasure_one_inv (n := 5) (by decide) hτ₁ hτ hτ₂

/-- Exact rational value `crie (betaMeasure (1 / 5) 1) 0 1 = 29 / 120`. -/
theorem crie_betaMeasure_one_fifth_zero_one :
    crie (betaMeasure (1 / 5) 1) 0 1 = 29 / 120 := by
  rw [crie_betaMeasure_one_fifth le_rfl zero_le_one le_rfl]
  simp only [Real.zero_rpow (by norm_num : (1 / 5 : ℝ) ≠ 0), Real.one_rpow, sub_zero, one_pow,
    mul_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]

/-- Exact rational value `crie (betaMeasure (1 / 5) 1) (1 / 32) 1 = 1487 / 5760`. -/
theorem crie_betaMeasure_one_fifth_thirtytwo_one :
    crie (betaMeasure (1 / 5) 1) (1 / 32) 1 = 1487 / 5760 := by
  rw [crie_betaMeasure_one_fifth (by norm_num) (by norm_num) le_rfl]
  have hr : ((1 / 32 : ℝ)) ^ (1 / 5 : ℝ) = 1 / 2 := by
    rw [show (1 / 32 : ℝ) = (1 / 2 : ℝ) ^ (5 : ℕ) by norm_num,
      show (1 / 5 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by norm_num) (by decide)]
  rw [hr, Real.one_rpow, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.choose]

/-- Closed sum for `crie (betaMeasure (1 / 10) 1) τ₁ τ₂` (`0 ≤ τ₁ ≤ τ₂ ≤ 1`). -/
theorem crie_betaMeasure_one_tenth {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ 1) :
    crie (betaMeasure (1 / 10) 1) τ₁ τ₂ =
      10 * (τ₂ ^ (1 / 10 : ℝ) - τ₁ ^ (1 / 10 : ℝ)) *
        ∑ k ∈ Finset.range 10,
          (Nat.choose 9 k : ℝ) * (τ₂ ^ (1 / 10 : ℝ)) ^ (9 - k) *
            (-(τ₂ ^ (1 / 10 : ℝ) - τ₁ ^ (1 / 10 : ℝ))) ^ k / ((k : ℝ) + 2) ^ 2 := by
  simpa using crie_betaMeasure_one_inv (n := 10) (by decide) hτ₁ hτ hτ₂

/-- Shift invariance of `crie (expMeasure r)` (`0 < r`, `0 ≤ τ₁`):
`crie (expMeasure r) τ₁ τ₂ = crie (expMeasure r) 0 (τ₂ - τ₁)`. -/
theorem crie_expMeasure_eq_zero {r τ₁ τ₂ : ℝ} (hr : 0 < r) (hτ₁ : 0 ≤ τ₁) :
    crie (expMeasure r) τ₁ τ₂ = crie (expMeasure r) 0 (τ₂ - τ₁) := by
  rcases le_or_gt τ₂ τ₁ with hle | hlt
  · have hsub : τ₂ - τ₁ ≤ 0 := sub_nonpos.mpr hle
    rw [crie_def, crie_def, Set.Ioc_eq_empty (not_lt.mpr hle),
      Set.Ioc_eq_empty (not_lt.mpr hsub), setIntegral_empty, setIntegral_empty]
  · have hpos : 0 < τ₂ - τ₁ := sub_pos.mpr hlt
    rw [crie_def, crie_def, ← intervalIntegral.integral_of_le hlt.le,
      ← intervalIntegral.integral_of_le hpos.le,
      show τ₁ = 0 + τ₁ by ring, show τ₂ = (τ₂ - τ₁) + τ₁ by ring,
      ← intervalIntegral.integral_comp_add_right (a := 0) (b := τ₂ - τ₁)
        (fun x ↦ Real.negMulLog
          ((survivalFun (expMeasure r) x - survivalFun (expMeasure r) ((τ₂ - τ₁) + τ₁)) /
            (survivalFun (expMeasure r) (0 + τ₁) -
              survivalFun (expMeasure r) ((τ₂ - τ₁) + τ₁)))) τ₁]
    simp only [zero_add, sub_add_cancel]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hpos.le]
    refine ae_of_all _ fun u hu ↦ ?_
    have hu0 : 0 ≤ u := hu.1.le
    rw [survivalFun_expMeasure_of_nonneg hr (add_nonneg hu0 hτ₁),
      survivalFun_expMeasure_of_nonneg hr (hτ₁.trans hlt.le),
      survivalFun_expMeasure_of_nonneg hr hτ₁,
      survivalFun_expMeasure_of_nonneg hr hu0,
      survivalFun_expMeasure_of_nonneg hr hpos.le,
      survivalFun_expMeasure_of_nonneg hr le_rfl, mul_zero, Real.exp_zero]
    have hmul1 : Real.exp (-r * (u + τ₁)) = Real.exp (-r * τ₁) * Real.exp (-r * u) := by
      rw [← Real.exp_add]; ring_nf
    have hmul2 : Real.exp (-r * τ₂) = Real.exp (-r * τ₁) * Real.exp (-r * (τ₂ - τ₁)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hmul1, hmul2]
    have hepos : Real.exp (-r * τ₁) ≠ 0 := (Real.exp_pos _).ne'
    congr 1
    field_simp [hepos]

/-- Table 1 shift equality for `expMeasure r`:
`crie (expMeasure r) 7 10 = crie (expMeasure r) 9 12`. -/
theorem crie_expMeasure_table_eq {r : ℝ} (hr : 0 < r) :
    crie (expMeasure r) 7 10 = crie (expMeasure r) 9 12 := by
  have h1 := crie_expMeasure_eq_zero hr (by norm_num : (0 : ℝ) ≤ 7) (τ₂ := 10)
  have h2 := crie_expMeasure_eq_zero hr (by norm_num : (0 : ℝ) ≤ 9) (τ₂ := 12)
  rw [h1, h2]
  norm_num

/-- Rate scaling of `crie (expMeasure r)` (`0 < r`):
`crie (expMeasure r) τ₁ τ₂ = r⁻¹ * crie (expMeasure 1) (r * τ₁) (r * τ₂)`. -/
theorem crie_expMeasure_scale {r : ℝ} (hr : 0 < r) (τ₁ τ₂ : ℝ) :
    crie (expMeasure r) τ₁ τ₂ = r⁻¹ * crie (expMeasure 1) (r * τ₁) (r * τ₂) := by
  rcases le_or_gt τ₂ τ₁ with hle | hlt
  · rw [crie_def, crie_def, Set.Ioc_eq_empty (not_lt.mpr hle),
      Set.Ioc_eq_empty (not_lt.mpr (mul_le_mul_of_nonneg_left hle hr.le)),
      setIntegral_empty, setIntegral_empty, mul_zero]
  · rw [crie_def, crie_def, ← intervalIntegral.integral_of_le hlt.le,
      ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hlt.le hr.le)]
    have hcomp := intervalIntegral.integral_comp_mul_left (fun y : ℝ ↦ Real.negMulLog
      ((survivalFun (expMeasure 1) y - survivalFun (expMeasure 1) (r * τ₂)) /
        (survivalFun (expMeasure 1) (r * τ₁) - survivalFun (expMeasure 1) (r * τ₂))))
      (a := τ₁) (b := τ₂) hr.ne'
    rw [smul_eq_mul] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x _ ↦ ?_)
    have hS : ∀ z : ℝ, survivalFun (expMeasure 1) (r * z) = survivalFun (expMeasure r) z :=
      fun z ↦ by
        rw [survivalFun_def, survivalFun_def, cdf_expMeasure_eq zero_lt_one, cdf_expMeasure_eq hr]
        have hiff : 0 ≤ r * z ↔ 0 ≤ z := mul_nonneg_iff_of_pos_left hr
        by_cases hz : 0 ≤ z
        · rw [ite_eq_left (hiff.mpr hz), ite_eq_left hz, one_mul]
        · rw [ite_eq_right (mt hiff.mp hz), ite_eq_right hz]
    rw [hS x, hS τ₁, hS τ₂]

/-- Scale reduction for `lomaxMeasure lam α` (`0 < lam`, `0 < α`, `0 ≤ τ₁`):
`crie (lomaxMeasure lam α) τ₁ τ₂ = lam * crie (lomaxMeasure 1 α) (τ₁ / lam) (τ₂ / lam)`. -/
theorem crie_lomaxMeasure_scale {lam α τ₁ τ₂ : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hτ₁ : 0 ≤ τ₁) :
    crie (lomaxMeasure lam α) τ₁ τ₂ = lam * crie (lomaxMeasure 1 α) (τ₁ / lam) (τ₂ / lam) := by
  rcases le_or_gt τ₂ τ₁ with hle | hlt
  · rw [crie_def, crie_def, Set.Ioc_eq_empty (not_lt.mpr hle),
      Set.Ioc_eq_empty (not_lt.mpr (div_le_div_of_nonneg_right hle hlam.le)),
      setIntegral_empty, setIntegral_empty, mul_zero]
  · rw [crie_def, crie_def, ← intervalIntegral.integral_of_le hlt.le,
      ← intervalIntegral.integral_of_le (div_le_div_of_nonneg_right hlt.le hlam.le)]
    have hcomp := intervalIntegral.integral_comp_mul_left (fun y : ℝ ↦ Real.negMulLog
      ((survivalFun (lomaxMeasure lam α) y - survivalFun (lomaxMeasure lam α) τ₂) /
        (survivalFun (lomaxMeasure lam α) τ₁ - survivalFun (lomaxMeasure lam α) τ₂)))
      (a := τ₁ / lam) (b := τ₂ / lam) hlam.ne'
    rw [mul_div_cancel₀ _ hlam.ne', mul_div_cancel₀ _ hlam.ne', smul_eq_mul] at hcomp
    have hcomp' := congrArg (lam * ·) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at hcomp'
    rw [← hcomp']
    refine congrArg (lam * ·) (intervalIntegral.integral_congr_ae ?_)
    rw [Set.uIoc_of_le (div_le_div_of_nonneg_right hlt.le hlam.le)]
    refine ae_of_all _ fun u hu ↦ ?_
    have hu0 : 0 ≤ u := (div_nonneg hτ₁ hlam.le).trans hu.1.le
    have hS : ∀ z : ℝ, 0 ≤ z →
        survivalFun (lomaxMeasure lam α) (lam * z) = survivalFun (lomaxMeasure 1 α) z :=
      fun z hz ↦ by
        rw [survivalFun_lomaxMeasure hlam hα (mul_nonneg hlam.le hz),
          survivalFun_lomaxMeasure zero_lt_one hα hz]
        congr 1
        field_simp [hlam.ne']
    conv_lhs =>
      rw [show τ₁ = lam * (τ₁ / lam) by field_simp [hlam.ne'],
        show τ₂ = lam * (τ₂ / lam) by field_simp [hlam.ne'],
        hS u hu0, hS (τ₁ / lam) (div_nonneg hτ₁ hlam.le),
        hS (τ₂ / lam) (div_nonneg (hτ₁.trans hlt.le) hlam.le)]

end ClosedFormsAndScaling

/-! ### 2. Monotonicity and `0 < c < 1` Beta Analysis -/

section MonotonicityAndBeta

/-- Example 1 (`Exp` monotonicity in `τ₂`): for `0 < r` and `0 ≤ τ₁`,
`τ₂ ↦ crie (expMeasure r) τ₁ τ₂` is monotone on `[τ₁, ∞)`. -/
theorem monotoneOn_crie_expMeasure_right {r τ₁ : ℝ} (hr : 0 < r) (hτ₁ : 0 ≤ τ₁) :
    MonotoneOn (fun τ₂ ↦ crie (expMeasure r) τ₁ τ₂) (Set.Ici τ₁) := by
  intro b₁ hb₁ b₂ hb₂ hle
  dsimp only
  have _ := isProbabilityMeasure_expMeasure hr
  rcases eq_or_lt_of_le (mem_Ici.mp hb₁) with rfl | hb₁_gt
  · rw [crie_def, Set.Ioc_eq_empty (lt_irrefl _), setIntegral_empty]
    rcases (mem_Ici.mp hb₂).eq_or_lt with rfl | hb2
    · simp [crie_def]
    · exact crie_nonneg (by
        rw [mem_intervalDomain_iff, cdf_expMeasure_eq hr, cdf_expMeasure_eq hr,
          ite_eq_left hτ₁, ite_eq_left (hτ₁.trans hb2.le)]
        linarith [Real.exp_lt_exp.mpr (by nlinarith [hb2] : -(r * b₂) < -(r * τ₁))])
  · have hsh : crie (expMeasure r) τ₁ b₁ = crie (expMeasure r) (τ₁ + (b₂ - b₁)) b₂ := by
      rw [crie_expMeasure_eq_zero hr hτ₁,
        crie_expMeasure_eq_zero hr (add_nonneg hτ₁ (sub_nonneg.mpr hle))]
      ring_nf
    rw [hsh]
    have hdom1 : (τ₁, b₂) ∈ intervalDomain (expMeasure r) := by
      rw [mem_intervalDomain_iff, cdf_expMeasure_eq hr, cdf_expMeasure_eq hr,
        ite_eq_left hτ₁, ite_eq_left (hτ₁.trans (hb₁_gt.le.trans hle))]
      linarith [Real.exp_lt_exp.mpr (by nlinarith [hb₁_gt, hle] : -(r * b₂) < -(r * τ₁))]
    have hdom2 : (τ₁ + (b₂ - b₁), b₂) ∈ intervalDomain (expMeasure r) := by
      rw [mem_intervalDomain_iff, cdf_expMeasure_eq hr, cdf_expMeasure_eq hr,
        ite_eq_left (add_nonneg hτ₁ (sub_nonneg.mpr hle)),
        ite_eq_left (hτ₁.trans (hb₁_gt.le.trans hle))]
      linarith [Real.exp_lt_exp.mpr (by nlinarith [hb₁_gt] : -(r * b₂) < -(r * (τ₁ + (b₂ - b₁))))]
    exact isDCRIE_iff.mp (isDCRIE_expMeasure hr) b₂ hdom1 hdom2 (by linarith)

/-- Example 1 (`Exp` antitonicity in `τ₁`): for `0 < r`,
`τ₁ ↦ crie (expMeasure r) τ₁ τ₂` is antitone on `(-∞, τ₂]`. -/
theorem antitoneOn_crie_expMeasure_left {r τ₂ : ℝ} (hr : 0 < r) :
    AntitoneOn (fun τ₁ ↦ crie (expMeasure r) τ₁ τ₂) (Set.Iic τ₂) := by
  intro a₁ ha₁ a₂ ha₂ hle
  dsimp only
  have _ := isProbabilityMeasure_expMeasure hr
  rcases le_or_gt τ₂ 0 with hτ₂0 | hτ₂_pos
  · have ha₁_le0 : a₁ ≤ 0 := ha₁.trans hτ₂0
    have ha₂_le0 : a₂ ≤ 0 := ha₂.trans hτ₂0
    have hzero : ∀ a b : ℝ, a ≤ 0 → b ≤ 0 → crie (expMeasure r) a b = 0 := fun a b ha hb ↦ by
      rw [crie_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hSb : survivalFun (expMeasure r) b = 1 := by
        rw [survivalFun_def, cdf_expMeasure_eq hr]; split_ifs with h
        · rw [le_antisymm hb h]; simp
        · simp
      have hSa : survivalFun (expMeasure r) a = 1 := by
        rw [survivalFun_def, cdf_expMeasure_eq hr]; split_ifs with h
        · rw [le_antisymm ha h]; simp
        · simp
      rw [hSa, hSb, sub_self, div_zero, Real.negMulLog_zero]
    rw [hzero a₁ τ₂ ha₁_le0 hτ₂0, hzero a₂ τ₂ ha₂_le0 hτ₂0]
  · rcases eq_or_lt_of_le (mem_Iic.mp ha₂) with rfl | ha₂_lt
    · rw [crie_def, Set.Ioc_eq_empty (lt_irrefl _), setIntegral_empty]
      rcases eq_or_lt_of_le (mem_Iic.mp ha₁) with rfl | ha₁_lt
      · simp [crie_def]
      · refine crie_nonneg ?_
        rw [mem_intervalDomain_iff, cdf_expMeasure_eq hr, cdf_expMeasure_eq hr,
          ite_eq_left hτ₂_pos.le]
        split_ifs with h1
        · linarith [Real.exp_lt_exp.mpr (by nlinarith : -(r * a₂) < -(r * a₁))]
        · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    · have hdom : ∀ a < τ₂, (a, τ₂) ∈ intervalDomain (expMeasure r) := fun a ha ↦ by
        rw [mem_intervalDomain_iff, cdf_expMeasure_eq hr, cdf_expMeasure_eq hr,
          ite_eq_left hτ₂_pos.le]
        split_ifs with h1
        · linarith [Real.exp_lt_exp.mpr (by nlinarith : -(r * τ₂) < -(r * a))]
        · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
      exact isDCRIE_iff.mp (isDCRIE_expMeasure hr) τ₂ (hdom a₁ (hle.trans_lt ha₂_lt))
        (hdom a₂ ha₂_lt) hle

/-- Example 1 (`Beta(c, 1)` monotonicity in `τ₂` for `1 ≤ c`):
`τ₂ ↦ crie (betaMeasure c 1) τ₁ τ₂` is monotone on `[τ₁, 1]`. -/
theorem monotoneOn_crie_betaMeasure_one_right {c τ₁ : ℝ} (hc : 1 ≤ c) (hτ₁ : 0 ≤ τ₁) :
    MonotoneOn (fun τ₂ ↦ crie (betaMeasure c 1) τ₁ τ₂) (Set.Icc τ₁ 1) := by
  have hc_pos : 0 < c := by linarith
  have _ := isProbabilityMeasureBeta hc_pos zero_lt_one
  intro b₁ hb₁ b₂ hb₂ hle
  dsimp only
  rcases eq_or_lt_of_le hb₁.1 with rfl | hlt1
  · rw [crie_def, Set.Ioc_eq_empty (lt_irrefl _), setIntegral_empty]
    rcases eq_or_lt_of_le hb₂.1 with rfl | hlt2
    · simp [crie_def]
    · exact crie_nonneg (by
        rw [mem_intervalDomain_iff, cdf_betaMeasure_one_right hc_pos ⟨hτ₁, hlt2.le.trans hb₂.2⟩,
          cdf_betaMeasure_one_right hc_pos ⟨hτ₁.trans hlt2.le, hb₂.2⟩]
        exact Real.rpow_lt_rpow hτ₁ hlt2 hc_pos)
  · have hb1_pos : 0 < b₁ := hτ₁.trans_lt hlt1
    have hb2_pos : 0 < b₂ := hb1_pos.trans_le hle
    set s : ℝ := b₁ / b₂
    have hs_pos : 0 < s := div_pos hb1_pos hb2_pos
    have hs_le1 : s ≤ 1 := (div_le_one hb2_pos).mpr hle
    have hsb2 : s * b₂ = b₁ := div_mul_cancel₀ b₁ hb2_pos.ne'
    have hτ₁_le : τ₁ ≤ τ₁ / s := le_div_self hτ₁ hs_pos hs_le1
    have hτ₁_lt : τ₁ / s < b₂ := by
      rw [div_lt_iff₀ hs_pos, mul_comm, hsb2]; exact hlt1
    have hscale : crie (betaMeasure c 1) τ₁ b₁ = s * crie (betaMeasure c 1) (τ₁ / s) b₂ := by
      conv_lhs => rw [show τ₁ = s * (τ₁ / s) by field_simp [hs_pos.ne'], ← hsb2]
      exact crie_betaMeasure_one_scale hc_pos hs_pos (div_nonneg hτ₁ hs_pos.le)
        hτ₁_lt.le hb₂.2 (by rw [hsb2]; exact hb₁.2)
    have hdom1 : (τ₁, b₂) ∈ intervalDomain (betaMeasure c 1) := by
      rw [mem_intervalDomain_iff, cdf_betaMeasure_one_right hc_pos ⟨hτ₁, hb₁.1.trans (hle.trans
          hb₂.2)⟩, cdf_betaMeasure_one_right hc_pos ⟨hτ₁.trans (hlt1.le.trans hle), hb₂.2⟩]
      exact Real.rpow_lt_rpow hτ₁ (hlt1.trans_le hle) hc_pos
    have hdom2 : (τ₁ / s, b₂) ∈ intervalDomain (betaMeasure c 1) := by
      rw [mem_intervalDomain_iff, cdf_betaMeasure_one_right hc_pos ⟨div_nonneg hτ₁ hs_pos.le,
          hτ₁_lt.le.trans hb₂.2⟩,
        cdf_betaMeasure_one_right hc_pos ⟨(div_nonneg hτ₁ hs_pos.le).trans hτ₁_lt.le, hb₂.2⟩]
      exact Real.rpow_lt_rpow (div_nonneg hτ₁ hs_pos.le) hτ₁_lt hc_pos
    have hdcrie : crie (betaMeasure c 1) (τ₁ / s) b₂ ≤ crie (betaMeasure c 1) τ₁ b₂ :=
      isDCRIE_iff.mp (isDCRIE_betaMeasure_one hc) b₂ hdom1 hdom2 hτ₁_le
    rw [hscale]
    exact (mul_le_of_le_one_left (crie_nonneg hdom2) hs_le1).trans hdcrie

/-- Exact closed form for `dtMrl (betaMeasure (1 / 2) 1) τ₁ τ₂` (`0 ≤ τ₁ < τ₂ ≤ 1`). -/
theorem dtMrl_betaMeasure_half {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ < τ₂) (hτ₂ : τ₂ ≤ 1) :
    dtMrl (betaMeasure (1 / 2) 1) τ₁ τ₂ =
      (Real.sqrt τ₂ - Real.sqrt τ₁) * (Real.sqrt τ₂ + 2 * Real.sqrt τ₁) / 3 := by
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have _ := isProbabilityMeasureBeta hc zero_lt_one
  have hdom : (τ₁, τ₂) ∈ intervalDomain (betaMeasure (1 / 2) 1) := by
    rw [mem_intervalDomain_iff, cdf_betaMeasure_one_right hc ⟨hτ₁, hτ.le.trans hτ₂⟩,
      cdf_betaMeasure_one_right hc ⟨hτ₁.trans hτ.le, hτ₂⟩]
    exact Real.rpow_lt_rpow hτ₁ hτ hc
  set r₁ := Real.sqrt τ₁
  set r₂ := Real.sqrt τ₂
  have hr₁0 : 0 ≤ r₁ := Real.sqrt_nonneg τ₁
  have hr12 : r₁ < r₂ := Real.sqrt_lt_sqrt hτ₁ hτ
  have hD : 0 < r₂ - r₁ := sub_pos.mpr hr12
  have hpow_img : (fun u : ℝ ↦ u ^ 2) '' Ioc r₁ r₂ = Ioc τ₁ τ₂ := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioc]
    refine ⟨?_, fun hx ↦ ⟨Real.sqrt x, ⟨Real.sqrt_lt_sqrt hτ₁ hx.1,
        Real.sqrt_le_sqrt hx.2⟩, Real.sq_sqrt (hτ₁.trans hx.1.le)⟩⟩
    rintro ⟨u, hu, rfl⟩
    exact ⟨Real.sq_sqrt hτ₁ ▸ pow_lt_pow_left₀ hu.1 hr₁0 (by decide),
      (pow_le_pow_left₀ (hr₁0.trans hu.1.le) hu.2 2).trans_eq (Real.sq_sqrt (hτ₁.trans hτ.le))⟩
  have hd : ∀ u ∈ Ioc r₁ r₂, HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) ((2 : ℝ) * u) (Ioc r₁ r₂) u :=
    fun u _ ↦ ((hasDerivAt_pow 2 u).congr_deriv (by ring)).hasDerivWithinAt
  have hm : MonotoneOn (fun t : ℝ ↦ t ^ 2) (Ioc r₁ r₂) :=
    fun a ha b hb hab ↦ pow_le_pow_left₀ (hr₁0.trans ha.1.le) hab 2
  rw [dtMrl_eq_integral_ratio hdom, ← hpow_img,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioc hd hm]
  have hcongr : ∫ u in Ioc r₁ r₂, ((2 : ℝ) * u) •
      ((survivalFun (betaMeasure (1 / 2) 1) (u ^ 2) - survivalFun (betaMeasure (1 / 2) 1) τ₂) /
        (survivalFun (betaMeasure (1 / 2) 1) τ₁ - survivalFun (betaMeasure (1 / 2) 1) τ₂)) =
      ∫ u in r₁..r₂, 2 * u * (r₂ - u) / (r₂ - r₁) := by
    rw [← intervalIntegral.integral_of_le hr12.le]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
    rw [Set.uIoc_of_le hr12.le] at hu
    have hu0 : 0 ≤ u := hr₁0.trans hu.1.le
    have hu2_0 : 0 ≤ u ^ 2 := sq_nonneg u
    have hu2_1 : u ^ 2 ≤ 1 :=
      (pow_le_pow_left₀ hu0 hu.2 2).trans ((Real.sq_sqrt (hτ₁.trans hτ.le)).symm ▸ hτ₂)
    rw [smul_eq_mul, survivalFun_betaMeasure_one hc hu2_0 hu2_1,
      survivalFun_betaMeasure_one hc hτ₁ (hτ.le.trans hτ₂),
      survivalFun_betaMeasure_one hc (hτ₁.trans hτ.le) hτ₂,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq hu0]
    ring
  rw [hcongr]
  have hint : ∫ u in r₁..r₂, 2 * u * (r₂ - u) / (r₂ - r₁) =
      (r₂ - r₁) * (r₂ + 2 * r₁) / 3 := by
    let F : ℝ → ℝ := fun u ↦ (r₂ * u ^ 2 - 2 * u ^ 3 / 3) / (r₂ - r₁)
    have hFd : ∀ u ∈ Set.uIcc r₁ r₂, HasDerivAt F (2 * u * (r₂ - u) / (r₂ - r₁)) u :=
      fun u _ ↦ by
        have h := (((hasDerivAt_pow 2 u).const_mul r₂).sub
          (((hasDerivAt_pow 3 u).const_mul (2 : ℝ)).div_const 3)).div_const (r₂ - r₁)
        refine h.congr_deriv ?_
        field_simp [hD.ne']
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd
      ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x * (r₂ - x) / (r₂ - r₁)).intervalIntegrable
        r₁ r₂)]
    dsimp only [F]
    field_simp [hD.ne']
    ring
  exact hint

/-- `Beta(1 / 2, 1)` satisfies `IsDCRIE` (`0 < c < 1` example despite non-monotone `dtMrl`). -/
theorem isDCRIE_betaMeasure_half : IsDCRIE (betaMeasure (1 / 2) 1) := by
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  let _ := isProbabilityMeasureBeta hc zero_lt_one
  have _ := nullSingletonClass_of_eq_withDensity (betaMeasure_eq_withDensity_ofReal (1 / 2) 1)
  have hβ := betaMeasure_eq_withDensity_ofReal (1 / 2) 1
  have hbm : AEMeasurable (betaPDFReal (1 / 2) 1) volume :=
    (measurable_betaPDFReal (1 / 2) 1).aemeasurable
  have hbnn := ae_of_all volume (betaPDFReal_nonneg hc zero_lt_one)
  have h0 : betaMeasure (1 / 2) 1 (Set.Iio 0) = 0 := by
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _)]
    have hle := measureReal_mono (μ := betaMeasure (1 / 2) 1) (Iio_subset_Iic_self (a := (0 : ℝ)))
    rw [← cdf_eq_real, cdf_betaMeasure_one_right hc ⟨le_rfl, zero_le_one⟩,
      Real.zero_rpow hc.ne'] at hle
    exact le_antisymm hle measureReal_nonneg
  have hcdf1 : cdf (betaMeasure (1 / 2) 1) 1 = 1 := by
    rw [cdf_betaMeasure_one_right hc ⟨zero_le_one, le_rfl⟩, Real.one_rpow]
  have hderiv : ∀ t > (0 : ℝ), (∃ τ₂, (t, τ₂) ∈ intervalDomain (betaMeasure (1 / 2) 1)) →
      HasDerivAt (cdf (betaMeasure (1 / 2) 1)) (betaPDFReal (1 / 2) 1 t) t :=
    fun t ht ⟨τ₂, hdom⟩ ↦ by
      have ht1 : t < 1 := by
        by_contra h1
        have hc1 : cdf (betaMeasure (1 / 2) 1) t = 1 :=
          le_antisymm (cdf_le_one _ _)
            (le_trans hcdf1.symm.le (monotone_cdf (betaMeasure (1 / 2) 1) (not_lt.mp h1)))
        rw [mem_intervalDomain_iff, hc1] at hdom
        linarith [cdf_le_one (betaMeasure (1 / 2) 1) τ₂]
      have hc0 : ContinuousAt
          (fun x : ℝ ↦ 1 / ProbabilityTheory.beta (1 / 2) 1 * x ^ ((1 / 2 : ℝ) - 1) *
            (1 - x) ^ ((1 : ℝ) - 1)) t :=
        (continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl ht.ne'))).mul
          ((continuousAt_const.sub continuousAt_id).rpow continuousAt_const
            (Or.inl (sub_pos.mpr ht1).ne'))
      exact TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hβ hbm hbnn
        (hc0.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds ht ht1) fun _ hx ↦ by
          rw [betaPDFReal, ite_eq_left ⟨hx.1, hx.2⟩]))
  refine isDCRIE_of_Iio_cutoff_and_crie_le h0 hderiv fun τ₁ τ₂ hτ₁ hdom ↦ ?_
  have hlt1 : τ₁ < 1 := by
    by_contra h1
    have hc1 : cdf (betaMeasure (1 / 2) 1) τ₁ = 1 :=
      le_antisymm (cdf_le_one _ _)
        (le_trans hcdf1.symm.le (monotone_cdf (betaMeasure (1 / 2) 1) (not_lt.mp h1)))
    rw [mem_intervalDomain_iff, hc1] at hdom
    linarith [cdf_le_one (betaMeasure (1 / 2) 1) τ₂]
  have hlt := lt_of_mem_intervalDomain hdom
  let b := min τ₂ 1
  have hτ₁_lt_b : τ₁ < b := lt_min hlt hlt1
  have hb1 : b ≤ 1 := min_le_right τ₂ 1
  have hcrie_eq : crie (betaMeasure (1 / 2) 1) τ₁ τ₂ = crie (betaMeasure (1 / 2) 1) τ₁ b := by
    dsimp only [b]
    rcases le_or_gt τ₂ 1 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h.le]
      exact crie_eq_crie_of_survivalFun_eq_zero h.le
        (by rw [survivalFun_betaMeasure_one hc zero_le_one le_rfl, Real.one_rpow, sub_self]) hlt1.le
  have hdt_eq : dtMrl (betaMeasure (1 / 2) 1) τ₁ τ₂ = dtMrl (betaMeasure (1 / 2) 1) τ₁ b := by
    dsimp only [b]
    rcases le_or_gt τ₂ 1 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h.le]
      have hS1 : survivalFun (betaMeasure (1 / 2) 1) 1 = 0 := by
        rw [survivalFun_betaMeasure_one hc zero_le_one le_rfl, Real.one_rpow, sub_self]
      have hdom1 : (τ₁, (1 : ℝ)) ∈ intervalDomain (betaMeasure (1 / 2) 1) := by
        rw [mem_intervalDomain_iff, cdf_betaMeasure_one_right hc ⟨hτ₁.le, hlt1.le⟩, hcdf1]
        exact Real.rpow_lt_one hτ₁.le hlt1 hc
      have hSτ₂ : survivalFun (betaMeasure (1 / 2) 1) τ₂ = 0 :=
        le_antisymm (le_trans (antitone_survivalFun _ h.le) hS1.le) (survivalFun_nonneg _ _)
      have hz : ∫ y in Set.Ioc (1 : ℝ) τ₂,
          (survivalFun (betaMeasure (1 / 2) 1) y - survivalFun (betaMeasure (1 / 2) 1) τ₂) /
            (survivalFun (betaMeasure (1 / 2) 1) τ₁ - survivalFun (betaMeasure (1 / 2) 1) τ₂) =
          0 := setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        rw [le_antisymm (le_trans (antitone_survivalFun _ hy.1.le) hS1.le)
            (survivalFun_nonneg _ _), hSτ₂, sub_self, zero_div]
      rw [dtMrl_eq_integral_ratio hdom, dtMrl_eq_integral_ratio hdom1,
        ← Set.Ioc_union_Ioc_eq_Ioc hlt1.le h.le,
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((integrableOn_ratio_Ioc (betaMeasure (1 / 2) 1) τ₁ τ₂).mono_set
            (Set.Ioc_subset_Ioc_right h.le))
          ((integrableOn_ratio_Ioc (betaMeasure (1 / 2) 1) τ₁ τ₂).mono_set
            (Set.Ioc_subset_Ioc_left hlt1.le)), hz, add_zero]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by rw [hSτ₂, hS1]
  rw [hcrie_eq, hdt_eq, crie_betaMeasure_half hτ₁.le hτ₁_lt_b.le hb1,
    dtMrl_betaMeasure_half hτ₁.le hτ₁_lt_b hb1]
  have hdiff : 0 ≤ (Real.sqrt b - Real.sqrt τ₁) * (Real.sqrt b + 8 * Real.sqrt τ₁) / 18 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hτ₁_lt_b.le))
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))))
      (by norm_num)
  linarith

/-- For `Beta(1 / 2, 1)`, `crie` is monotone in `τ₂` on `[τ₁, 1]` (`0 ≤ τ₁`). -/
theorem monotoneOn_crie_betaMeasure_half_right {τ₁ : ℝ} (hτ₁ : 0 ≤ τ₁) :
    MonotoneOn (fun τ₂ ↦ crie (betaMeasure (1 / 2) 1) τ₁ τ₂) (Set.Icc τ₁ 1) := by
  intro b₁ hb₁ b₂ hb₂ hle
  dsimp only
  rw [crie_betaMeasure_half hτ₁ hb₁.1 hb₁.2, crie_betaMeasure_half hτ₁ hb₂.1 hb₂.2]
  have h1 : Real.sqrt τ₁ ≤ Real.sqrt b₁ := Real.sqrt_le_sqrt hb₁.1
  have h2 : Real.sqrt b₁ ≤ Real.sqrt b₂ := Real.sqrt_le_sqrt hle
  have hr0 : 0 ≤ Real.sqrt τ₁ := Real.sqrt_nonneg τ₁
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : 0 ≤ 5 * (Real.sqrt b₂ + Real.sqrt b₁) -
    Real.sqrt τ₁)]

/-- Yet `dtMrl (betaMeasure (1 / 2) 1) · 1` is NOT antitone on `[0, 1)`:
`dtMrl (betaMeasure (1 / 2) 1) 0 1 = 1 / 3 < 10 / 27 = dtMrl (betaMeasure (1 / 2) 1) (1 / 9) 1`. -/
theorem not_antitoneOn_dtMrl_betaMeasure_half :
    ¬ AntitoneOn (fun x ↦ dtMrl (betaMeasure (1 / 2) 1) x 1) (Set.Ico 0 1) := by
  intro hanti
  have hle := hanti ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num : (0 : ℝ) ≤ 1 / 9)
  dsimp only at hle
  rw [dtMrl_betaMeasure_half le_rfl zero_lt_one le_rfl,
    dtMrl_betaMeasure_half (by norm_num) (by norm_num) le_rfl,
    Real.sqrt_zero, Real.sqrt_one, show Real.sqrt (1 / 9 : ℝ) = 1 / 3 by
      rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at hle
  norm_num at hle

/-- Example 1 (`powerMeasure` DCRIE and right-endpoint monotonicity for `1 ≤ a` or `a = 1 / 2`). -/
theorem isDCRIE_powerMeasure {a b : ℝ} (ha : 1 ≤ a ∨ a = 1 / 2) (hb : 0 < b) :
    IsDCRIE (powerMeasure a b) := by
  have ha_pos : 0 < a := by rcases ha with h | rfl <;> linarith
  have _ := isProbabilityMeasureBeta ha_pos zero_lt_one
  have hbeta : IsDCRIE (betaMeasure a 1) := by
    rcases ha with h | rfl
    · exact isDCRIE_betaMeasure_one h
    · exact isDCRIE_betaMeasure_half
  have hfun : (fun x : ℝ ↦ b * x) = fun x ↦ b * x + 0 := by ext x; ring
  rw [powerMeasure_def, hfun]
  exact isDCRIE_map_affine hb hbeta

/-- For `1 ≤ a` or `a = 1 / 2`, `τ₂ ↦ crie (powerMeasure a b) τ₁ τ₂` is monotone on `[τ₁, b]`. -/
theorem monotoneOn_crie_powerMeasure_right {a b τ₁ : ℝ} (ha : 1 ≤ a ∨ a = 1 / 2) (hb : 0 < b)
    (hτ₁ : 0 ≤ τ₁) :
    MonotoneOn (fun τ₂ ↦ crie (powerMeasure a b) τ₁ τ₂) (Set.Icc τ₁ b) := by
  have ha_pos : 0 < a := by rcases ha with h | rfl <;> linarith
  intro b₁ hb₁ b₂ hb₂ hle
  dsimp only
  rw [crie_powerMeasure ha_pos hb τ₁ b₁, crie_powerMeasure ha_pos hb τ₁ b₂]
  have hmono : crie (betaMeasure a 1) (τ₁ / b) (b₁ / b) ≤
      crie (betaMeasure a 1) (τ₁ / b) (b₂ / b) := by
    have hb1s : b₁ / b ∈ Set.Icc (τ₁ / b) 1 :=
      ⟨div_le_div_of_nonneg_right hb₁.1 hb.le, (div_le_one hb).mpr hb₁.2⟩
    have hb2s : b₂ / b ∈ Set.Icc (τ₁ / b) 1 :=
      ⟨div_le_div_of_nonneg_right hb₂.1 hb.le, (div_le_one hb).mpr hb₂.2⟩
    have h12 : b₁ / b ≤ b₂ / b := div_le_div_of_nonneg_right hle hb.le
    rcases ha with h | rfl
    · exact monotoneOn_crie_betaMeasure_one_right h (div_nonneg hτ₁ hb.le) hb1s hb2s h12
    · exact monotoneOn_crie_betaMeasure_half_right (div_nonneg hτ₁ hb.le) hb1s hb2s h12
  exact mul_le_mul_of_nonneg_left hmono hb.le

/-- `Beta(1 / 5, 1)` is NOT `IsDCRIE`: `29 / 120 < 1487 / 5760` at `(0, 1)` vs `(1 / 32, 1)`. -/
theorem not_isDCRIE_betaMeasure_one_fifth : ¬ IsDCRIE (betaMeasure (1 / 5) 1) := by
  intro hd
  have hc : (0 : ℝ) < 1 / 5 := by norm_num
  have h0 : (0, (1 : ℝ)) ∈ intervalDomain (betaMeasure (1 / 5) 1) := by
    rw [mem_intervalDomain_iff, cdf_betaMeasure_one_right hc ⟨le_rfl, zero_le_one⟩,
      cdf_betaMeasure_one_right hc ⟨zero_le_one, le_rfl⟩, Real.zero_rpow hc.ne', Real.one_rpow]
    exact zero_lt_one
  have h1 : ((1 / 32 : ℝ), (1 : ℝ)) ∈ intervalDomain (betaMeasure (1 / 5) 1) := by
    rw [mem_intervalDomain_iff, cdf_betaMeasure_one_right hc ⟨by norm_num, by norm_num⟩,
      cdf_betaMeasure_one_right hc ⟨zero_le_one, le_rfl⟩, Real.one_rpow]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hc
  have hle := isDCRIE_iff.mp hd 1 h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 32)
  dsimp only at hle
  rw [crie_betaMeasure_one_fifth_zero_one, crie_betaMeasure_one_fifth_thirtytwo_one] at hle
  norm_num at hle

end MonotonicityAndBeta

/-! ### 3. Joint Domain Witnesses on `[0, ∞)` (Theorem 4, Proposition 7, Theorem 10) -/

section JointDomainWitnesses

private lemma uniformMeasure01_Iio_zero : (uniformMeasure 0 1) (Set.Iio 0) = 0 := by
  have _ := isProbabilityMeasure_uniformMeasure zero_lt_one
  rw [← measureReal_eq_zero_iff (measure_ne_top _ _)]
  have hle := measureReal_mono (μ := uniformMeasure 0 1) (Iio_subset_Iic_self (a := (0 : ℝ)))
  rw [← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one 0, ite_eq_left le_rfl]
    at hle
  exact le_antisymm hle measureReal_nonneg

private lemma expMeasure_eq_withDensity_ex {r : ℝ} :
    expMeasure r = volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal r x) := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity]; rfl

private lemma exponentialPDFReal_eq_of_nonneg_ex {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    exponentialPDFReal r x = r * Real.exp (-r * x) := by
  have h := exponentialPDF_of_nonneg (r := r) hx
  rw [exponentialPDF, ENNReal.ofReal_eq_ofReal_iff (exponentialPDFReal_nonneg hr x)
    (mul_nonneg hr.le (Real.exp_pos _).le)] at h
  simpa only [neg_mul] using h

private lemma expMeasure_one_Iio_zero : (expMeasure 1) (Set.Iio 0) = 0 := by
  have _ := isProbabilityMeasure_expMeasure zero_lt_one
  rw [← measureReal_eq_zero_iff (measure_ne_top _ _)]
  have hle := measureReal_mono (μ := expMeasure 1) (Iio_subset_Iic_self (a := (0 : ℝ)))
  rw [← cdf_eq_real, cdf_expMeasure_eq zero_lt_one 0, ite_eq_left le_rfl, mul_zero, neg_zero,
    Real.exp_zero, sub_self] at hle
  exact le_antisymm hle measureReal_nonneg

private lemma expMeasure_one_hasDerivAt_cdf {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cdf (expMeasure 1)) (exponentialPDFReal 1 t) t ∧ 0 < exponentialPDFReal 1 t := by
  have _ := isProbabilityMeasure_expMeasure zero_lt_one
  have hd := TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity expMeasure_eq_withDensity_ex
    (measurable_exponentialPDFReal 1).aemeasurable
    (ae_of_all _ (exponentialPDFReal_nonneg zero_lt_one))
    ((by fun_prop : ContinuousAt (fun x : ℝ ↦ 1 * Real.exp (-1 * x)) t).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds ht) fun x hx ↦
        exponentialPDFReal_eq_of_nonneg_ex zero_lt_one (mem_Ioi.mp hx).le))
  have hf_eq : exponentialPDFReal 1 t = Real.exp (-t) := by
    rw [exponentialPDFReal_eq_of_nonneg_ex zero_lt_one ht.le]; ring_nf
  exact ⟨by simpa only [← hf_eq] using hd, by rw [hf_eq]; exact Real.exp_pos (-t)⟩

/-- Joint witness for Theorem 4 and Proposition 7 on `[0, ∞)`: `φ(x) = x ^ 2` with
`uniformMeasure 0 1` on `(1 / 4, 1)` (where `φ' x = 2 * x ≥ 1` on `(1 / 2, 1]`, even though
`φ` is NOT globally monotone on `ℝ` and `φ' < 1` near `0`). -/
theorem witness_thm4_prop7_sq_uniform :
    let μ := uniformMeasure 0 1
    let φ : ℝ → ℝ := fun x ↦ x ^ 2
    let φ' : ℝ → ℝ := fun x ↦ 2 * x
    crie (μ.map φ) (1 / 4) 1 =
        ∫ x in Set.Ioc (1 / 2 : ℝ) 1, φ' x * Real.negMulLog
          ((survivalFun μ x - survivalFun μ 1) / (survivalFun μ (1 / 2) - survivalFun μ 1)) ∧
      crie μ (1 / 2) 1 ≤ crie (μ.map φ) (1 / 4) 1 := by
  have _ := isProbabilityMeasure_uniformMeasure zero_lt_one
  let μ := uniformMeasure 0 1
  let φ : ℝ → ℝ := fun x ↦ x ^ 2
  let φ' : ℝ → ℝ := fun x ↦ 2 * x
  have hφ : StrictMonoOn φ (Set.Ici 0) := fun x hx y hy hxy ↦
    pow_lt_pow_left₀ hxy (mem_Ici.mp hx) (by decide)
  have hφ_cont : ContinuousOn φ (Set.Ici 0) := by fun_prop
  have hsqrt14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  have hφ_deriv : ∀ x ∈ Set.Ioc (Real.sqrt (1 / 4)) (Real.sqrt 1),
      HasDerivWithinAt φ (φ' x) (Set.Ioc (Real.sqrt (1 / 4)) (Real.sqrt 1)) x := fun x _ ↦
    ((hasDerivAt_pow 2 x).congr_deriv (by ring)).hasDerivWithinAt
  have hdom : ((Real.sqrt (1 / 4)), Real.sqrt 1) ∈ intervalDomain μ := by
    rw [hsqrt14, Real.sqrt_one, mem_intervalDomain_iff,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one (1 / 2),
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one 1]
    norm_num
  have heq := crie_map_eq_integral_deriv (φ_inv := Real.sqrt) uniformMeasure01_Iio_zero hφ
    hφ_cont (by fun_prop) (Real.sqrt_nonneg _) (by dsimp [φ]; norm_num) (Real.sqrt_nonneg _)
    (by dsimp [φ]; norm_num) hφ_deriv
  have hle := crie_le_crie_map_of_one_le_deriv (φ_inv := Real.sqrt) uniformMeasure01_Iio_zero hφ
    hφ_cont (by fun_prop) (Real.sqrt_nonneg _) (by dsimp [φ]; norm_num) (Real.sqrt_nonneg _)
    (by dsimp [φ]; norm_num) hφ_deriv hdom fun x hx ↦ by
      rw [hsqrt14] at hx; dsimp [φ']; linarith [hx.1]
  rw [hsqrt14, Real.sqrt_one] at heq hle
  exact ⟨heq, hle⟩

/-- Unbounded-above joint witness for Theorem 10 (`isDCRIE_map_of_concave`):
`(expMeasure 1).map Real.sqrt` is `IsDCRIE` (even though `Real.sqrt` is not differentiable at `0`
or strictly monotone on all of `ℝ`). -/
theorem witness_thm10_sqrt_exp : IsDCRIE ((expMeasure 1).map Real.sqrt) := by
  have _ := isProbabilityMeasure_expMeasure zero_lt_one
  have _ := nullSingletonClass_of_eq_withDensity (expMeasure_eq_withDensity_ex (r := 1))
  exact isDCRIE_map_of_concave expMeasure_one_Iio_zero Real.strictMonoOn_sqrt
    Real.continuous_sqrt.continuousOn Real.continuous_sqrt.measurable
    (fun x hx ↦ Real.hasDerivAt_sqrt hx.ne')
    (fun x hx ↦ div_pos one_pos (mul_pos two_pos (Real.sqrt_pos.mpr hx)))
    Real.strictConcaveOn_sqrt.concaveOn
    (f := exponentialPDFReal 1) (fun t ht _ ↦ expMeasure_one_hasDerivAt_cdf ht)
    (isDCRIE_expMeasure zero_lt_one)

/-- Bounded-above joint witness for Theorem 10 (`isDCRIE_map_of_concave`):
`(expMeasure 1).map (fun x ↦ 1 - Real.exp (-x))` is `IsDCRIE` (covering bounded-image maps on
`[0, ∞)`). -/
theorem witness_thm10_bounded_exp :
    IsDCRIE ((expMeasure 1).map fun x : ℝ ↦ 1 - Real.exp (-x)) := by
  have _ := isProbabilityMeasure_expMeasure zero_lt_one
  have _ := nullSingletonClass_of_eq_withDensity (expMeasure_eq_withDensity_ex (r := 1))
  let φ : ℝ → ℝ := fun x ↦ 1 - Real.exp (-x)
  let φ' : ℝ → ℝ := fun x ↦ Real.exp (-x)
  have hφ : StrictMonoOn φ (Set.Ici 0) := fun x _ y _ hxy ↦ by
    dsimp [φ]; linarith [Real.exp_lt_exp.mpr (neg_lt_neg hxy)]
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (φ' x) x := fun x ↦ by
    have hd := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).neg.exp)
    exact hd.congr_deriv (by dsimp [φ']; ring)
  have hconc : ConcaveOn ℝ (Set.Ici 0) φ := by
    have hconv : ConvexOn ℝ (Set.Ici 0) fun x : ℝ ↦ Real.exp (-x) :=
      (convexOn_exp.comp_affineMap (-AffineMap.id ℝ ℝ)).subset (subset_univ _) (convex_Ici 0)
    exact (concaveOn_const (1 : ℝ) (convex_Ici 0)).sub hconv
  exact isDCRIE_map_of_concave expMeasure_one_Iio_zero hφ (by fun_prop) (by fun_prop)
    (fun x _ ↦ hφ_deriv x) (fun x _ ↦ Real.exp_pos (-x)) hconc
    (f := exponentialPDFReal 1) (fun t ht _ ↦ expMeasure_one_hasDerivAt_cdf ht)
    (isDCRIE_expMeasure zero_lt_one)

end JointDomainWitnesses

end Papers.arxiv_2603_16037
