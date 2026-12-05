module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Ronitt Rubinfeld, "Testing
   Bipartiteness in Logarithmic Rounds", arXiv:2606.13583, https://arxiv.org/abs/2606.13583.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_13583.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Lemmas (Appendix A)

This module proves Lemmas A.2–A.5 in Appendix A of Fei and Rubinfeld,
*"Testing Bipartiteness in Logarithmic Rounds"* (`arXiv:2606.13583`), unconditionally under
standard Lean axioms:

- `basic_calculus_antitone` (`lem:basic_calculus`): monotonicity of the ratio of integrals.
- `two_point_information_ineq` (`lem:two_point_ineq`, `eq:two_point_ineq`): the binary entropy /
  Hellinger inequality `\varphi(a) + \varphi(b) - 2 \varphi((a+b)/2) \ge a + b - 2\sqrt{ab}`.
- `norm_sqrt_sub_le` and `inner_sqrt_le` (`lem:norm_ineq`): `L^2`/`L^1` square-root norm
  inequalities on `L^2(\mu)`.
- `binomial_even_odd_tv_eq` and `central_binom_div_pow_le` (`lem:binomial_distributions`):
  exact total variation distance `2^{-2t} \binom{2t}{t} \le (2t)^{-1/2}` between even and
  shifted-odd binomial distributions.
-/

public section

namespace Papers.arxiv_2606_13583

open Finset BigOperators MeasureTheory Filter Topology
open Cslib.WeightedCut Cslib.Probability.PMF

/-! ### Lemma A.5: Basic Calculus (`lem:basic_calculus`) -/

section BasicCalculus

/-- **Lemma A.5 (Basic Calculus)** (`lem:basic_calculus`): if `f₁, f₂ : (0, 1) → ℝ` are
continuous with `f₂ > 0` on `(0, 1)`, integrable on `[0, x]` for every `x ∈ (0, 1)`, and
`f₁ / f₂` is nonincreasing on `(0, 1)`, then `(∫ t in 0..x, f₁ t) / (∫ t in 0..x, f₂ t)` is
nonincreasing on `(0, 1)`. -/
theorem basic_calculus_antitone {f₁ f₂ : ℝ → ℝ}
    (hf2_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < f₂ x)
    (hf1_cont : ContinuousOn f₁ (Set.Ioo 0 1))
    (hf2_cont : ContinuousOn f₂ (Set.Ioo 0 1))
    (hf1_int : ∀ x ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable f₁ volume 0 x)
    (hf2_int : ∀ x ∈ Set.Ioo (0 : ℝ) 1, IntervalIntegrable f₂ volume 0 x)
    (hanti : AntitoneOn (fun x ↦ f₁ x / f₂ x) (Set.Ioo 0 1)) :
    AntitoneOn
      (fun x ↦ (∫ t in (0 : ℝ)..x, f₁ t) / (∫ t in (0 : ℝ)..x, f₂ t))
      (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  dsimp only
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  set a₁ := ∫ t in (0 : ℝ)..x, f₁ t
  set a₂ := ∫ t in (0 : ℝ)..x, f₂ t
  set b₁ := ∫ t in x..y, f₁ t
  set b₂ := ∫ t in x..y, f₂ t
  have hx0 : 0 < x := hx.1
  have hy1 : y < 1 := hy.2
  have hsub_xy : Set.Icc x y ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun t ht ↦ ⟨lt_of_lt_of_le hx0 ht.1, lt_of_le_of_lt ht.2 hy1⟩
  have h1_xy : IntervalIntegrable f₁ volume x y :=
    (hf1_cont.mono hsub_xy).intervalIntegrable_of_Icc hxy
  have h2_xy : IntervalIntegrable f₂ volume x y :=
    (hf2_cont.mono hsub_xy).intervalIntegrable_of_Icc hxy
  have hadd1 : ∫ t in (0 : ℝ)..y, f₁ t = a₁ + b₁ :=
    (intervalIntegral.integral_add_adjacent_intervals (hf1_int x hx) h1_xy).symm
  have hadd2 : ∫ t in (0 : ℝ)..y, f₂ t = a₂ + b₂ :=
    (intervalIntegral.integral_add_adjacent_intervals (hf2_int x hx) h2_xy).symm
  have ha2_pos : 0 < a₂ := by
    have hmid : x / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
    have hsub_mx : Set.Icc (x / 2) x ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩
    have h2_0m : IntervalIntegrable f₂ volume 0 (x / 2) := hf2_int (x / 2) hmid
    have h2_mx : IntervalIntegrable f₂ volume (x / 2) x :=
      (hf2_cont.mono hsub_mx).intervalIntegrable_of_Icc (by linarith)
    have hsplit : a₂ = (∫ t in (0 : ℝ)..(x / 2), f₂ t) + ∫ t in (x / 2)..x, f₂ t :=
      (intervalIntegral.integral_add_adjacent_intervals h2_0m h2_mx).symm
    have hfirst_nn : 0 ≤ ∫ t in (0 : ℝ)..(x / 2), f₂ t := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict (by linarith) ?_
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (hf2_pos t ⟨ht.1, by linarith [ht.2, hx.2]⟩).le
    have hsecond_pos : 0 < ∫ t in (x / 2)..x, f₂ t :=
      intervalIntegral.integral_pos (by linarith) (hf2_cont.mono hsub_mx)
        (fun t ht ↦ (hf2_pos t ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩).le)
        ⟨x, ⟨by linarith, le_rfl⟩, hf2_pos x hx⟩
    linarith
  have hb2_pos : 0 < b₂ :=
    intervalIntegral.integral_pos hlt (hf2_cont.mono hsub_xy)
      (fun t ht ↦ (hf2_pos t ⟨lt_trans hx0 ht.1, lt_of_le_of_lt ht.2 hy1⟩).le)
      ⟨x, ⟨le_rfl, hxy⟩, hf2_pos x hx⟩
  set r := f₁ x / f₂ x
  have ha_ge : r * a₂ ≤ a₁ := by
    have hconst : r * a₂ = ∫ t in (0 : ℝ)..x, r * f₂ t :=
      (intervalIntegral.integral_const_mul r f₂).symm
    rw [hconst]
    refine intervalIntegral.integral_mono_ae_restrict hx0.le ((hf2_int x hx).const_mul r)
      (hf1_int x hx) ?_
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_lt ht.2 hx.2⟩
    have hratio : r ≤ f₁ t / f₂ t := hanti ht_oo hx ht.2
    exact (le_div_iff₀ (hf2_pos t ht_oo)).mp hratio
  have hb_le : b₁ ≤ r * b₂ := by
    have hconst : r * b₂ = ∫ t in x..y, r * f₂ t :=
      (intervalIntegral.integral_const_mul r f₂).symm
    rw [hconst]
    refine intervalIntegral.integral_mono_ae_restrict hxy h1_xy (h2_xy.const_mul r) ?_
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hx0 ht.1, lt_of_le_of_lt ht.2 hy1⟩
    have hratio : f₁ t / f₂ t ≤ r := hanti hx ht_oo ht.1.le
    exact (div_le_iff₀ (hf2_pos t ht_oo)).mp hratio
  rw [hadd1, hadd2, div_le_div_iff₀ (by positivity) ha2_pos]
  nlinarith

end BasicCalculus

/-! ### Lemma A.4: Information Inequality (`lem:two_point_ineq`) -/

section InformationInequality

/-- The binary-entropy kernel `\varphi(x) = x \log_2 x` (`lem:two_point_ineq`). -/
noncomputable def phiInfo (x : ℝ) : ℝ :=
  x * Real.logb 2 x

theorem phiInfo_eq (x : ℝ) : phiInfo x = x * Real.logb 2 x := by
  rfl

theorem phiInfo_zero : phiInfo 0 = 0 := by
  simp [phiInfo]

theorem convexOn_phiInfo : ConvexOn ℝ (Set.Ici (0 : ℝ)) phiInfo := by
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  have hfun : phiInfo = fun x ↦ (Real.log 2)⁻¹ • (x * Real.log x) := by
    ext x
    simp only [phiInfo, Real.logb, smul_eq_mul]
    ring
  rw [hfun]
  exact Real.convexOn_mul_log.smul hlog2

theorem self_sub_one_div_log_two_le_phiInfo {x : ℝ} (hx : 0 ≤ x) :
    (x - 1) / Real.log 2 ≤ phiInfo x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : x - 1 ≤ x * Real.log x := by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simp
    · have := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at this
      have hmul := mul_le_mul_of_nonneg_left this hpos.le
      rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at hmul
      linarith
  rw [phiInfo, Real.logb, mul_div_assoc', div_le_div_iff_of_pos_right hlog2]
  exact h1

private theorem hasDerivAt_half_log_ratio {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun x ↦ (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)))
      ((1 - t ^ 2)⁻¹) t := by
  have hp : 0 < 1 + t := by linarith
  have hm : 0 < 1 - t := by linarith
  have ha : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  have hb : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h1 : HasDerivAt (fun x ↦ (1 + x) / (1 - x))
      ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t := ha.div hb hm.ne'
  have h2 : HasDerivAt (fun x ↦ Real.log ((1 + x) / (1 - x)))
      (((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) / ((1 + t) / (1 - t))) t :=
    h1.log (div_pos hp hm).ne'
  have h3 := h2.const_mul (1 / 2 : ℝ)
  convert h3 using 1
  have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith
  field_simp [hp.ne', hm.ne', hsq]
  ring

private theorem hasDerivAt_div_sqrt_one_sub_sq {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun x ↦ x / Real.sqrt (1 - x ^ 2))
      (((1 - t ^ 2) * Real.sqrt (1 - t ^ 2))⁻¹) t := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith
  have hsq : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * t) t := by
    have h := (hasDerivAt_pow 2 t).const_sub 1
    convert h using 1
    ring
  have hrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
      ((-2 * t) / (2 * Real.sqrt (1 - t ^ 2))) t :=
    hsq.sqrt hpos.ne'
  have hq : HasDerivAt (fun x : ℝ ↦ x / Real.sqrt (1 - x ^ 2))
      ((1 * Real.sqrt (1 - t ^ 2) - t * ((-2 * t) / (2 * Real.sqrt (1 - t ^ 2)))) /
        (Real.sqrt (1 - t ^ 2)) ^ 2) t :=
    (hasDerivAt_id t).div hrt (Real.sqrt_pos.mpr hpos).ne'
  convert hq using 1
  have hsr : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [Real.sq_sqrt hpos.le]
  field_simp [hpos.ne', hsr]
  rw [Real.sq_sqrt hpos.le]
  ring

private theorem hasDerivAt_symm_entropy {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun x ↦ (1 / 2 : ℝ) * ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)))
      ((1 / 2 : ℝ) * Real.log ((1 + t) / (1 - t))) t := by
  have hp : 0 < 1 + t := by linarith
  have hm : 0 < 1 - t := by linarith
  have hlin_a : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  have hlin_b : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have ha : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x))
      ((Real.log (1 + t) + 1) * 1) t :=
    (Real.hasDerivAt_mul_log hp.ne').comp t hlin_a
  have hb : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
      ((Real.log (1 - t) + 1) * (-1)) t :=
    (Real.hasDerivAt_mul_log hm.ne').comp t hlin_b
  have hsum := (ha.add hb).const_mul (1 / 2 : ℝ)
  convert hsum using 1
  rw [Real.log_div hp.ne' hm.ne']
  ring

private theorem hasDerivAt_one_sub_sqrt {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun x : ℝ ↦ 1 - Real.sqrt (1 - x ^ 2))
      (t / Real.sqrt (1 - t ^ 2)) t := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith
  have hsq : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * t) t := by
    have h := (hasDerivAt_pow 2 t).const_sub 1
    convert h using 1
    ring
  have hrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
      ((-2 * t) / (2 * Real.sqrt (1 - t ^ 2))) t :=
    hsq.sqrt hpos.ne'
  have hsub := hrt.const_sub 1
  convert hsub using 1
  ring

private theorem two_point_unit_interval {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    phiInfo ((1 + x) / 2) + phiInfo ((1 - x) / 2) + 1 ≥ 1 - Real.sqrt (1 - x ^ 2) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · simp [phiInfo]
    norm_num
  rcases eq_or_lt_of_le hx1 with rfl | hx1'
  · simp [phiInfo]
  let f₁ : ℝ → ℝ := fun t ↦ (1 - t ^ 2)⁻¹
  let f₂ : ℝ → ℝ := fun t ↦ ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2))⁻¹
  let g₁ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.log ((1 + t) / (1 - t))
  let g₂ : ℝ → ℝ := fun t ↦ t / Real.sqrt (1 - t ^ 2)
  have hf1_cont_Icc : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn f₁ (Set.Icc 0 a) := by
    intro a ha
    refine ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_pow 2)) fun t ht ↦ ?_
    exact (by nlinarith [ht.1, ht.2, ha.2] : (0 : ℝ) < 1 - t ^ 2).ne'
  have hf2_cont_Icc : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn f₂ (Set.Icc 0 a) := by
    intro a ha
    refine ContinuousOn.inv₀
      ((continuousOn_const.sub (continuousOn_pow 2)).mul
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (continuousOn_pow 2))))
      fun t ht ↦ ?_
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, ha.2]
    exact (mul_pos hpos (Real.sqrt_pos.mpr hpos)).ne'
  have hg1_int : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∫ t in (0 : ℝ)..a, f₁ t = g₁ a := by
    intro a ha
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ by
        rw [Set.uIcc_of_le ha.1.le] at ht
        exact hasDerivAt_half_log_ratio (by linarith [ht.1]) (by linarith [ht.2, ha.2]))
      ((hf1_cont_Icc a ha).intervalIntegrable_of_Icc ha.1.le)
    rw [hftc]
    simp [g₁]
  have hg2_int : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∫ t in (0 : ℝ)..a, f₂ t = g₂ a := by
    intro a ha
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ by
        rw [Set.uIcc_of_le ha.1.le] at ht
        exact hasDerivAt_div_sqrt_one_sub_sq (by linarith [ht.1]) (by linarith [ht.2, ha.2]))
      ((hf2_cont_Icc a ha).intervalIntegrable_of_Icc ha.1.le)
    rw [hftc]
    simp [g₂]
  have hg_anti : AntitoneOn (fun t ↦ g₁ t / g₂ t) (Set.Ioo 0 1) := by
    have hstep1 := basic_calculus_antitone (f₁ := f₁) (f₂ := f₂)
      (fun t ht ↦ inv_pos.mpr (mul_pos (by nlinarith [ht.1, ht.2])
        (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2]))))
      (ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_pow 2))
        fun t ht ↦ (by nlinarith [ht.1, ht.2] : (0 : ℝ) < 1 - t ^ 2).ne')
      (ContinuousOn.inv₀ ((continuousOn_const.sub (continuousOn_pow 2)).mul
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (continuousOn_pow 2))))
        fun t ht ↦ (mul_pos (by nlinarith [ht.1, ht.2] : (0 : ℝ) < 1 - t ^ 2)
          (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2]))).ne')
      (fun a ha ↦ (hf1_cont_Icc a ha).intervalIntegrable_of_Icc ha.1.le)
      (fun a ha ↦ (hf2_cont_Icc a ha).intervalIntegrable_of_Icc ha.1.le)
      (fun a ha b hb hab ↦ by
        dsimp only
        have hratio : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f₁ t / f₂ t = Real.sqrt (1 - t ^ 2) := by
          intro t ht
          have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
          simp only [f₁, f₂]
          field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
        rw [hratio a ha, hratio b hb]
        exact Real.sqrt_le_sqrt (by nlinarith [ha.1, hb.1]))
    intro a ha b hb hab
    simpa only [← hg1_int a ha, ← hg2_int a ha, ← hg1_int b hb, ← hg2_int b hb] using
      hstep1 ha hb hab
  let G₁ : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t))
  let G₂ : ℝ → ℝ := fun t ↦ 1 - Real.sqrt (1 - t ^ 2)
  have hg1_cont_Icc : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn g₁ (Set.Icc 0 a) := by
    intro a ha
    refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
    · exact (continuousOn_const.add continuousOn_id).div
        (continuousOn_const.sub continuousOn_id) fun t ht ↦ by linarith [ht.2, ha.2]
    · intro t ht
      exact (div_pos (by linarith [ht.1]) (by linarith [ht.2, ha.2])).ne'
  have hg2_cont_Icc : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn g₂ (Set.Icc 0 a) := by
    intro a ha
    refine continuousOn_id.div
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (continuousOn_pow 2)))
      fun t ht ↦ (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2, ha.2])).ne'
  have hG1_int : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∫ t in (0 : ℝ)..a, g₁ t = G₁ a := by
    intro a ha
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ by
        rw [Set.uIcc_of_le ha.1.le] at ht
        exact hasDerivAt_symm_entropy (by linarith [ht.1]) (by linarith [ht.2, ha.2]))
      ((hg1_cont_Icc a ha).intervalIntegrable_of_Icc ha.1.le)
    rw [hftc]
    simp [G₁]
  have hG2_int : ∀ a ∈ Set.Ioo (0 : ℝ) 1, ∫ t in (0 : ℝ)..a, g₂ t = G₂ a := by
    intro a ha
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ by
        rw [Set.uIcc_of_le ha.1.le] at ht
        exact hasDerivAt_one_sub_sqrt (by linarith [ht.1]) (by linarith [ht.2, ha.2]))
      ((hg2_cont_Icc a ha).intervalIntegrable_of_Icc ha.1.le)
    rw [hftc]
    simp [G₂]
  have hG_anti : AntitoneOn (fun t ↦ G₁ t / G₂ t) (Set.Ioo 0 1) := by
    have hstep2 := basic_calculus_antitone (f₁ := g₁) (f₂ := g₂)
      (fun t ht ↦ div_pos ht.1 (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])))
      (continuousOn_const.mul (ContinuousOn.log
        ((continuousOn_const.add continuousOn_id).div
          (continuousOn_const.sub continuousOn_id) fun t ht ↦ by linarith [ht.2])
        fun t ht ↦ (div_pos (by linarith [ht.1]) (by linarith [ht.2])).ne'))
      (continuousOn_id.div
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (continuousOn_pow 2)))
        fun t ht ↦ (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])).ne')
      (fun a ha ↦ (hg1_cont_Icc a ha).intervalIntegrable_of_Icc ha.1.le)
      (fun a ha ↦ (hg2_cont_Icc a ha).intervalIntegrable_of_Icc ha.1.le)
      hg_anti
    intro a ha b hb hab
    simpa only [← hG1_int a ha, ← hG2_int a ha, ← hG1_int b hb, ← hG2_int b hb] using
      hstep2 ha hb hab
  have hG1_cont : Continuous G₁ := by
    refine continuous_const.mul (Continuous.add ?_ ?_)
    · exact Real.continuous_mul_log.comp (continuous_const.add continuous_id)
    · exact Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have hG2_cont : Continuous G₂ :=
    continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
  have htend : Tendsto (fun t ↦ G₁ t / G₂ t) (𝓝[<] (1 : ℝ)) (𝓝 (Real.log 2)) := by
    have h1 : Tendsto G₁ (𝓝[<] (1 : ℝ)) (𝓝 (Real.log 2)) := by
      have hc : Tendsto G₁ (𝓝[<] (1 : ℝ)) (𝓝 (G₁ 1)) :=
        (hG1_cont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hval : G₁ 1 = Real.log 2 := by
        simp only [G₁, sub_self, zero_mul, add_zero]
        norm_num
        ring
      rwa [hval] at hc
    have h2 : Tendsto G₂ (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      have hc : Tendsto G₂ (𝓝[<] (1 : ℝ)) (𝓝 (G₂ 1)) :=
        (hG2_cont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hval : G₂ 1 = 1 := by simp [G₂]
      rwa [hval] at hc
    have hdiv : Tendsto (fun t ↦ G₁ t / G₂ t) (𝓝[<] (1 : ℝ)) (𝓝 (Real.log 2 / 1)) :=
      h1.div h2 one_ne_zero
    rwa [div_one] at hdiv
  have hbound : Real.log 2 ≤ G₁ x / G₂ x := by
    have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), G₁ t / G₂ t ≤ G₁ x / G₂ x := by
      have hmem : Set.Ioo x 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT hx1'
      filter_upwards [hmem] with t ht
      exact hG_anti ⟨hx0', hx1'⟩ ⟨lt_trans hx0' ht.1, ht.2⟩ ht.1.le
    exact le_of_tendsto htend hev
  have hG2_pos : 0 < G₂ x := by
    have hlt : Real.sqrt (1 - x ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      nlinarith
    linarith
  have hmul : Real.log 2 * G₂ x ≤ G₁ x := (le_div_iff₀ hG2_pos).mp hbound
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : G₂ x ≤ G₁ x / Real.log 2 := (le_div_iff₀ hlog2).mpr (by linarith)
  have hrewrite : phiInfo ((1 + x) / 2) + phiInfo ((1 - x) / 2) + 1 = G₁ x / Real.log 2 := by
    simp only [phiInfo, G₁, Real.logb]
    have hp : 0 < 1 + x := by linarith
    have hm : 0 < 1 - x := by linarith
    rw [Real.log_div hp.ne' two_ne_zero, Real.log_div hm.ne' two_ne_zero]
    field_simp [hlog2.ne']
    ring
  rw [hrewrite]
  exact hdiv

/-- **Lemma A.4 (Information inequality)** (`lem:two_point_ineq`, `eq:two_point_ineq`):
for any `a, b ≥ 0`,
`\varphi(a) + \varphi(b) - 2 \varphi((a + b) / 2) \ge a + b - 2 \sqrt{a b}`
where `\varphi(x) = x \log_2 x`. -/
theorem two_point_information_ineq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    phiInfo a + phiInfo b - 2 * phiInfo ((a + b) / 2) ≥ a + b - 2 * Real.sqrt (a * b) := by
  wlog hba : b ≤ a generalizing a b
  · have := this hb ha (le_of_not_ge hba)
    rw [add_comm b a, mul_comm b a] at this
    linarith
  by_cases hsum : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, phiInfo]
  have hpos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
  set lam := (a + b) / 2
  have hlam : 0 < lam := by positivity
  set x := (a - b) / (a + b)
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hpos.le
  have hx1 : x ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hunit := two_point_unit_interval hx0 hx1
  have ha_eq : a = 2 * lam * ((1 + x) / 2) := by
    simp only [lam, x]; field_simp [hpos.ne']; ring
  have hb_eq : b = 2 * lam * ((1 - x) / 2) := by
    simp only [lam, x]; field_simp [hpos.ne']; ring
  have hscale : ∀ u : ℝ, 0 ≤ u → phiInfo (2 * lam * u) =
      2 * lam * phiInfo u + 2 * lam * u * Real.logb 2 (2 * lam) := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hu'
    · simp [phiInfo]
    · simp only [phiInfo, Real.logb_mul (by positivity : (2 * lam) ≠ 0) hu'.ne']
      ring
  have hphi_a := hscale ((1 + x) / 2) (by linarith)
  have hphi_b := hscale ((1 - x) / 2) (by linarith)
  have hphi_mid : phiInfo ((a + b) / 2) = lam * (Real.logb 2 (2 * lam) - 1) := by
    have heq : (a + b) / 2 = lam := rfl
    rw [heq, phiInfo]
    have h2 : Real.logb 2 (2 * lam) = 1 + Real.logb 2 lam := by
      rw [Real.logb_mul two_ne_zero hlam.ne', Real.logb_self_eq_one (by norm_num)]
    nlinarith
  have hsqrt : Real.sqrt (a * b) = lam * Real.sqrt (1 - x ^ 2) := by
    have hab_eq : a * b = lam ^ 2 * (1 - x ^ 2) := by
      rw [ha_eq, hb_eq]
      ring
    rw [hab_eq, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
  have hLHS : phiInfo a + phiInfo b - 2 * phiInfo ((a + b) / 2) =
      2 * lam * (phiInfo ((1 + x) / 2) + phiInfo ((1 - x) / 2) + 1) := by
    rw [ha_eq, hb_eq, hphi_a, hphi_b, ← ha_eq, ← hb_eq, hphi_mid]
    ring
  have hRHS : a + b - 2 * Real.sqrt (a * b) = 2 * lam * (1 - Real.sqrt (1 - x ^ 2)) := by
    rw [hsqrt]
    simp only [lam]
    ring
  rw [hLHS, hRHS]
  nlinarith

end InformationInequality

/-! ### Lemma A.3: Norm Inequalities (`lem:norm_ineq`) -/

section NormInequalities

variable {V : Type*} [Fintype V]

/-- **Lemma A.3(1) (Norm inequalities)** (`lem:norm_ineq`): for nonnegative `f, g ∈ L^2(\mu)`,
`\|\sqrt{f} - \sqrt{g}\|_2 \le \sqrt{\|f - g\|_1}`. -/
theorem norm_sqrt_sub_le (A : V → V → ℕ) {f g : V → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    l2NormMu A (fun i ↦ Real.sqrt (f i) - Real.sqrt (g i)) ≤
      Real.sqrt (l1NormMu A (f - g)) := by
  rw [l2NormMu_eq_sqrt, innerMu_eq_sum, l1NormMu_eq_sum]
  refine Real.sqrt_le_sqrt (sum_le_sum fun i _ ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_ (degWeight_nonneg A i)
  have hpt : (Real.sqrt (f i) - Real.sqrt (g i)) * (Real.sqrt (f i) - Real.sqrt (g i)) ≤
      |f i - g i| := by
    have hsf := Real.sqrt_nonneg (f i)
    have hsg := Real.sqrt_nonneg (g i)
    have h1 : (Real.sqrt (f i) - Real.sqrt (g i)) * (Real.sqrt (f i) + Real.sqrt (g i)) =
        f i - g i := by
      have := Real.mul_self_sqrt (hf i)
      have := Real.mul_self_sqrt (hg i)
      nlinarith
    have h2 : |Real.sqrt (f i) - Real.sqrt (g i)| ≤ Real.sqrt (f i) + Real.sqrt (g i) := by
      rw [abs_le]
      constructor <;> linarith
    have habs : |Real.sqrt (f i) + Real.sqrt (g i)| = Real.sqrt (f i) + Real.sqrt (g i) :=
      abs_of_nonneg (by linarith)
    calc (Real.sqrt (f i) - Real.sqrt (g i)) * (Real.sqrt (f i) - Real.sqrt (g i))
        = |Real.sqrt (f i) - Real.sqrt (g i)| * |Real.sqrt (f i) - Real.sqrt (g i)| := by
          rw [← sq, ← sq, sq_abs]
      _ ≤ |Real.sqrt (f i) - Real.sqrt (g i)| * (Real.sqrt (f i) + Real.sqrt (g i)) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |Real.sqrt (f i) - Real.sqrt (g i)| * |Real.sqrt (f i) + Real.sqrt (g i)| := by
          rw [habs]
      _ = |f i - g i| := by rw [← abs_mul, h1]
  simpa only [Pi.sub_apply] using hpt

/-- **Lemma A.3(2) (Norm inequalities)** (`lem:norm_ineq`): for probability density functions
`f, g`, `\langle \sqrt{f}, \sqrt{g} \rangle \le \sqrt{2 - \|f - g\|_1}`. -/
theorem inner_sqrt_le (A : V → V → ℕ) {f g : V → ℝ}
    (hf : IsProbDensity A f) (hg : IsProbDensity A g) :
    innerMu A (fun i ↦ Real.sqrt (f i)) (fun i ↦ Real.sqrt (g i)) ≤
      Real.sqrt (2 - l1NormMu A (f - g)) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hprod : ∀ i : V, Real.sqrt (f i) * Real.sqrt (g i) =
      Real.sqrt (min (f i) (g i)) * Real.sqrt (max (f i) (g i)) := by
    intro i
    rcases le_total (f i) (g i) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  have hcs := innerMu_sq_le A (fun i ↦ Real.sqrt (min (f i) (g i)))
    (fun i ↦ Real.sqrt (max (f i) (g i)))
  have hlhs : innerMu A (fun i ↦ Real.sqrt (f i)) (fun i ↦ Real.sqrt (g i)) =
      innerMu A (fun i ↦ Real.sqrt (min (f i) (g i))) (fun i ↦ Real.sqrt (max (f i) (g i))) := by
    rw [innerMu_eq_sum, innerMu_eq_sum]
    exact sum_congr rfl fun i _ ↦ by rw [hprod i]
  have hmin : innerMu A (fun i ↦ Real.sqrt (min (f i) (g i)))
      (fun i ↦ Real.sqrt (min (f i) (g i))) = 1 - (1 / 2 : ℝ) * l1NormMu A (f - g) := by
    have hpt : ∀ i, Real.sqrt (min (f i) (g i)) * Real.sqrt (min (f i) (g i)) =
        (f i + g i - |f i - g i|) / 2 := by
      intro i
      rw [Real.mul_self_sqrt (le_min (hf.nonneg i) (hg.nonneg i))]
      rcases le_total (f i) (g i) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    rw [innerMu_eq_sum]
    simp_rw [hpt]
    have hsum_f : ∑ i : V, degWeight A i * f i = 1 := by
      rw [← l1NormMu_eq_sum_of_nonneg hf.nonneg, hf.l1Norm_eq_one]
    have hsum_g : ∑ i : V, degWeight A i * g i = 1 := by
      rw [← l1NormMu_eq_sum_of_nonneg hg.nonneg, hg.l1Norm_eq_one]
    have hexp : ∑ i : V, degWeight A i * ((f i + g i - |f i - g i|) / 2) =
        (1 / 2 : ℝ) * (∑ i : V, degWeight A i * f i) +
        (1 / 2 : ℝ) * (∑ i : V, degWeight A i * g i) -
        (1 / 2 : ℝ) * l1NormMu A (f - g) := by
      rw [l1NormMu_eq_sum]
      simp only [Pi.sub_apply, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ by ring
    rw [hexp, hsum_f, hsum_g]
    ring
  have hmax_le : innerMu A (fun i ↦ Real.sqrt (max (f i) (g i)))
      (fun i ↦ Real.sqrt (max (f i) (g i))) ≤ 2 := by
    have hpt : ∀ i, Real.sqrt (max (f i) (g i)) * Real.sqrt (max (f i) (g i)) ≤ f i + g i := by
      intro i
      rw [Real.mul_self_sqrt (le_max_of_le_left (hf.nonneg i))]
      exact max_le (by linarith [hg.nonneg i]) (by linarith [hf.nonneg i])
    have hsum_f : ∑ i : V, degWeight A i * f i = 1 := by
      rw [← l1NormMu_eq_sum_of_nonneg hf.nonneg, hf.l1Norm_eq_one]
    have hsum_g : ∑ i : V, degWeight A i * g i = 1 := by
      rw [← l1NormMu_eq_sum_of_nonneg hg.nonneg, hg.l1Norm_eq_one]
    rw [innerMu_eq_sum]
    calc ∑ i : V, degWeight A i * (Real.sqrt (max (f i) (g i)) * Real.sqrt (max (f i) (g i)))
        ≤ ∑ i : V, degWeight A i * (f i + g i) :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpt i) (degWeight_nonneg A i)
      _ = (∑ i : V, degWeight A i * f i) + ∑ i : V, degWeight A i * g i := by
          simp_rw [mul_add, sum_add_distrib]
      _ = 2 := by rw [hsum_f, hsum_g]; norm_num
  have hmin_nn : 0 ≤ 1 - (1 / 2 : ℝ) * l1NormMu A (f - g) := by
    rw [← hmin]
    exact innerMu_self_nonneg A _
  rw [hlhs]
  calc innerMu A (fun i ↦ Real.sqrt (min (f i) (g i)))
          (fun i ↦ Real.sqrt (max (f i) (g i))) ^ 2
      ≤ (1 - (1 / 2 : ℝ) * l1NormMu A (f - g)) *
          innerMu A (fun i ↦ Real.sqrt (max (f i) (g i)))
            (fun i ↦ Real.sqrt (max (f i) (g i))) := by
        rw [← hmin]; exact hcs
    _ ≤ (1 - (1 / 2 : ℝ) * l1NormMu A (f - g)) * 2 :=
        mul_le_mul_of_nonneg_left hmax_le hmin_nn
    _ = 2 - l1NormMu A (f - g) := by ring

end NormInequalities

/-! ### Lemma A.2: Binomial Distributions (`lem:binomial_distributions`) -/

section BinomialDistributions

/-- The symmetric binomial probability weight `p_k = 2^{-m} \binom{m}{k}`. -/
noncomputable def binomProb (m k : ℕ) : ℝ :=
  (Nat.choose m k : ℝ) / (2 : ℝ) ^ m

theorem binomProb_eq (m k : ℕ) : binomProb m k = (Nat.choose m k : ℝ) / (2 : ℝ) ^ m := by
  rfl

theorem binomProb_nonneg (m k : ℕ) : 0 ≤ binomProb m k := by
  unfold binomProb; positivity

theorem binomProb_pos_of_le {m k : ℕ} (hk : k ≤ m) : 0 < binomProb m k := by
  unfold binomProb
  have hch : 0 < Nat.choose m k := Nat.choose_pos hk
  positivity

theorem binomProb_symm {m k : ℕ} (hk : k ≤ m) : binomProb m (m - k) = binomProb m k := by
  unfold binomProb
  rw [Nat.choose_symm hk]

/-- The symmetric binomial distribution `\mathrm{Bin}(m, 1/2)` on `Fin (m + 1)`. -/
noncomputable def binomPMF (m : ℕ) : PMF (Fin (m + 1)) :=
  PMF.ofFintype (fun k ↦ ENNReal.ofReal (binomProb m k.val)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ binomProb_nonneg m k.val)]
    have hsum : ∑ k : Fin (m + 1), binomProb m k.val = 1 := by
      unfold binomProb
      rw [← sum_div, Fin.sum_univ_eq_sum_range (fun j ↦ (Nat.choose m j : ℝ))]
      have hch : ∑ j ∈ range (m + 1), (Nat.choose m j : ℝ) = (2 : ℝ) ^ m := by
        exact_mod_cast Nat.sum_range_choose m
      rw [hch, div_self (by positivity)]
    rw [hsum, ENNReal.ofReal_one])

theorem binomPMF_toReal (m : ℕ) (k : Fin (m + 1)) :
    (binomPMF m k).toReal = binomProb m k.val := by
  change (ENNReal.ofReal (binomProb m k.val)).toReal = binomProb m k.val
  exact ENNReal.toReal_ofReal (binomProb_nonneg m k.val)

/-- `\nu_0`: `X \sim \mathrm{Bin}(2t, 1/2)` conditioned on `X` being even
(`lem:binomial_distributions`). -/
noncomputable def binomEvenPMF (t : ℕ) (ht : 0 < t) : PMF (Fin (2 * t + 1)) :=
  PMF.ofFintype
    (fun k ↦ ENNReal.ofReal (if Even k.val then 2 * binomProb (2 * t) k.val else 0)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by
        split_ifs
        · exact mul_nonneg (by norm_num) (binomProb_nonneg (2 * t) k.val)
        · exact le_rfl)]
      have hsum : ∑ k : Fin (2 * t + 1),
          (if Even k.val then 2 * binomProb (2 * t) k.val else 0) = 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ if Even j then 2 * binomProb (2 * t) j else 0),
          ← sum_filter]
        have hfact : ∑ j ∈ (range (2 * t + 1)).filter Even, 2 * binomProb (2 * t) j =
            (2 / (2 : ℝ) ^ (2 * t)) *
              ∑ j ∈ (range (2 * t + 1)).filter Even, (Nat.choose (2 * t) j : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ ↦ ?_
          unfold binomProb; ring
        rw [hfact, sum_choose_even (by omega)]
        have h2 : (2 : ℝ) ^ (2 * t) ≠ 0 := by positivity
        field_simp [h2]
      rw [hsum, ENNReal.ofReal_one])

/-- `\nu_1`: `X + 1` where `X \sim \mathrm{Bin}(2t, 1/2)` conditioned on `X` being odd
(`lem:binomial_distributions`). -/
noncomputable def binomOddPlusOnePMF (t : ℕ) (ht : 0 < t) : PMF (Fin (2 * t + 1)) :=
  PMF.ofFintype
    (fun k ↦ ENNReal.ofReal
      (if Even k.val ∧ 0 < k.val then 2 * binomProb (2 * t) (k.val - 1) else 0)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by
        split_ifs
        · exact mul_nonneg (by norm_num) (binomProb_nonneg (2 * t) (k.val - 1))
        · exact le_rfl)]
      have hsum : ∑ k : Fin (2 * t + 1),
          (if Even k.val ∧ 0 < k.val then 2 * binomProb (2 * t) (k.val - 1) else 0) = 1 := by
        rw [Fin.sum_univ_eq_sum_range
          (fun j ↦ if Even j ∧ 0 < j then 2 * binomProb (2 * t) (j - 1) else 0)]
        have hbij : ∑ j ∈ range (2 * t + 1),
            (if Even j ∧ 0 < j then 2 * binomProb (2 * t) (j - 1) else 0) =
            ∑ m ∈ (range (2 * t + 1)).filter Odd, 2 * binomProb (2 * t) m := by
          rw [← sum_filter]
          refine sum_nbij (fun j ↦ j - 1) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [mem_filter, Finset.mem_range] at hj ⊢
            refine ⟨by omega, ?_⟩
            rcases hj.2.1 with ⟨k, hk⟩
            exact ⟨k - 1, by omega⟩
          · intro j₁ hj₁ j₂ hj₂ h
            simp only [mem_coe, mem_filter, Finset.mem_range] at hj₁ hj₂
            dsimp only at h
            omega
          · intro m hm
            simp only [mem_coe, mem_filter, Finset.mem_range] at hm
            refine ⟨m + 1, ?_, by dsimp only; omega⟩
            simp only [mem_coe, mem_filter, Finset.mem_range]
            rcases hm.2 with ⟨k, hk⟩
            exact ⟨by omega, ⟨k + 1, by omega⟩, by omega⟩
          · intro j _; rfl
        rw [hbij]
        have hfact : ∑ m ∈ (range (2 * t + 1)).filter Odd, 2 * binomProb (2 * t) m =
            (2 / (2 : ℝ) ^ (2 * t)) *
              ∑ m ∈ (range (2 * t + 1)).filter Odd, (Nat.choose (2 * t) m : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ ↦ ?_
          unfold binomProb; ring
        rw [hfact, sum_choose_odd (by omega)]
        have h2 : (2 : ℝ) ^ (2 * t) ≠ 0 := by positivity
        field_simp [h2]
      rw [hsum, ENNReal.ofReal_one])

/-- Helper: central binomial coefficient bound `(2^{-2t} \binom{2t}{t})^2 * (2t + 1) ≤ 1`. -/
theorem binomProb_central_sq_mul_le (t : ℕ) :
    binomProb (2 * t) t ^ 2 * (2 * t + 1 : ℝ) ≤ 1 := by
  induction t with
  | zero => simp [binomProb]
  | succ t ih =>
    have hrec : (Nat.choose (2 * (t + 1)) (t + 1) : ℝ) * (t + 1) =
        2 * (2 * t + 1) * (Nat.choose (2 * t) t : ℝ) := by
      have hnat : Nat.choose (2 * (t + 1)) (t + 1) * (t + 1) =
          2 * (2 * t + 1) * Nat.choose (2 * t) t := by
        have h1 : Nat.choose (2 * t + 2) (t + 1) * (t + 1) =
            Nat.choose (2 * t + 1) t * (2 * t + 2) := by
          have := Nat.add_one_mul_choose_eq (2 * t + 1) t
          linarith
        have h2 : Nat.choose (2 * t + 1) (t + 1) * (t + 1) =
            Nat.choose (2 * t) t * (2 * t + 1) := by
          have h3 := Nat.add_one_mul_choose_eq (2 * t) t
          linarith
        have hsym : Nat.choose (2 * t + 1) t = Nat.choose (2 * t + 1) (t + 1) := by
          rw [← Nat.choose_symm (by omega : t ≤ 2 * t + 1)]
          congr 1; omega
        rw [hsym] at h1
        have h4 : (t + 1) * (2 * (2 * t + 1) * Nat.choose (2 * t) t) =
            (t + 1) * (Nat.choose (2 * (t + 1)) (t + 1) * (t + 1)) := by
          have heq : 2 * (t + 1) = 2 * t + 2 := by omega
          rw [heq]
          calc (t + 1) * (2 * (2 * t + 1) * Nat.choose (2 * t) t)
              = (2 * t + 2) * (Nat.choose (2 * t) t * (2 * t + 1)) := by ring
            _ = (2 * t + 2) * (Nat.choose (2 * t + 1) (t + 1) * (t + 1)) := by rw [← h2]
            _ = (t + 1) * (Nat.choose (2 * t + 1) (t + 1) * (2 * t + 2)) := by ring
            _ = (t + 1) * (Nat.choose (2 * t + 2) (t + 1) * (t + 1)) := by rw [← h1]
        exact (Nat.mul_left_cancel (Nat.succ_pos t) h4).symm
      exact_mod_cast hnat
    have hstep : binomProb (2 * (t + 1)) (t + 1) =
        ((2 * t + 1 : ℝ) / (2 * t + 2 : ℝ)) * binomProb (2 * t) t := by
      unfold binomProb
      have hpow : (2 : ℝ) ^ (2 * (t + 1)) = 4 * (2 : ℝ) ^ (2 * t) := by
        rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add]; norm_num; ring
      rw [hpow]
      have hne2 : (2 * t + 2 : ℝ) ≠ 0 := by positivity
      have hne3 : (2 : ℝ) ^ (2 * t) ≠ 0 := by positivity
      field_simp [hne2, hne3]
      nlinarith [hrec]
    rw [hstep, mul_pow]
    have hfrac : ((2 * t + 1 : ℝ) / (2 * t + 2 : ℝ)) ^ 2 * (2 * (t + 1 : ℝ) + 1) ≤
        2 * t + 1 := by
      rw [div_pow, mul_comm, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    have hnn : 0 ≤ binomProb (2 * t) t ^ 2 := sq_nonneg _
    have hcast : (2 * ↑(t + 1) + 1 : ℝ) = 2 * (t + 1 : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    calc ((2 * t + 1 : ℝ) / (2 * t + 2 : ℝ)) ^ 2 * binomProb (2 * t) t ^ 2 *
            (2 * (t + 1 : ℝ) + 1)
        = (((2 * t + 1 : ℝ) / (2 * t + 2 : ℝ)) ^ 2 * (2 * (t + 1 : ℝ) + 1)) *
            binomProb (2 * t) t ^ 2 := by ring
      _ ≤ (2 * t + 1 : ℝ) * binomProb (2 * t) t ^ 2 :=
          mul_le_mul_of_nonneg_right hfrac hnn
      _ = binomProb (2 * t) t ^ 2 * (2 * t + 1 : ℝ) := by ring
      _ ≤ 1 := ih

/-- `2^{-2t} \binom{2t}{t} \le (2t)^{-1/2}` for every positive integer `t`
(`lem:binomial_distributions`). -/
theorem central_binom_div_pow_le {t : ℕ} (ht : 0 < t) :
    binomProb (2 * t) t ≤ 1 / Real.sqrt (2 * t) := by
  have h2t : (0 : ℝ) < 2 * t := by exact_mod_cast (by omega : 0 < 2 * t)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr h2t)]
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [mul_pow, Real.sq_sqrt h2t.le, one_pow]
  have h := binomProb_central_sq_mul_le t
  nlinarith [sq_nonneg (binomProb (2 * t) t)]

/-- Exact binomial telescoping sum:
`p_0 + \sum_{i=1}^t |p_{2i} - p_{2i-1}| = p_t` for `p_k = 2^{-2t} \binom{2t}{k}`. -/
theorem binomProb_abs_diff_sum (t : ℕ) :
    binomProb (2 * t) 0 +
      ∑ i ∈ Finset.Icc 1 t, |binomProb (2 * t) (2 * i) - binomProb (2 * t) (2 * i - 1)| =
    binomProb (2 * t) t := by
  have hinc : ∀ k : ℕ, k < t → binomProb (2 * t) k ≤ binomProb (2 * t) (k + 1) := by
    intro k hk
    unfold binomProb
    gcongr
    have hnat : Nat.choose (2 * t) k * (2 * t - k) = Nat.choose (2 * t) (k + 1) * (k + 1) := by
      have := Nat.choose_succ_right_eq (2 * t) k
      linarith
    have : Nat.choose (2 * t) k ≤ Nat.choose (2 * t) (k + 1) := by
      have hle : k + 1 ≤ 2 * t - k := by omega
      have hmul : Nat.choose (2 * t) k * (k + 1) ≤ Nat.choose (2 * t) (k + 1) * (k + 1) := by
        calc Nat.choose (2 * t) k * (k + 1)
            ≤ Nat.choose (2 * t) k * (2 * t - k) := Nat.mul_le_mul_left _ hle
          _ = Nat.choose (2 * t) (k + 1) * (k + 1) := hnat
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)
    exact_mod_cast this
  have hsymm : ∀ k : ℕ, k ≤ 2 * t → binomProb (2 * t) (2 * t - k) = binomProb (2 * t) k := by
    intro k hk
    unfold binomProb
    rw [Nat.choose_symm hk]
  have hsplit : ∑ i ∈ Finset.Icc 1 t,
        |binomProb (2 * t) (2 * i) - binomProb (2 * t) (2 * i - 1)| =
      (∑ i ∈ Finset.Icc 1 (t / 2),
        (binomProb (2 * t) (2 * i) - binomProb (2 * t) (2 * i - 1))) +
      (∑ i ∈ Finset.Icc (t / 2 + 1) t,
        (binomProb (2 * t) (2 * i - 1) - binomProb (2 * t) (2 * i))) := by
    have hunion : Finset.Icc 1 t = Finset.Icc 1 (t / 2) ∪ Finset.Icc (t / 2 + 1) t := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (t / 2)) (Finset.Icc (t / 2 + 1) t) := by
      rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, sum_union hdisj]
    congr 1
    · refine sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_Icc] at hi
      have hle := hinc (2 * i - 1) (by omega)
      rw [show 2 * i - 1 + 1 = 2 * i by omega] at hle
      exact abs_of_nonneg (by linarith)
    · refine sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_Icc] at hi
      have hle := hinc (2 * t - 2 * i) (by omega)
      rw [show 2 * t - 2 * i + 1 = 2 * t - (2 * i - 1) by omega,
        hsymm (2 * i) (by omega), hsymm (2 * i - 1) (by omega)] at hle
      rw [abs_of_nonpos (by linarith)]
      ring
  have hreflect :
      ∑ i ∈ Finset.Icc (t / 2 + 1) t,
        (binomProb (2 * t) (2 * i - 1) - binomProb (2 * t) (2 * i)) =
      ∑ j ∈ range (t - t / 2), (binomProb (2 * t) (2 * j + 1) - binomProb (2 * t) (2 * j)) := by
    refine sum_nbij (fun i ↦ t - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [mem_coe, Finset.mem_Icc] at hi₁ hi₂; dsimp only at h; omega
    · intro j hj
      simp only [mem_coe, Finset.mem_range] at hj
      refine ⟨t - j, ?_, by dsimp only; omega⟩
      simp only [mem_coe, Finset.mem_Icc]; omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      have h1 : 2 * (t - i) + 1 = 2 * t - (2 * i - 1) := by omega
      have h2 : 2 * (t - i) = 2 * t - 2 * i := by omega
      rw [h1, h2, hsymm (2 * i - 1) (by omega), hsymm (2 * i) (by omega)]
  have htele :
      (∑ i ∈ Finset.Icc 1 (t / 2), (binomProb (2 * t) (2 * i) - binomProb (2 * t) (2 * i - 1))) +
      (∑ j ∈ range (t - t / 2), (binomProb (2 * t) (2 * j + 1) - binomProb (2 * t) (2 * j))) =
      ∑ m ∈ range t, (binomProb (2 * t) (m + 1) - binomProb (2 * t) m) := by
    have heven_part : (range t).filter (fun m ↦ Odd m) =
        (Finset.Icc 1 (t / 2)).image (fun i ↦ 2 * i - 1) := by
      ext m
      simp only [mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨hm, ⟨k, rfl⟩⟩
        exact ⟨k + 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
        exact ⟨by omega, ⟨i - 1, by omega⟩⟩
    have hodd_part : (range t).filter (fun m ↦ Even m) =
        (range (t - t / 2)).image (fun j ↦ 2 * j) := by
      ext m
      simp only [mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hm, ⟨k, rfl⟩⟩
        exact ⟨k, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨by omega, ⟨j, by omega⟩⟩
    have hpart := (sum_filter_add_sum_filter_not (range t) (fun m ↦ Odd m)
      (fun m ↦ binomProb (2 * t) (m + 1) - binomProb (2 * t) m)).symm
    have hnot : (range t).filter (fun m ↦ ¬Odd m) = (range t).filter (fun m ↦ Even m) := by
      ext m; simp [Nat.not_odd_iff_even]
    rw [hpart, hnot, heven_part, hodd_part]
    congr 1
    · rw [sum_image (by
        intro a ha b hb h; simp only [mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega)]
      refine sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_Icc] at hi
      rw [show 2 * i - 1 + 1 = 2 * i by omega]
    · rw [sum_image (by intro a _ b _ h; dsimp only at h; omega)]
  rw [hsplit, hreflect, htele, sum_range_sub (fun m ↦ binomProb (2 * t) m)]
  ring

/-- **Lemma A.2 (Binomial distributions)** (`lem:binomial_distributions`):
the total variation distance between `\nu_0` and `\nu_1` equals `2^{-2t} \binom{2t}{t}`,
which is at most `(2t)^{-1/2}`. -/
theorem binomial_even_odd_tv_eq {t : ℕ} (ht : 0 < t) :
    dist (binomEvenPMF t ht) (binomOddPlusOnePMF t ht) = binomProb (2 * t) t ∧
      binomProb (2 * t) t ≤ 1 / Real.sqrt (2 * t) := by
  refine ⟨?_, central_binom_div_pow_le ht⟩
  rw [Cslib.Probability.PMF.dist_eq]
  have hterm : ∀ k : Fin (2 * t + 1),
      |(binomEvenPMF t ht k).toReal - (binomOddPlusOnePMF t ht k).toReal| =
      if Even k.val then
        if k.val = 0 then 2 * binomProb (2 * t) 0
        else 2 * |binomProb (2 * t) k.val - binomProb (2 * t) (k.val - 1)|
      else 0 := by
    intro k
    have he : (binomEvenPMF t ht k).toReal =
        if Even k.val then 2 * binomProb (2 * t) k.val else 0 := by
      change (ENNReal.ofReal _).toReal = _
      exact ENNReal.toReal_ofReal (by split_ifs <;> positivity [binomProb_nonneg (2 * t) k.val])
    have ho : (binomOddPlusOnePMF t ht k).toReal =
        if Even k.val ∧ 0 < k.val then 2 * binomProb (2 * t) (k.val - 1) else 0 := by
      change (ENNReal.ofReal _).toReal = _
      exact ENNReal.toReal_ofReal (by
        split_ifs <;> positivity [binomProb_nonneg (2 * t) (k.val - 1)])
    rw [he, ho]
    by_cases hev : Even k.val
    · by_cases hk0 : k.val = 0
      · simp [hk0, abs_of_nonneg (binomProb_nonneg (2 * t) 0)]
      · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
        simp only [hev, hkpos, and_self, ↓reduceIte, hk0]
        rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    · simp [hev]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    if Even j then
      if j = 0 then 2 * binomProb (2 * t) 0
      else 2 * |binomProb (2 * t) j - binomProb (2 * t) (j - 1)|
    else 0)]
  have hreidx :
      ∑ j ∈ range (2 * t + 1),
        (if Even j then
          if j = 0 then 2 * binomProb (2 * t) 0
          else 2 * |binomProb (2 * t) j - binomProb (2 * t) (j - 1)|
        else 0) =
      2 * (binomProb (2 * t) 0 +
        ∑ i ∈ Finset.Icc 1 t, |binomProb (2 * t) (2 * i) - binomProb (2 * t) (2 * i - 1)|) := by
    rw [← sum_filter]
    have hfilt : (range (2 * t + 1)).filter Even = (range (t + 1)).image (fun i ↦ 2 * i) := by
      ext j
      simp only [mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hj, ⟨k, rfl⟩⟩; exact ⟨k, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨by omega, ⟨i, by omega⟩⟩
    rw [hfilt, sum_image (by intro a _ b _ h; dsimp only at h; omega),
      sum_range_eq_add_Ico _ (Nat.succ_pos t)]
    have hIco : Finset.Ico 1 (t + 1) = Finset.Icc 1 t := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco]
    simp only [mul_zero, ↓reduceIte, mul_add, mul_sum]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    have hne : 2 * i ≠ 0 := by omega
    simp [hne]
  rw [hreidx, binomProb_abs_diff_sum]
  ring

end BinomialDistributions


end Papers.arxiv_2606_13583
