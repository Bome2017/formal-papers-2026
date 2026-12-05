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

public import Papers.arxiv_2606_09067.Defs
public import Papers.arxiv_2606_09067.IntegralReduction
public import Papers.arxiv_2606_09067.LowerBound
public import Papers.arxiv_2606_09067.UpperBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Main Theorems and Corollaries for Weighted Hardy Inequalities in $L_p$

Complete unconditional formalization of Theorem 1.1 (`\label{th01}`, Dimitrov–Gadjev–Ismail 2024),
Theorem 1.2, Remark 1.1, Remark 1.3, and
Corollary 1.4 from Ivan Gadjev, *On the Constant and Extremal Function for
Weighted Hardy Inequality in $L_p$* (`arXiv:2606.09067`). All results are proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2606_09067.theorem_1_1_ineq`,
  `Papers.arxiv_2606_09067.theorem_1_1_eq_extremal`,
  `Papers.arxiv_2606_09067.theorem_1_1_bestConst`,
  `Papers.arxiv_2606_09067.theorem_1_1`: exact constant $d(a, b, 2, 0) = \frac{4}{1 + 4\alpha^2}$
  and extremal function $f_{a,b}$ in $L^2(a, b)$ (Theorem 1.1).
- `Papers.arxiv_2606_09067.hardyBestConst_le_upperRate`: upper bound
  $d(a, b, p, \epsilon) \le \beta^p (1 + c_2 / \ln^2(b/a))^{-1}$ for all $0 < a < b < \infty$
  (Remark 1.1).
- `Papers.arxiv_2606_09067.extremalFun_almost_extremal`,
  `Papers.arxiv_2606_09067.hardyBestConst_ge_lowerRate`: almost-extremal lower bound for $f^*$
  and lower bound on $d(a, b, p, \epsilon)$ when $b / a > b_0$.
- `Papers.arxiv_2606_09067.theorem_1_2_explicit`,
  `Papers.arxiv_2606_09067.theorem_1_2`: main two-sided convergence-rate estimate and
  almost-extremal function (Theorem 1.2 `\label{th1}` and Remark 1.3 `\label{c1}`).
- `Papers.arxiv_2606_09067.corollary_1_4`,
  `Papers.arxiv_2606_09067.corollary_1_4_rate`: asymptotic rate expansion
  $d(a, b, p, \epsilon) = \beta^p - \Theta(\ln^{-2}(b/a))$ (Corollary 1.4 `\label{cor1}`).
- `Papers.arxiv_2606_09067.theorem_1_2_nonvacuous_example`: concrete intended-domain parameter
  instantiation verifying joint satisfiability of all hypotheses.

## Source correspondence

- Theorem 1.1: `theorem_1_1_ineq`, `theorem_1_1_eq_extremal`,
  `theorem_1_1_bestConst`, `theorem_1_1`.
- Remark 1.1 (line 192): `hardyBestConst_le_upperRate`.
- Theorem 1.2 and Remark 1.3: `extremalFun_almost_extremal`, `hardyBestConst_ge_lowerRate`,
  `theorem_1_2_explicit`, `theorem_1_2`.
- Corollary 1.4: `corollary_1_4`, `corollary_1_4_rate`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_09067

open MeasureTheory Set Real Filter Topology

public section

/-! ### Theorem 1.1 (`p = 2`, `ε = 0` exact constant and extremal function) -/

private lemma extremalFunL2_one_eq_extremalFun (b x : ℝ) :
    extremalFunL2 1 b x = extremalFun 1 b 2 0 x :=
  (extremalFun_two_zero 1 b x).symm

private lemma integral_extremalFunL2_one {b x : ℝ} (hb : 1 < b) (hx : x ∈ Icc 1 b) :
    ∫ u in Ioo 1 x, extremalFunL2 1 b u =
      2 * x ^ ((1 / 2 : ℝ)) * Real.sin (eigenFreq 1 b 2 0 * Real.log x) := by
  have hconv : ∫ u in Ioo 1 x, extremalFunL2 1 b u =
      ∫ u in Ioo 1 x, extremalFun 1 b 2 0 u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ => extremalFunL2_one_eq_extremalFun b u
  rw [hconv, integral_extremalFun hb (by norm_num) (by norm_num) hx]
  have hβ : betaParam 2 0 = 2 := by rw [betaParam_def]; norm_num
  rw [hβ]
  norm_num

private lemma hasDerivAt_extremalFunL2_one {b x : ℝ} (hb : 1 < b) (hx : x ∈ Ico 1 b) :
    HasDerivAt (extremalFunL2 1 b)
      (-((1 + 4 * eigenFreq 1 b 2 0 ^ 2) / 2) * x ^ (-(3 / 2 : ℝ)) *
        Real.sin (eigenFreq 1 b 2 0 * Real.log x)) x := by
  have hd := hasDerivAt_weighted_extremalFun hb le_rfl (by norm_num : (0 : ℝ) < 2 - 1) hx
  have hβ : betaParam 2 0 = 2 := by rw [betaParam_def]; norm_num
  have hfun : (fun t : ℝ => t ^ (0 : ℝ) * (extremalFun 1 b 2 0 t) ^ ((2 : ℝ) - 1)) =
      extremalFunL2 1 b := by
    ext t
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [Real.rpow_zero, one_mul, h21, Real.rpow_one, extremalFunL2_one_eq_extremalFun]
  rw [hfun] at hd
  convert hd using 1
  rw [hβ]
  have hexp : -(1 + (2 : ℝ)⁻¹) = -(3 / 2 : ℝ) := by norm_num
  rw [hexp, sub_self, Real.rpow_zero, mul_one]
  ring

private lemma theorem_1_1_eq_extremal_one {b : ℝ} (hb : 1 < b) :
    hardyLHS 1 b 2 0 (extremalFunL2 1 b) =
      (4 / (1 + 4 * eigenFreq 1 b 2 0 ^ 2)) * hardyRHS 1 b 2 0 (extremalFunL2 1 b) := by
  set α := eigenFreq 1 b 2 0
  set f := extremalFunL2 1 b
  have hα : 0 < α := eigenFreq_pos zero_lt_one hb (by norm_num) (by norm_num)
  have hfb : f b = 0 := by
    dsimp [f]
    rw [extremalFunL2_one_eq_extremalFun]
    exact extremalFun_right_eq_zero zero_lt_one hb (by norm_num) (by norm_num)
  let G : ℝ → ℝ := fun x => 2 * x ^ (1 / 2 : ℝ) * Real.sin (α * Real.log x)
  have hG_deriv : ∀ x ∈ Ioo 1 b, HasDerivAt G (f x) x := by
    intro x hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx.1
    have h1 : HasDerivAt (fun t : ℝ => 2 * t ^ (1 / 2 : ℝ))
        (2 * ((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).const_mul 2
    have hlog : HasDerivAt (fun t : ℝ => α * Real.log t) (α * x⁻¹) x :=
      (Real.hasDerivAt_log hx_pos.ne').const_mul α
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (α * Real.log t))
        (Real.cos (α * Real.log x) * (α * x⁻¹)) x :=
      (Real.hasDerivAt_sin _).comp x hlog
    convert h1.mul h2 using 1
    dsimp [f]
    rw [extremalFunL2_def]
    have hx_eq : x / 1 = x := div_one x
    rw [hx_eq]
    have hpow1 : x ^ ((1 / 2 : ℝ) - 1) = x ^ (-(1 / 2 : ℝ)) := by norm_num
    have hpow2 : x ^ (1 / 2 : ℝ) * x⁻¹ = x ^ (-(1 / 2 : ℝ)) := by
      have h1' : x⁻¹ = x ^ (-1 : ℝ) := (Real.rpow_neg_one x).symm
      rw [h1', ← Real.rpow_add hx_pos]
      norm_num
    rw [hpow1]
    symm
    calc 2 * (1 / 2 * x ^ (-(1 / 2 : ℝ))) * Real.sin (α * Real.log x) +
          2 * x ^ (1 / 2 : ℝ) * (Real.cos (α * Real.log x) * (α * x⁻¹))
        = x ^ (-(1 / 2 : ℝ)) * Real.sin (α * Real.log x) +
            2 * α * (x ^ (1 / 2 : ℝ) * x⁻¹) * Real.cos (α * Real.log x) := by ring
      _ = x ^ (-(1 / 2 : ℝ)) * (2 * α * Real.cos (α * Real.log x) +
            Real.sin (α * Real.log x)) := by rw [hpow2]; ring
  have hf_cont : ContinuousOn f (Icc 1 b) := by
    have h1 : ContinuousOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Icc 1 b) :=
      continuousOn_id.rpow_const fun x (hx : x ∈ Icc 1 b) =>
        Or.inl (ne_of_gt (by dsimp; linarith [hx.1]))
    have hlog : ContinuousOn (fun x : ℝ => α * Real.log x) (Icc 1 b) :=
      continuousOn_const.mul (Real.continuousOn_log.mono fun x (hx : x ∈ Icc 1 b) =>
        ne_of_gt (by linarith [hx.1]))
    have htrig : ContinuousOn
        (fun x : ℝ => 2 * α * Real.cos (α * Real.log x) + Real.sin (α * Real.log x)) (Icc 1 b) :=
      (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hlog)).add
        (Real.continuous_sin.comp_continuousOn hlog)
    exact (h1.mul htrig).congr fun x _ => by
      dsimp [f]
      rw [extremalFunL2_def, div_one]
  have hG_cont : ContinuousOn G (Icc 1 b) := by
    have h1 : ContinuousOn (fun x : ℝ => 2 * x ^ (1 / 2 : ℝ)) (Icc 1 b) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun x (hx : x ∈ Icc 1 b) =>
        Or.inl (ne_of_gt (by dsimp; linarith [hx.1])))
    have hlog : ContinuousOn (fun x : ℝ => α * Real.log x) (Icc 1 b) :=
      continuousOn_const.mul (Real.continuousOn_log.mono fun x (hx : x ∈ Icc 1 b) =>
        ne_of_gt (by linarith [hx.1]))
    exact h1.mul (Real.continuous_sin.comp_continuousOn hlog)
  let f' : ℝ → ℝ := fun x =>
    -((1 + 4 * α ^ 2) / 2) * x ^ (-(3 / 2 : ℝ)) * Real.sin (α * Real.log x)
  have hf'_cont : ContinuousOn f' (Icc 1 b) := by
    have h1 : ContinuousOn
        (fun x : ℝ => -((1 + 4 * α ^ 2) / 2) * x ^ (-(3 / 2 : ℝ))) (Icc 1 b) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun x (hx : x ∈ Icc 1 b) =>
        Or.inl (ne_of_gt (by dsimp; linarith [hx.1])))
    have hlog : ContinuousOn (fun x : ℝ => α * Real.log x) (Icc 1 b) :=
      continuousOn_const.mul (Real.continuousOn_log.mono fun x (hx : x ∈ Icc 1 b) =>
        ne_of_gt (by linarith [hx.1]))
    exact h1.mul (Real.continuous_sin.comp_continuousOn hlog)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := G) (v := f) (u' := f) (v' := f')
    (by rwa [uIcc_of_le hb.le]) (by rwa [uIcc_of_le hb.le])
    (fun x hx => by
      rw [min_eq_left hb.le, max_eq_right hb.le] at hx
      exact hG_deriv x hx)
    (fun x hx => by
      rw [min_eq_left hb.le, max_eq_right hb.le] at hx
      exact hasDerivAt_extremalFunL2_one hb ⟨hx.1.le, hx.2⟩)
    (hf_cont.intervalIntegrable_of_Icc hb.le) (hf'_cont.intervalIntegrable_of_Icc hb.le)
  have hG1 : G 1 = 0 := by simp [G]
  rw [hfb, hG1, mul_zero, zero_mul, sub_self] at hibp
  have hLHS_id : hardyLHS 1 b 2 0 f =
      -(4 / (1 + 4 * α ^ 2)) * ∫ x in (1 : ℝ)..b, G x * f' x := by
    rw [hardyLHS_def, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hb.le, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hb.le] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    rw [hardyAvg_def, integral_extremalFunL2_one hb hx]
    dsimp [G, f']
    have hc : 1 + 4 * α ^ 2 ≠ 0 := by positivity
    have hxpow : (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) * (1 / x) ^ (2 : ℝ) =
        x ^ (1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) := by
      have h1 : (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x ^ (1 : ℝ) := by
        rw [← Real.rpow_mul hx_pos.le, Real.rpow_one]
        norm_num
      have h2 : (1 / x) ^ (2 : ℝ) = x ^ (-2 : ℝ) := by
        rw [one_div, Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le]
      rw [h1, h2, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      congr 1
      norm_num
    rw [Real.rpow_zero, mul_one, Real.rpow_two, sq]
    have hlin : 1 / x * (2 * x ^ (1 / 2 : ℝ) * Real.sin (α * Real.log x)) *
        (1 / x * (2 * x ^ (1 / 2 : ℝ) * Real.sin (α * Real.log x))) =
        4 * (Real.sin (α * Real.log x) * Real.sin (α * Real.log x)) *
          ((x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) * (1 / x) ^ (2 : ℝ)) := by
      rw [Real.rpow_two, Real.rpow_two]
      ring
    dsimp only [α] at hlin ⊢
    rw [hlin, hxpow]
    field_simp [hc]
  have hRHS_id : hardyRHS 1 b 2 0 f = ∫ x in (1 : ℝ)..b, f x * f x := by
    rw [hardyRHS_def, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hb.le]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [Real.rpow_zero, mul_one, Real.rpow_two, sq]
  rw [hLHS_id, hRHS_id]
  have hlin : ∫ x in (1 : ℝ)..b, G x * f' x = -(∫ x in (1 : ℝ)..b, f x * f x) := by linarith
  rw [hlin]
  ring

private lemma hardyLHS_L2_of_gt_one {b b' : ℝ} (hb : 1 < b) (hbb' : b < b') {f : ℝ → ℝ}
    (hf : IsAdmissibleHardy 1 b 2 0 f) :
    IntegrableOn (fun x => (hardyAvg 1 x f) ^ (2 : ℝ) * x ^ (0 : ℝ)) (Ioo 1 b) ∧
      hardyLHS 1 b 2 0 f ≤ (4 / (1 + 4 * eigenFreq 1 b' 2 0 ^ 2)) * hardyRHS 1 b 2 0 f := by
  have hb' : 1 < b' := lt_trans hb hbb'
  set α' := eigenFreq 1 b' 2 0
  have hα' : 0 < α' := eigenFreq_pos zero_lt_one hb' (by norm_num) (by norm_num)
  let φ : ℝ → ℝ := extremalFunL2 1 b'
  let g : ℝ → ℝ := fun x => Real.sqrt (φ x)
  have hφ_pos : ∀ x ∈ Icc 1 b, 0 < φ x := fun x (hx : x ∈ Icc 1 b) => by
    dsimp [φ]
    rw [extremalFunL2_one_eq_extremalFun]
    exact extremalFun_pos zero_lt_one hb' (by norm_num) (by norm_num)
      ⟨hx.1, lt_of_le_of_lt hx.2 hbb'⟩
  have hφ_cont : ContinuousOn φ (Icc 1 b) := by
    have h1 : ContinuousOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Icc 1 b) :=
      continuousOn_id.rpow_const fun x (hx : x ∈ Icc 1 b) =>
        Or.inl (ne_of_gt (by dsimp; linarith [hx.1]))
    have hlog : ContinuousOn (fun x : ℝ => α' * Real.log x) (Icc 1 b) :=
      continuousOn_const.mul (Real.continuousOn_log.mono fun x (hx : x ∈ Icc 1 b) =>
        ne_of_gt (by linarith [hx.1]))
    have htrig : ContinuousOn
        (fun x : ℝ => 2 * α' * Real.cos (α' * Real.log x) + Real.sin (α' * Real.log x))
        (Icc 1 b) :=
      (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hlog)).add
        (Real.continuous_sin.comp_continuousOn hlog)
    exact (h1.mul htrig).congr fun x _ => by
      dsimp [φ]
      rw [extremalFunL2_def, div_one]
  have hg_cont : ContinuousOn g (Icc 1 b) := hφ_cont.sqrt
  have hg_pos : ∀ x ∈ Icc 1 b, 0 < g x := fun x hx => Real.sqrt_pos.mpr (hφ_pos x hx)
  have hg_sq : ∀ x ∈ Icc 1 b, g x ^ ((2 : ℝ) / ((2 : ℝ) - 1)) = φ x := fun x hx => by
    have h2 : (2 : ℝ) / ((2 : ℝ) - 1) = (2 : ℝ) := by norm_num
    rw [h2, Real.rpow_two, Real.sq_sqrt (hφ_pos x hx).le]
  have hg_p : ∀ x ∈ Icc 1 b, g x ^ (2 : ℝ) = φ x := fun x hx => by
    rw [Real.rpow_two, Real.sq_sqrt (hφ_pos x hx).le]
  let D : ℝ → ℝ := fun x =>
    -((1 + 4 * α' ^ 2) / 2) * x ^ (-(3 / 2 : ℝ)) * Real.sin (α' * Real.log x)
  have hD_cont : ContinuousOn D (Icc 1 b) := by
    have h1 : ContinuousOn
        (fun x : ℝ => -((1 + 4 * α' ^ 2) / 2) * x ^ (-(3 / 2 : ℝ))) (Icc 1 b) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun x (hx : x ∈ Icc 1 b) =>
        Or.inl (ne_of_gt (by dsimp; linarith [hx.1])))
    have hlog : ContinuousOn (fun x : ℝ => α' * Real.log x) (Icc 1 b) :=
      continuousOn_const.mul (Real.continuousOn_log.mono fun x (hx : x ∈ Icc 1 b) =>
        ne_of_gt (by linarith [hx.1]))
    exact h1.mul (Real.continuous_sin.comp_continuousOn hlog)
  have hK_nonneg : 0 ≤ 4 / (1 + 4 * α' ^ 2) := by positivity
  refine hardyLHS_le_of_upperKernel_bound (b := b) (p := 2) (ε := 0) hb (by norm_num) hK_nonneg
    hg_cont hg_pos (fun t ht => ?_) hf
  rw [upperKernel_def, upperKernelStar_def, hg_p t (Ioo_subset_Icc_self ht),
    Real.rpow_zero, mul_one]
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  have h02 : (0 : ℝ) - 2 = -2 := by norm_num
  have hpt : ∀ x ∈ Ioo t b,
      (∫ u in Ioo 1 x, g u ^ ((2 : ℝ) / ((2 : ℝ) - 1))) ^ ((2 : ℝ) - 1) * x ^ ((0 : ℝ) - 2) =
        -(4 / (1 + 4 * α' ^ 2)) * D x := by
    intro x hx
    have hx_pos : 0 < x := lt_trans zero_lt_one (lt_trans ht.1 hx.1)
    have hx_Icc : x ∈ Icc 1 b := ⟨le_of_lt (lt_trans ht.1 hx.1), hx.2.le⟩
    have hx_Icc' : x ∈ Icc 1 b' := ⟨hx_Icc.1, le_of_lt (lt_of_le_of_lt hx_Icc.2 hbb')⟩
    have hint_eq : ∫ u in Ioo 1 x, g u ^ ((2 : ℝ) / ((2 : ℝ) - 1)) = ∫ u in Ioo 1 x, φ u := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      exact hg_sq u ⟨hu.1.le, hu.2.le.trans hx_Icc.2⟩
    rw [hint_eq, h21, h02, Real.rpow_one, integral_extremalFunL2_one hb' hx_Icc']
    dsimp [D]
    have hc : 1 + 4 * α' ^ 2 ≠ 0 := by positivity
    have hxpow : x ^ (1 / 2 : ℝ) * x ^ (-2 : ℝ) = x ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hx_pos]
      congr 1
      norm_num
    calc 2 * x ^ (1 / 2 : ℝ) * Real.sin (α' * Real.log x) * x ^ (-2 : ℝ)
        = 2 * (x ^ (1 / 2 : ℝ) * x ^ (-2 : ℝ)) * Real.sin (α' * Real.log x) := by ring
      _ = 2 * x ^ (-(3 / 2 : ℝ)) * Real.sin (α' * Real.log x) := by rw [hxpow]
      _ = -(4 / (1 + 4 * α' ^ 2)) *
            (-((1 + 4 * α' ^ 2) / 2) * x ^ (-(3 / 2 : ℝ)) * Real.sin (α' * Real.log x)) := by
          field_simp [hc]
          ring
  have hint_eq2 :
      ∫ x in Ioo t b,
        (∫ u in Ioo 1 x, g u ^ ((2 : ℝ) / ((2 : ℝ) - 1))) ^ ((2 : ℝ) - 1) * x ^ ((0 : ℝ) - 2) =
      -(4 / (1 + 4 * α' ^ 2)) * ∫ x in t..b, D x := by
    rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.2.le]
  have hftc : ∫ x in t..b, D x = φ b - φ t := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2.le
      (hφ_cont.mono (Icc_subset_Icc_left ht.1.le)) (fun x hx => ?_)
      ((hD_cont.mono (Icc_subset_Icc_left ht.1.le)).intervalIntegrable_of_Icc ht.2.le)
    exact hasDerivAt_extremalFunL2_one hb'
      ⟨le_of_lt (lt_trans ht.1 hx.1), lt_trans hx.2 hbb'⟩
  rw [hint_eq2, hftc]
  have hφb_nn : 0 ≤ φ b := (hφ_pos b (right_mem_Icc.mpr hb.le)).le
  have hφt_pos : 0 < φ t := hφ_pos t (Ioo_subset_Icc_self ht)
  have hsub : -(4 / (1 + 4 * α' ^ 2)) * (φ b - φ t) ≤ (4 / (1 + 4 * α' ^ 2)) * φ t := by
    nlinarith [hK_nonneg, hφb_nn]
  calc (φ t)⁻¹ * (-(4 / (1 + 4 * α' ^ 2)) * (φ b - φ t))
      ≤ (φ t)⁻¹ * ((4 / (1 + 4 * α' ^ 2)) * φ t) :=
        mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hφt_pos.le)
    _ = 4 / (1 + 4 * α' ^ 2) := by
        rw [mul_comm (4 / _) _, ← mul_assoc, inv_mul_cancel₀ hφt_pos.ne', one_mul]

private lemma hardyLHS_L2_nonneg_one {b : ℝ} (hb : 1 < b) {f : ℝ → ℝ}
    (hf : IsAdmissibleHardy 1 b 2 0 f) :
    IntegrableOn (fun x => (hardyAvg 1 x f) ^ (2 : ℝ) * x ^ (0 : ℝ)) (Ioo 1 b) ∧
      hardyLHS 1 b 2 0 f ≤ (4 / (1 + 4 * eigenFreq 1 b 2 0 ^ 2)) * hardyRHS 1 b 2 0 f := by
  have h1_int : IntegrableOn (fun x => (hardyAvg 1 x f) ^ (2 : ℝ) * x ^ (0 : ℝ)) (Ioo 1 b) :=
    (hardyLHS_L2_of_gt_one hb (lt_add_one b) hf).1
  refine ⟨h1_int, ?_⟩
  set α := eigenFreq 1 b 2 0
  have hα_spec := eigenFreq_spec (a := 1) (b := b) (p := 2) (ε := 0)
    zero_lt_one hb (by norm_num) (by norm_num)
  have hα_pos : 0 < α := eigenFreq_pos (a := 1) (b := b) (p := 2) (ε := 0)
    zero_lt_one hb (by norm_num) (by norm_num)
  have hL : 0 < Real.log b := Real.log_pos hb
  have hα_bounds : Real.pi / (2 * Real.log b) < α ∧ α < Real.pi / Real.log b := by
    simpa [div_one] using hα_spec.1
  have hθb : α * Real.log b ∈ Ioo (Real.pi / 2) Real.pi := by
    refine ⟨?_, (lt_div_iff₀ hL).mp hα_bounds.2⟩
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.log b)).mp hα_bounds.1
    linarith
  have hβ2 : betaParam 2 0 = 2 := by rw [betaParam_def]; norm_num
  have htan_α : Real.tan (α * Real.log b) + 2 * α = 0 := by
    have := hα_spec.2
    rw [div_one, hβ2] at this
    linarith
  have h_approx : ∀ α' ∈ Ioo (Real.pi / (2 * Real.log b)) α,
      hardyLHS 1 b 2 0 f ≤ (4 / (1 + 4 * α' ^ 2)) * hardyRHS 1 b 2 0 f := by
    intro α' hα'
    have hα'_pos : 0 < α' := lt_trans (div_pos Real.pi_pos (by positivity)) hα'.1
    set θ' := Real.pi - Real.arctan (2 * α')
    have harctan_pos : 0 < Real.arctan (2 * α') := Real.arctan_pos.mpr (by positivity)
    have harctan_lt : Real.arctan (2 * α') < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hθ'_mem : θ' ∈ Ioo (Real.pi / 2) Real.pi := ⟨by linarith, by linarith⟩
    have htan_θ' : Real.tan θ' + 2 * α' = 0 := by
      dsimp [θ']
      rw [Real.tan_pi_sub, Real.tan_arctan]
      ring
    have hθ_eq : α * Real.log b = Real.pi - Real.arctan (2 * α) := by
      have h1 : Real.arctan (Real.tan (α * Real.log b)) = α * Real.log b - Real.pi := by
        have hsub : α * Real.log b - Real.pi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hθb.1], by linarith [hθb.2]⟩
        rw [← Real.tan_sub_pi]
        exact Real.arctan_tan hsub.1 hsub.2
      have h2 : Real.tan (α * Real.log b) = -(2 * α) := by linarith
      rw [h2, Real.arctan_neg] at h1
      linarith
    have hθ'_gt : α * Real.log b < θ' := by
      rw [hθ_eq]
      dsimp [θ']
      have : Real.arctan (2 * α') < Real.arctan (2 * α) :=
        Real.arctan_strictMono (by linarith [hα'.2])
      linarith
    set b' := Real.exp (θ' / α')
    have hlogb' : Real.log b' = θ' / α' := Real.log_exp _
    have hbb' : b < b' := by
      rw [← Real.exp_log (lt_trans zero_lt_one hb), Real.exp_lt_exp]
      rw [lt_div_iff₀ hα'_pos]
      nlinarith [hα'.2, hθ'_gt, hL]
    have hb' : 1 < b' := lt_trans hb hbb'
    have heig : eigenFreq 1 b' 2 0 = α' := by
      apply eigenFreq_eq_of_isEigenFreq zero_lt_one hb' (by norm_num) (by norm_num)
      rw [isEigenFreq_iff, div_one, hlogb', hβ2]
      have hθ'_pos : 0 < θ' := lt_trans (half_pos Real.pi_pos) hθ'_mem.1
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [div_lt_iff₀ (by positivity)]
        calc Real.pi < 2 * θ' := by linarith [hθ'_mem.1]
          _ = α' * (2 * (θ' / α')) := by field_simp [hα'_pos.ne']
      · rw [div_div_eq_mul_div, lt_div_iff₀ hθ'_pos]
        nlinarith [hθ'_mem.2, hα'_pos]
      · have hcancel : α' * (θ' / α') = θ' := mul_div_cancel₀ θ' hα'_pos.ne'
        rw [hcancel]
        linarith
    have hle := (hardyLHS_L2_of_gt_one hb hbb' hf).2
    rwa [heig] at hle
  let g_lim : ℝ → ℝ := fun x => (4 / (1 + 4 * x ^ 2)) * hardyRHS 1 b 2 0 f
  have hcont_lim : Continuous g_lim := by
    dsimp [g_lim]
    refine Continuous.mul (continuous_const.div
      (continuous_const.add (continuous_const.mul (continuous_pow 2))) ?_) continuous_const
    intro x
    positivity
  have hnhds : Tendsto g_lim (𝓝[<] α) (𝓝 (g_lim α)) :=
    hcont_lim.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ α' in 𝓝[<] α, hardyLHS 1 b 2 0 f ≤ g_lim α' := by
    have hmem : Ioo (Real.pi / (2 * Real.log b)) α ∈ 𝓝[<] α := Ioo_mem_nhdsLT hα_bounds.1
    filter_upwards [hmem] with α' hα'
    exact h_approx α' hα'
  exact ge_of_tendsto hnhds hev

/-- Inequality part of Theorem 1.1 (`\label{th01}`, cited from
Dimitrov–Gadjev–Ismail 2024): for any $0 < a < b < \infty$ and every $f \in L^2(a, b)$
(without sign restriction),
$$\int_a^b \left(\frac{1}{x}\int_a^x f(t)\,dt\right)^2 dx \le
\frac{4}{1 + 4\alpha^2}\int_a^b f(x)^2\,dx$$
where $\alpha = \text{eigenFreq } a\, b\, 2\, 0$. -/
theorem theorem_1_1_ineq {a b : ℝ} (ha : 0 < a) (hab : a < b) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo a b)))
    (hf_sq : IntegrableOn (fun x => f x ^ 2) (Ioo a b)) :
    hardyLHS a b 2 0 f ≤ (4 / (1 + 4 * eigenFreq a b 2 0 ^ 2)) * hardyRHS a b 2 0 f := by
  let absf : ℝ → ℝ := fun x => |f x|
  have habsf_adm : IsAdmissibleHardy a b 2 0 absf := by
    rw [isAdmissibleHardy_iff]
    refine ⟨hf_meas.norm, fun x _ => abs_nonneg _, ?_⟩
    refine hf_sq.congr_fun (fun x _ => ?_) measurableSet_Ioo
    simp [absf, sq_abs]
  have hRHS_eq : hardyRHS a b 2 0 absf = hardyRHS a b 2 0 f := by
    rw [hardyRHS_def, hardyRHS_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    simp [absf, sq_abs]
  have hba : 1 < b / a := (one_lt_div ha).mpr hab
  have habsf_scaled := (isAdmissibleHardy_scaled_iff ha absf).mp habsf_adm
  have hscaled_res := hardyLHS_L2_nonneg_one hba habsf_scaled
  have hscaled_ineq := hscaled_res.2
  rw [eigenFreq_one_div ha hab (by norm_num) (by norm_num)] at hscaled_ineq
  have ha1 : 0 < a ^ ((0 : ℝ) + 1) := Real.rpow_pos_of_pos ha _
  have habsf_ineq : hardyLHS a b 2 0 absf ≤
      (4 / (1 + 4 * eigenFreq a b 2 0 ^ 2)) * hardyRHS a b 2 0 f := by
    rw [hardyLHS_scaled ha hab absf, ← hRHS_eq, hardyRHS_scaled ha hab absf]
    calc a ^ ((0 : ℝ) + 1) * hardyLHS 1 (b / a) 2 0 (fun y => absf (a * y))
        ≤ a ^ ((0 : ℝ) + 1) * ((4 / (1 + 4 * eigenFreq a b 2 0 ^ 2)) *
            hardyRHS 1 (b / a) 2 0 (fun y => absf (a * y))) :=
          mul_le_mul_of_nonneg_left hscaled_ineq ha1.le
      _ = (4 / (1 + 4 * eigenFreq a b 2 0 ^ 2)) *
            (a ^ ((0 : ℝ) + 1) * hardyRHS 1 (b / a) 2 0 (fun y => absf (a * y))) := by ring
  have hLHS_le : hardyLHS a b 2 0 f ≤ hardyLHS a b 2 0 absf := by
    have hLHS_int := hscaled_res.1
    have habsf_LHS_int :
        IntegrableOn (fun x => (hardyAvg a x absf) ^ (2 : ℝ) * x ^ (0 : ℝ)) (Ioo a b) := by
      have ha1 : a * 1 = a := mul_one a
      have haba : a * (b / a) = b := mul_div_cancel₀ b ha.ne'
      have h2 : EqOn
          (fun y => (hardyAvg a (a * y) absf) ^ (2 : ℝ) * (a * y) ^ (0 : ℝ))
          (fun y => (hardyAvg 1 y (fun z => absf (a * z))) ^ (2 : ℝ) * y ^ (0 : ℝ))
          (Ioo 1 (b / a)) := by
        intro y hy
        have hy_pos : 0 < y := lt_trans zero_lt_one hy.1
        simp only [Real.rpow_zero, mul_one, hardyAvg_def]
        have hint : ∫ t in Ioo a (a * y), absf t = a * ∫ z in Ioo 1 y, absf (a * z) := by
          have haay : a ≤ a * y := by
            simpa [mul_one] using (mul_le_mul_iff_right₀ ha).mpr hy.1.le
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le haay,
            show (∫ t in a..(a * y), absf t) = ∫ t in (a * 1)..(a * y), absf t by rw [mul_one],
            ← intervalIntegral.mul_integral_comp_mul_left, intervalIntegral.integral_of_le hy.1.le,
            integral_Ioc_eq_integral_Ioo]
        rw [hint]
        congr 1
        field_simp [ha.ne', hy_pos.ne']
      have h3 : IntegrableOn
          (fun y => (hardyAvg a (a * y) absf) ^ (2 : ℝ) * (a * y) ^ (0 : ℝ)) (Ioo 1 (b / a)) :=
        hLHS_int.congr_fun h2.symm measurableSet_Ioo
      rw [← ha1, ← haba, ← integrable_indicator_iff measurableSet_Ioo]
      rw [← integrable_indicator_iff measurableSet_Ioo] at h3
      rw [← integrable_comp_mul_left_iff _ ha.ne']
      refine h3.congr (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      by_cases hy : y ∈ Ioo 1 (b / a)
      · have hay : a * y ∈ Ioo (a * 1) (a * (b / a)) :=
          ⟨(mul_lt_mul_iff_right₀ ha).mpr hy.1, (mul_lt_mul_iff_right₀ ha).mpr hy.2⟩
        rw [indicator_of_mem hay, indicator_of_mem hy, ha1]
      · have hay : a * y ∉ Ioo (a * 1) (a * (b / a)) := fun h =>
          hy ⟨(mul_lt_mul_iff_right₀ ha).mp h.1, (mul_lt_mul_iff_right₀ ha).mp h.2⟩
        rw [indicator_of_notMem hay, indicator_of_notMem hy]
    rw [hardyLHS_def, hardyLHS_def]
    refine setIntegral_mono_on ?_ habsf_LHS_int measurableSet_Ioo fun x hx => ?_
    · refine habsf_LHS_int.mono' (AEStronglyMeasurable.mul ?_ ?_) ?_
      · have hmeas_int :
            AEStronglyMeasurable (fun x => ∫ t in Ioo a x, f t) (volume.restrict (Ioo a b)) := by
          have hf_int_ab : IntegrableOn f (Ioo a b) := by
            have hbound : IntegrableOn (fun x => 1 + f x ^ 2) (Ioo a b) :=
              (integrableOn_const (by simp)).add hf_sq
            refine hbound.mono' hf_meas ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
            rw [Real.norm_eq_abs]
            nlinarith [sq_abs (f x), abs_nonneg (f x)]
          have hf_ii : IntervalIntegrable f volume a b := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le, ← Ioo_union_right hab]
            exact hf_int_ab.union (integrableOn_singleton (hx := by simp))
          have hcont : ContinuousOn (fun x => ∫ t in a..x, f t) (Icc a b) := by
            rw [← uIcc_of_le hab.le]
            exact intervalIntegral.continuousOn_primitive_interval' hf_ii
              (by rw [uIcc_of_le hab.le]; exact left_mem_Icc.mpr hab.le)
          exact ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).congr
            (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => by
              dsimp only
              rw [intervalIntegral.integral_of_le hx.1.le,
                MeasureTheory.integral_Ioc_eq_integral_Ioo])
        have hinv_cont : ContinuousOn (fun x : ℝ => 1 / x) (Ioo a b) :=
          continuousOn_const.div continuousOn_id fun x hx => ne_of_gt (lt_trans ha hx.1)
        exact ((hinv_cont.aestronglyMeasurable measurableSet_Ioo).mul
          hmeas_int).aemeasurable.pow_const (2 : ℝ) |>.aestronglyMeasurable
      · exact (measurable_id.aemeasurable.pow_const (0 : ℝ)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hx_pos : 0 < x := lt_trans ha hx.1
        rw [Real.rpow_zero, mul_one, mul_one, Real.rpow_two, Real.rpow_two,
          Real.norm_of_nonneg (sq_nonneg _)]
        have habs : |hardyAvg a x f| ≤ hardyAvg a x absf := by
          rw [hardyAvg_def, hardyAvg_def, abs_mul, abs_of_pos (one_div_pos.mpr hx_pos)]
          refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hx_pos.le)
          exact abs_integral_le_integral_abs
        have hnn : 0 ≤ hardyAvg a x absf := by
          rw [hardyAvg_def]
          exact mul_nonneg (one_div_nonneg.mpr hx_pos.le)
            (setIntegral_nonneg measurableSet_Ioo fun t _ => abs_nonneg _)
        exact sq_le_sq.mpr (by rw [abs_of_nonneg hnn]; exact habs)
    · have hx_pos : 0 < x := lt_trans ha hx.1
      rw [Real.rpow_zero, mul_one, mul_one, Real.rpow_two, Real.rpow_two]
      have habs : |hardyAvg a x f| ≤ hardyAvg a x absf := by
        rw [hardyAvg_def, hardyAvg_def, abs_mul, abs_of_pos (one_div_pos.mpr hx_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hx_pos.le)
        exact abs_integral_le_integral_abs
      have hnn : 0 ≤ hardyAvg a x absf := by
        rw [hardyAvg_def]
        exact mul_nonneg (one_div_nonneg.mpr hx_pos.le)
          (setIntegral_nonneg measurableSet_Ioo fun t _ => abs_nonneg _)
      exact sq_le_sq.mpr (by rw [abs_of_nonneg hnn]; exact habs)
  exact hLHS_le.trans habsf_ineq

/-- Equality attainment in Theorem 1.1: the function
$f_{a,b}(x) = x^{-1/2}(2\alpha\cos(\alpha\ln\frac{x}{a}) + \sin(\alpha\ln\frac{x}{a}))$
attains equality in the $L^2$ Hardy inequality on $(a, b)$. -/
theorem theorem_1_1_eq_extremal {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    hardyLHS a b 2 0 (extremalFunL2 a b) =
      (4 / (1 + 4 * eigenFreq a b 2 0 ^ 2)) * hardyRHS a b 2 0 (extremalFunL2 a b) := by
  have hba : 1 < b / a := (one_lt_div ha).mpr hab
  have hscaled_fun : (fun y => extremalFunL2 a b (a * y)) =
      fun y => a ^ (-(1 / 2 : ℝ)) * extremalFunL2 1 (b / a) y := by
    ext y
    rw [extremalFunL2_def, extremalFunL2_def, div_one, mul_div_cancel_left₀ _ ha.ne',
      eigenFreq_one_div ha hab (by norm_num) (by norm_num)]
    by_cases hy0 : y = 0
    · subst hy0
      rw [mul_zero, Real.zero_rpow (by norm_num : -(1 / 2 : ℝ) ≠ 0), zero_mul, mul_zero]
    · by_cases hy : 0 < y
      · rw [Real.mul_rpow ha.le hy.le]
        ring
      · push Not at hy
        have hy_neg : y < 0 := lt_of_le_of_ne hy hy0
        have hay_neg : a * y < 0 := mul_neg_of_pos_of_neg ha hy_neg
        rw [Real.rpow_def_of_neg hay_neg, Real.rpow_def_of_neg hy_neg,
          Real.log_mul ha.ne' hy0, add_mul, Real.exp_add,
          Real.rpow_def_of_pos ha]
        ring
  rw [hardyLHS_scaled ha hab (extremalFunL2 a b),
    hardyRHS_scaled ha hab (extremalFunL2 a b), hscaled_fun]
  have hLHS_c : hardyLHS 1 (b / a) 2 0
      (fun y => a ^ (-(1 / 2 : ℝ)) * extremalFunL2 1 (b / a) y) =
      (a ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) * hardyLHS 1 (b / a) 2 0 (extremalFunL2 1 (b / a)) := by
    rw [hardyLHS_def, hardyLHS_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hx_pos : 0 < x := lt_trans zero_lt_one hx.1
    rw [hardyAvg_def, hardyAvg_def, integral_const_mul,
      ← mul_assoc (1 / x), mul_comm (1 / x), mul_assoc (a ^ _),
      Real.mul_rpow (Real.rpow_nonneg ha.le _) (by
        rw [← hardyAvg_def]
        exact mul_nonneg (one_div_nonneg.mpr hx_pos.le)
          (setIntegral_nonneg measurableSet_Ioo fun u hu => by
            rw [extremalFunL2_one_eq_extremalFun]
            exact le_of_lt (extremalFun_pos zero_lt_one hba (by norm_num) (by norm_num)
              ⟨le_of_lt hu.1, lt_trans hu.2 hx.2⟩)))]
    ring
  have hRHS_c : hardyRHS 1 (b / a) 2 0
      (fun y => a ^ (-(1 / 2 : ℝ)) * extremalFunL2 1 (b / a) y) =
      (a ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) * hardyRHS 1 (b / a) 2 0 (extremalFunL2 1 (b / a)) := by
    rw [hardyRHS_def, hardyRHS_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) (by
      rw [extremalFunL2_one_eq_extremalFun]
      exact le_of_lt (extremalFun_pos zero_lt_one hba (by norm_num) (by norm_num)
        ⟨le_of_lt hx.1, hx.2⟩))]
    ring
  rw [hLHS_c, hRHS_c, theorem_1_1_eq_extremal_one hba,
    eigenFreq_one_div ha hab (by norm_num) (by norm_num)]
  ring

/-- Exact sharp constant in Theorem 1.1:
$d(a, b, 2, 0) = \frac{4}{1 + 4\alpha^2}$ for every $0 < a < b < \infty$. -/
theorem theorem_1_1_bestConst {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    hardyBestConst a b 2 0 = 4 / (1 + 4 * eigenFreq a b 2 0 ^ 2) := by
  apply le_antisymm
  · rw [hardyBestConst_def]
    refine csInf_le ⟨0, fun _ hC => hC.1⟩ ⟨by positivity, fun f hf => ?_⟩
    have hsq : IntegrableOn (fun x => f x ^ 2) (Ioo a b) := by
      have h := hf.2.2
      simp only [Real.rpow_zero, mul_one, Real.rpow_two] at h
      exact h
    exact theorem_1_1_ineq ha hab hf.1 hsq
  · have hadm : IsAdmissibleHardy a b 2 0 (extremalFunL2 a b) := by
      have h := isAdmissibleHardy_extremalFun ha hab
        (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2 - 1)
      have heq : extremalFun a b 2 0 = extremalFunL2 a b := funext (extremalFun_two_zero a b)
      rwa [heq] at h
    have hRHS_pos : 0 < hardyRHS a b 2 0 (extremalFunL2 a b) := by
      have h := hardyRHS_extremalFun_pos ha hab
        (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2 - 1)
      have heq : extremalFun a b 2 0 = extremalFunL2 a b := funext (extremalFun_two_zero a b)
      rwa [heq] at h
    have hle := hardyLHS_le_hardyBestConst ha hab
      (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2 - 1) hadm
    rw [theorem_1_1_eq_extremal ha hab] at hle
    exact le_of_mul_le_mul_right hle hRHS_pos

/-- Theorem 1.1 (`\label{th01}`, Dimitrov–Gadjev–Ismail 2024): for every
$0 < a < b < \infty$, there is a unique $\alpha \in (\frac{\pi}{2\ln(b/a)}, \frac{\pi}{\ln(b/a)})$
solving $\tan(\alpha\ln(b/a)) + 2\alpha = 0$, the sharp constant is
$d(a, b, 2, 0) = \frac{4}{1 + 4\alpha^2}$, the weighted Hardy inequality holds for every
$f \in L^2(a, b)$, and equality is attained by $f_{a,b}(x) = \text{extremalFunL2 } a\, b\, x$. -/
theorem theorem_1_1 {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃! α, α ∈ Ioo (Real.pi / (2 * Real.log (b / a))) (Real.pi / Real.log (b / a)) ∧
      Real.tan (α * Real.log (b / a)) + 2 * α = 0 ∧
      hardyBestConst a b 2 0 = 4 / (1 + 4 * α ^ 2) ∧
      (∀ f : ℝ → ℝ, AEStronglyMeasurable f (volume.restrict (Ioo a b)) →
        IntegrableOn (fun x => f x ^ 2) (Ioo a b) →
        hardyLHS a b 2 0 f ≤ (4 / (1 + 4 * α ^ 2)) * hardyRHS a b 2 0 f) ∧
      hardyLHS a b 2 0 (extremalFunL2 a b) =
        (4 / (1 + 4 * α ^ 2)) * hardyRHS a b 2 0 (extremalFunL2 a b) := by
  have hβ2 : betaParam 2 0 = 2 := by rw [betaParam_def]; norm_num
  have hspec := eigenFreq_spec ha hab
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2 - 1)
  rw [isEigenFreq_iff, hβ2, mul_comm (eigenFreq a b 2 0) 2] at hspec
  refine ⟨eigenFreq a b 2 0,
    ⟨hspec.1, hspec.2, theorem_1_1_bestConst ha hab,
      fun f hm hsq => theorem_1_1_ineq ha hab hm hsq,
      theorem_1_1_eq_extremal ha hab⟩, ?_⟩
  intro α ⟨hα1, hα2, _, _, _⟩
  refine (eigenFreq_eq_of_isEigenFreq ha hab (by norm_num) (by norm_num) ?_).symm
  rw [isEigenFreq_iff, hβ2]
  exact ⟨hα1, by linarith⟩

/-! ### Theorem 1.2, Remark 1.1, and Remark 1.3 -/

private lemma hardyBestConst_one_le_upperRate {b₁ p ε : ℝ} (hb₁ : 1 < b₁)
    (hp : 2 ≤ p) (hε : ε < p - 1) :
    hardyBestConst 1 b₁ p ε ≤
      betaParam p ε ^ p * (1 + upperRateConst p ε / Real.log b₁ ^ 2)⁻¹ := by
  have hp1 : 1 < p := by linarith
  have hβ : 0 < betaParam p ε := betaParam_pos hp1 hε
  have hc2 : 0 < upperRateConst p ε := upperRateConst_pos hp hε
  have hlog : 0 < Real.log b₁ := Real.log_pos hb₁
  set K : ℝ := betaParam p ε ^ p * (1 + upperRateConst p ε / Real.log b₁ ^ 2)⁻¹
  have hK : 0 ≤ K := by positivity
  rcases eq_or_lt_of_le hp with rfl | hgt
  · rw [hardyBestConst_def]
    refine csInf_le ⟨0, fun _ hC => hC.1⟩ ⟨hK, fun f hf => ?_⟩
    have hsub_ineq : ∀ b' ∈ Ioo 1 b₁, hardyLHS 1 b' 2 ε f ≤ K * hardyRHS 1 b₁ 2 ε f := by
      intro b' hb'
      have hf' : IsAdmissibleHardy 1 b' 2 ε f := by
        rw [isAdmissibleHardy_iff] at hf ⊢
        have hsub : Ioo 1 b' ⊆ Ioo 1 b₁ := Ioo_subset_Ioo le_rfl hb'.2.le
        exact ⟨hf.1.mono_set hsub, fun x hx => hf.2.1 x (hsub hx), hf.2.2.mono_set hsub⟩
      have hK_b' : hardyLHS 1 b' 2 ε f ≤ K * hardyRHS 1 b' 2 ε f := by
        refine (hardyLHS_le_of_upperKernel_bound (b := b') (p := 2) (ε := ε) hb'.1 (by norm_num) hK
          ((upperTestFun_continuousOn (b := b₁) (p := 2) (ε := ε) le_rfl).mono
            (Icc_subset_Icc_right hb'.2.le))
          (fun x hx => upperTestFun_pos_of_two_le (b := b₁) (p := 2) (ε := ε)
            hb₁ le_rfl hx.1 (lt_of_le_of_lt hx.2 hb'.2))
          (fun t ht => ?_) hf').2
        rw [upperKernel_def, upperKernelStar_def]
        have hnonneg : ∀ x ∈ Ioo t b₁,
            0 ≤ (∫ u in Ioo 1 x, (upperTestFun b₁ 2 ε u) ^ ((2 : ℝ) / ((2 : ℝ) - 1))) ^
              ((2 : ℝ) - 1) * x ^ (ε - 2) := by
          intro x hx
          refine mul_nonneg (Real.rpow_nonneg ?_ _) (Real.rpow_nonneg (by linarith [ht.1, hx.1]) _)
          refine setIntegral_nonneg measurableSet_Ioo fun u hu => ?_
          exact Real.rpow_nonneg (le_of_lt (upperTestFun_pos_of_two_le hb₁ le_rfl
            hu.1.le (lt_trans hu.2 hx.2))) _
        have hint_le :
            ∫ x in Ioo t b',
              (∫ u in Ioo 1 x, (upperTestFun b₁ 2 ε u) ^ ((2 : ℝ) / ((2 : ℝ) - 1))) ^
                ((2 : ℝ) - 1) * x ^ (ε - 2) ≤
            ∫ x in Ioo t b₁,
              (∫ u in Ioo 1 x, (upperTestFun b₁ 2 ε u) ^ ((2 : ℝ) / ((2 : ℝ) - 1))) ^
                ((2 : ℝ) - 1) * x ^ (ε - 2) := by
          have hint_b₁ : IntegrableOn
              (fun x => (∫ u in Ioo 1 x, (upperTestFun b₁ 2 ε u) ^ ((2 : ℝ) / ((2 : ℝ) - 1))) ^
                ((2 : ℝ) - 1) * x ^ (ε - 2)) (Ioo t b₁) := by
            have hF_cont : ContinuousOn
                (fun x => ∫ u in Ioo 1 x, (upperTestFun b₁ 2 ε u) ^ ((2 : ℝ) / ((2 : ℝ) - 1)))
                (Icc t b₁) := by
              have hq_cont : ContinuousOn
                  (fun u => (upperTestFun b₁ 2 ε u) ^ ((2 : ℝ) / ((2 : ℝ) - 1))) (Icc 1 b₁) :=
                (upperTestFun_continuousOn (b := b₁) (p := 2) (ε := ε) le_rfl).rpow_const
                  fun _ _ => Or.inr (by norm_num)
              have hprim : ContinuousOn
                  (fun x => ∫ u in (1 : ℝ)..x,
                    (upperTestFun b₁ 2 ε u) ^ ((2 : ℝ) / ((2 : ℝ) - 1))) (Icc t b₁) := by
                have hp0 : ContinuousOn
                    (fun x => ∫ u in (1 : ℝ)..x,
                      (upperTestFun b₁ 2 ε u) ^ ((2 : ℝ) / ((2 : ℝ) - 1))) (Icc 1 b₁) := by
                  rw [← uIcc_of_le hb₁.le]
                  exact intervalIntegral.continuousOn_primitive_interval'
                    (hq_cont.intervalIntegrable_of_Icc hb₁.le)
                    (by rw [uIcc_of_le hb₁.le]; exact left_mem_Icc.mpr hb₁.le)
                exact hp0.mono (Icc_subset_Icc_left (a₁ := 1) (a₂ := t) (b := b₁) ht.1.le)
              exact hprim.congr fun x hx => by
                dsimp only
                rw [intervalIntegral.integral_of_le (le_trans ht.1.le hx.1),
                  MeasureTheory.integral_Ioc_eq_integral_Ioo]
            have hcont : ContinuousOn
                (fun x => (∫ u in Ioo 1 x, (upperTestFun b₁ 2 ε u) ^ ((2 : ℝ) / ((2 : ℝ) - 1))) ^
                  ((2 : ℝ) - 1) * x ^ (ε - 2)) (Icc t b₁) :=
              (hF_cont.rpow_const fun _ _ => Or.inr (by norm_num)).mul
                (continuousOn_id.rpow_const fun x (hx : x ∈ Icc t b₁) =>
                  Or.inl (ne_of_gt (by dsimp; linarith [ht.1, hx.1])))
            exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
          exact setIntegral_mono_set hint_b₁
            (ae_restrict_of_forall_mem measurableSet_Ioo hnonneg)
            (Filter.Eventually.of_forall (Ioo_subset_Ioo le_rfl hb'.2.le))
        have hwt_nn : 0 ≤ ((upperTestFun b₁ 2 ε t) ^ (2 : ℝ) * t ^ ε)⁻¹ :=
          inv_nonneg.mpr (mul_nonneg (Real.rpow_nonneg
            (le_of_lt (upperTestFun_pos_of_two_le hb₁ le_rfl ht.1.le (lt_trans ht.2 hb'.2))) _)
            (Real.rpow_nonneg (by linarith [ht.1]) _))
        exact (mul_le_mul_of_nonneg_left hint_le hwt_nn).trans
          (upperKernel_upperTestFun_le hb₁ le_rfl hε ⟨ht.1, lt_trans ht.2 hb'.2⟩)
      have hRHS_mono : hardyRHS 1 b' 2 ε f ≤ hardyRHS 1 b₁ 2 ε f := by
        rw [hardyRHS_def, hardyRHS_def]
        refine setIntegral_mono_set hf.2.2
          (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx =>
            mul_nonneg (Real.rpow_nonneg (hf.2.1 x hx) _) (Real.rpow_nonneg (by linarith [hx.1]) _))
          (Filter.Eventually.of_forall (Ioo_subset_Ioo le_rfl hb'.2.le))
      exact hK_b'.trans (mul_le_mul_of_nonneg_left hRHS_mono hK)
    have hLHS_int : IntegrableOn (fun x => (hardyAvg 1 x f) ^ (2 : ℝ) * x ^ ε) (Ioo 1 b₁) := by
      have hdom : ∀ t ∈ Ioo 1 b₁, upperKernel b₁ 2 ε
          (fun x => x ^ (-(1 + ε) / (2 * (2 / (2 - 1))))) t ≤ betaParam 2 ε ^ (2 : ℝ) :=
        fun t ht => upperKernel_rpow_le_beta_rpow hb₁ (by norm_num) hε ht
      have hcont : ContinuousOn (fun x : ℝ => x ^ (-(1 + ε) / (2 * (2 / (2 - 1))))) (Icc 1 b₁) :=
        continuousOn_id.rpow_const fun x (hx : x ∈ Icc 1 b₁) =>
          Or.inl (ne_of_gt (by dsimp; linarith [hx.1]))
      have hpos : ∀ x ∈ Icc 1 b₁, 0 < x ^ (-(1 + ε) / (2 * (2 / (2 - 1)))) :=
        fun x (hx : x ∈ Icc 1 b₁) => Real.rpow_pos_of_pos (by linarith [hx.1]) _
      exact (hardyLHS_le_of_upperKernel_bound (b := b₁) (p := 2) (ε := ε) hb₁ (by norm_num)
        (by positivity) hcont hpos hdom hf).1
    let φ : ℝ → ℝ := fun x => (hardyAvg 1 x f) ^ (2 : ℝ) * x ^ ε
    have htendsto : Tendsto (fun b' => ∫ x in Ioo 1 b', φ x) (𝓝[<] b₁)
        (𝓝 (∫ x in Ioo 1 b₁, φ x)) := by
      have hLHS_ii : IntervalIntegrable φ volume 1 b₁ := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb₁.le, ← Ioo_union_right hb₁]
        exact hLHS_int.union (integrableOn_singleton (hx := by simp))
      have hcont_prim : ContinuousOn (fun b' => ∫ x in (1 : ℝ)..b', φ x) (Icc 1 b₁) := by
        rw [← uIcc_of_le hb₁.le]
        exact intervalIntegral.continuousOn_primitive_interval' hLHS_ii
          (by rw [uIcc_of_le hb₁.le]; exact left_mem_Icc.mpr hb₁.le)
      have hlim := hcont_prim.continuousWithinAt (x := b₁) (right_mem_Icc.mpr hb₁.le)
      have hlim_lt : Tendsto (fun b' => ∫ x in (1 : ℝ)..b', φ x) (𝓝[<] b₁)
          (𝓝 (∫ x in (1 : ℝ)..b₁, φ x)) :=
        hlim.mono_left (nhdsWithin_le_of_mem
          (Filter.mem_of_superset (Ioo_mem_nhdsLT hb₁) Ioo_subset_Icc_self))
      rw [intervalIntegral.integral_of_le hb₁.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hlim_lt
      refine hlim_lt.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hb₁] with b' hb'
      rw [intervalIntegral.integral_of_le hb'.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hev : ∀ᶠ b' in 𝓝[<] b₁, ∫ x in Ioo 1 b', φ x ≤ K * hardyRHS 1 b₁ 2 ε f := by
      filter_upwards [Ioo_mem_nhdsLT hb₁] with b' hb'
      exact hsub_ineq b' hb'
    exact le_of_tendsto htendsto hev
  · refine hardyBestConst_le_of_upperKernel_bound (b := b₁) (p := p) (ε := ε) hb₁ hp1 hK
      (upperTestFun_continuousOn (b := b₁) (p := p) (ε := ε) hp)
      (fun x hx => upperTestFun_pos (b := b₁) (p := p) (ε := ε) hb₁ hgt hx.1 hx.2)
      (fun t ht => ?_)
    rw [upperKernel_def, upperKernelStar_def]
    exact upperKernel_upperTestFun_le hb₁ hp hε ht

/-- Upper bound in Theorem 1.2 and Remark 1.1 (line 192): for all $2 \le p < \infty$,
$\epsilon < p - 1$, and **any** $0 < a < b < \infty$,
$$d(a, b, p, \epsilon) \le \left(\frac{p}{p-1-\epsilon}\right)^p
\left(1 + \frac{c_2(p, \epsilon)}{\ln^2(b/a)}\right)^{-1}.$$ -/
theorem hardyBestConst_le_upperRate {a b p ε : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 2 ≤ p) (hε : ε < p - 1) :
    hardyBestConst a b p ε ≤
      betaParam p ε ^ p * (1 + upperRateConst p ε / Real.log (b / a) ^ 2)⁻¹ := by
  have hba : 1 < b / a := (one_lt_div ha).mpr hab
  rw [hardyBestConst_eq_one_div ha hab]
  exact hardyBestConst_one_le_upperRate hba hp hε

/-- Almost-extremal lower bound in Theorem 1.2: for
$2 \le p < \infty$, $\epsilon < p - 1$, and $0 < a < b < \infty$ with $b/a > b_0$,
$$\int_a^b \left(\frac{1}{x}\int_a^x f^*(t)\,dt\right)^p x^\epsilon\,dx \ge
\left(\frac{p}{p-1-\epsilon}\right)^p \left(1 + \frac{c_1(p, \epsilon)}{\ln^2(b/a)}\right)^{-1}
\int_a^b [f^*(x)]^p x^\epsilon\,dx.$$ -/
theorem extremalFun_almost_extremal {a b p ε : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 2 ≤ p) (hε : ε < p - 1) (hb : thresholdRatio p ε < b / a) :
    betaParam p ε ^ p * (1 + lowerRateConst p ε / Real.log (b / a) ^ 2)⁻¹ *
        hardyRHS a b p ε (extremalFun a b p ε) ≤
      hardyLHS a b p ε (extremalFun a b p ε) := by
  have hba : 1 < b / a := (one_lt_div ha).mpr hab
  have hp1 : 1 < p := by linarith
  have hβ : 0 < betaParam p ε := betaParam_pos hp1 hε
  have hc1 : 0 < lowerRateConst p ε := lowerRateConst_pos hp hε
  have hlog : 0 < Real.log (b / a) := Real.log_pos hba
  have hK : 0 ≤ betaParam p ε ^ p * (1 + lowerRateConst p ε / Real.log (b / a) ^ 2)⁻¹ := by
    positivity
  have hscaled_fun : (fun y => extremalFun a b p ε (a * y)) =
      fun y => a ^ (-(1 + ε) / p) * extremalFun 1 (b / a) p ε y := by
    ext y
    rw [extremalFun_def, extremalFun_def, div_one, mul_div_cancel_left₀ _ ha.ne',
      eigenFreq_one_div ha hab hp1 hε]
    by_cases hy0 : y = 0
    · subst hy0
      rw [mul_zero]
      by_cases hexp : -(1 + ε) / p = 0
      · simp only [hexp, Real.rpow_zero, one_mul]
      · rw [Real.zero_rpow hexp, zero_mul, mul_zero]
    · by_cases hy : 0 < y
      · rw [Real.mul_rpow ha.le hy.le]
        ring
      · push Not at hy
        have hy_neg : y < 0 := lt_of_le_of_ne hy hy0
        have hay_neg : a * y < 0 := mul_neg_of_pos_of_neg ha hy_neg
        rw [Real.rpow_def_of_neg hay_neg, Real.rpow_def_of_neg hy_neg,
          Real.log_mul ha.ne' hy0, add_mul, Real.exp_add,
          Real.rpow_def_of_pos ha]
        ring
  have h1 := hardyLHS_ge_of_lowerKernel_bound hba hp1 hK
    (isAdmissibleHardy_extremalFun zero_lt_one hba hp1 hε)
    (fun t ht => lowerKernel_extremalFun_ge hp hε hb ht)
  have hap : 0 < (a ^ (-(1 + ε) / p)) ^ p := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ha _) _
  have ha1 : 0 < a ^ (ε + 1) := Real.rpow_pos_of_pos ha _
  have hLHS_c : hardyLHS 1 (b / a) p ε
      (fun y => a ^ (-(1 + ε) / p) * extremalFun 1 (b / a) p ε y) =
      (a ^ (-(1 + ε) / p)) ^ p * hardyLHS 1 (b / a) p ε (extremalFun 1 (b / a) p ε) := by
    rw [hardyLHS_def, hardyLHS_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hx_pos : 0 < x := lt_trans zero_lt_one hx.1
    rw [hardyAvg_def, hardyAvg_def, integral_const_mul,
      ← mul_assoc (1 / x), mul_comm (1 / x), mul_assoc (a ^ _),
      Real.mul_rpow (Real.rpow_nonneg ha.le _) (by
        rw [← hardyAvg_def]
        exact mul_nonneg (one_div_nonneg.mpr hx_pos.le)
          (setIntegral_nonneg measurableSet_Ioo fun u hu =>
            le_of_lt (extremalFun_pos zero_lt_one hba hp1 hε
              ⟨le_of_lt hu.1, lt_trans hu.2 hx.2⟩)))]
    ring
  have hRHS_c : hardyRHS 1 (b / a) p ε
      (fun y => a ^ (-(1 + ε) / p) * extremalFun 1 (b / a) p ε y) =
      (a ^ (-(1 + ε) / p)) ^ p * hardyRHS 1 (b / a) p ε (extremalFun 1 (b / a) p ε) := by
    rw [hardyRHS_def, hardyRHS_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [Real.mul_rpow (Real.rpow_nonneg ha.le _)
      (le_of_lt (extremalFun_pos zero_lt_one hba hp1 hε ⟨le_of_lt hx.1, hx.2⟩))]
    ring
  rw [hardyLHS_scaled ha hab (extremalFun a b p ε),
    hardyRHS_scaled ha hab (extremalFun a b p ε), hscaled_fun, hLHS_c, hRHS_c]
  calc betaParam p ε ^ p * (1 + lowerRateConst p ε / Real.log (b / a) ^ 2)⁻¹ *
        (a ^ (ε + 1) * ((a ^ (-(1 + ε) / p)) ^ p *
          hardyRHS 1 (b / a) p ε (extremalFun 1 (b / a) p ε)))
      = a ^ (ε + 1) * (a ^ (-(1 + ε) / p)) ^ p *
          (betaParam p ε ^ p * (1 + lowerRateConst p ε / Real.log (b / a) ^ 2)⁻¹ *
            hardyRHS 1 (b / a) p ε (extremalFun 1 (b / a) p ε)) := by ring
    _ ≤ a ^ (ε + 1) * (a ^ (-(1 + ε) / p)) ^ p *
          hardyLHS 1 (b / a) p ε (extremalFun 1 (b / a) p ε) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg ha1.le hap.le)
    _ = a ^ (ε + 1) * ((a ^ (-(1 + ε) / p)) ^ p *
          hardyLHS 1 (b / a) p ε (extremalFun 1 (b / a) p ε)) := by ring

/-- Lower bound on the sharp Hardy constant in Theorem 1.2:
for $2 \le p < \infty$, $\epsilon < p - 1$, and $0 < a < b < \infty$ with $b/a > b_0$,
$$\left(\frac{p}{p-1-\epsilon}\right)^p \left(1 + \frac{c_1(p, \epsilon)}{\ln^2(b/a)}\right)^{-1}
\le d(a, b, p, \epsilon).$$ -/
theorem hardyBestConst_ge_lowerRate {a b p ε : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 2 ≤ p) (hε : ε < p - 1) (hb : thresholdRatio p ε < b / a) :
    betaParam p ε ^ p * (1 + lowerRateConst p ε / Real.log (b / a) ^ 2)⁻¹ ≤
      hardyBestConst a b p ε := by
  have hp1 : 1 < p := by linarith
  have hadm := isAdmissibleHardy_extremalFun ha hab hp1 hε
  have hRHS_pos := hardyRHS_extremalFun_pos ha hab hp1 hε
  have h1 := extremalFun_almost_extremal ha hab hp hε hb
  have h2 := hardyLHS_le_hardyBestConst ha hab hp1 hε hadm
  exact le_of_mul_le_mul_right (h1.trans h2) hRHS_pos

/-- Theorem 1.2 with explicit constants
$c_1(p, \epsilon)$ and $c_2(p, \epsilon)$ from Remark 1.3: for
$2 \le p < \infty$, $\epsilon < p - 1$, and $0 < a < b < \infty$ with $b/a > b_0$,
$$\left(\frac{p}{p-1-\epsilon}\right)^p \left(1 + \frac{c_1(p, \epsilon)}{\ln^2(b/a)}\right)^{-1}
\le d(a, b, p, \epsilon) \le
\left(\frac{p}{p-1-\epsilon}\right)^p \left(1 + \frac{c_2(p, \epsilon)}{\ln^2(b/a)}\right)^{-1},$$
and $f^*$ satisfies the corresponding almost-extremal lower bound. -/
theorem theorem_1_2_explicit {a b p ε : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 2 ≤ p) (hε : ε < p - 1) (hb : thresholdRatio p ε < b / a) :
    0 < lowerRateConst p ε ∧
      0 < upperRateConst p ε ∧
      betaParam p ε ^ p * (1 + lowerRateConst p ε / Real.log (b / a) ^ 2)⁻¹ ≤
        hardyBestConst a b p ε ∧
      hardyBestConst a b p ε ≤
        betaParam p ε ^ p * (1 + upperRateConst p ε / Real.log (b / a) ^ 2)⁻¹ ∧
      betaParam p ε ^ p * (1 + lowerRateConst p ε / Real.log (b / a) ^ 2)⁻¹ *
          hardyRHS a b p ε (extremalFun a b p ε) ≤
        hardyLHS a b p ε (extremalFun a b p ε) :=
  ⟨lowerRateConst_pos hp hε,
    upperRateConst_pos hp hε,
    hardyBestConst_ge_lowerRate ha hab hp hε hb,
    hardyBestConst_le_upperRate ha hab hp hε,
    extremalFun_almost_extremal ha hab hp hε hb⟩

/-- Theorem 1.2: for $2 \le p < \infty$ and
$\epsilon < p - 1$, there exist positive constants $c_1(p, \epsilon)$ and $c_2(p, \epsilon)$
depending only on $p$ and $\epsilon$ such that for all $0 < a < b < \infty$ with
$b/a > b_0 = \exp(\frac{\sqrt{2}\pi p(p-1)}{p - 1 - \epsilon})$, the sharp constant
$d(a, b, p, \epsilon)$ satisfies `\eqref{MR1}` and $f^*$ (`\eqref{fun}`) is almost extremal. -/
theorem theorem_1_2 {p ε : ℝ} (hp : 2 ≤ p) (hε : ε < p - 1) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ a b : ℝ, 0 < a → a < b → thresholdRatio p ε < b / a →
      (p / (p - 1 - ε)) ^ p * (1 + c₁ / Real.log (b / a) ^ 2)⁻¹ ≤ hardyBestConst a b p ε ∧
        hardyBestConst a b p ε ≤ (p / (p - 1 - ε)) ^ p * (1 + c₂ / Real.log (b / a) ^ 2)⁻¹ ∧
        (p / (p - 1 - ε)) ^ p * (1 + c₁ / Real.log (b / a) ^ 2)⁻¹ *
            hardyRHS a b p ε (extremalFun a b p ε) ≤
          hardyLHS a b p ε (extremalFun a b p ε) := by
  refine ⟨lowerRateConst p ε, lowerRateConst_pos hp hε,
    upperRateConst p ε, upperRateConst_pos hp hε, ?_⟩
  intro a b ha hab hb
  have h := theorem_1_2_explicit ha hab hp hε hb
  rw [← betaParam_def]
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ### Corollary 1.4 (`\label{cor1}`, asymptotic rate expansion) -/

/-- Corollary 1.4: for $2 \le p < \infty$, $\epsilon < p - 1$, and
$0 < a < b < \infty$ with $b/a > b_0$,
$$\left(\frac{p}{p-1-\epsilon}\right)^p - \frac{C_1(p, \epsilon)}{\ln^2(b/a)} \le
d(a, b, p, \epsilon) \le
\left(\frac{p}{p-1-\epsilon}\right)^p - \frac{C_2(p, \epsilon)}{\ln^2(b/a)}.$$ -/
theorem corollary_1_4 {a b p ε : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 2 ≤ p) (hε : ε < p - 1) (hb : thresholdRatio p ε < b / a) :
    betaParam p ε ^ p - corLowerConst p ε / Real.log (b / a) ^ 2 ≤ hardyBestConst a b p ε ∧
      hardyBestConst a b p ε ≤
        betaParam p ε ^ p - corUpperConst p ε / Real.log (b / a) ^ 2 := by
  have hp1 : 1 < p := by linarith
  have hβ : 0 < betaParam p ε := betaParam_pos hp1 hε
  have hβp : 0 < betaParam p ε ^ p := Real.rpow_pos_of_pos hβ p
  have hba : 1 < b / a := (one_lt_div ha).mpr hab
  have hL : 0 < Real.log (b / a) := Real.log_pos hba
  have hL0 : 0 < Real.log (thresholdRatio p ε) := by
    rw [thresholdRatio_def, Real.log_exp]
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have : 0 < Real.pi := Real.pi_pos
    have : 0 < p - 1 := by linarith
    positivity
  have hL_gt : Real.log (thresholdRatio p ε) < Real.log (b / a) :=
    Real.log_lt_log (thresholdRatio_pos p ε) hb
  have hc1 : 0 < lowerRateConst p ε := lowerRateConst_pos hp hε
  have hc2 : 0 < upperRateConst p ε := upperRateConst_pos hp hε
  have h12 := theorem_1_2_explicit ha hab hp hε hb
  constructor
  · set u := lowerRateConst p ε / Real.log (b / a) ^ 2
    have hu : 0 ≤ u := by positivity
    have h1u : 0 < 1 + u := add_pos_of_pos_of_nonneg zero_lt_one hu
    have hinv_ge : 1 - u ≤ (1 + u)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ h1u]
      nlinarith
    have hmul : betaParam p ε ^ p * (1 - u) ≤ betaParam p ε ^ p * (1 + u)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv_ge hβp.le
    have hrew : betaParam p ε ^ p * (1 - u) =
        betaParam p ε ^ p - corLowerConst p ε / Real.log (b / a) ^ 2 := by
      dsimp [u]
      rw [corLowerConst_def]
      ring
    linarith [h12.2.2.1]
  · set L0 := Real.log (thresholdRatio p ε)
    set u := upperRateConst p ε / Real.log (b / a) ^ 2
    set u0 := upperRateConst p ε / L0 ^ 2
    have hu : 0 ≤ u := by positivity
    have hu0 : 0 ≤ u0 := by positivity
    have hu_le : u ≤ u0 := by
      dsimp [u, u0]
      exact div_le_div_of_nonneg_left hc2.le (sq_pos_of_pos hL0)
        (pow_le_pow_left₀ hL0.le hL_gt.le 2)
    have hinv_le : (1 + u)⁻¹ ≤ 1 - u / (1 + u0) := by
      have h1 : 1 - (1 + u)⁻¹ = u / (1 + u) := by
        have : 1 + u ≠ 0 := by linarith
        field_simp [this]
        ring
      have h2 : u / (1 + u0) ≤ u / (1 + u) :=
        div_le_div_of_nonneg_left hu (by linarith) (by linarith)
      linarith
    have halg : betaParam p ε ^ p * (u / (1 + u0)) =
        corUpperConst p ε / Real.log (b / a) ^ 2 := by
      have hL0_sq : L0 ^ 2 = 2 * Real.pi ^ 2 * betaParam p ε ^ 2 * (p - 1) ^ 2 := by
        dsimp [L0]
        rw [thresholdRatio_def, Real.log_exp]
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        calc (Real.sqrt 2 * Real.pi * betaParam p ε * (p - 1)) ^ 2
            = Real.sqrt 2 ^ 2 * Real.pi ^ 2 * betaParam p ε ^ 2 * (p - 1) ^ 2 := by ring
          _ = 2 * Real.pi ^ 2 * betaParam p ε ^ 2 * (p - 1) ^ 2 := by rw [hsq2]
      have hp1_ne : p - 1 ≠ 0 := by linarith
      have hβ_ne : betaParam p ε ≠ 0 := hβ.ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hL_ne : Real.log (b / a) ≠ 0 := hL.ne'
      have hden1 : 4 * Real.pi ^ 2 * (p - 1) + upperAngle p ^ 2 ≠ 0 := by
        have : 0 < p - 1 := by linarith
        positivity
      have hden2 : 1 + u0 ≠ 0 := by linarith
      have hβ_pow : betaParam p ε ^ (p + 2) = betaParam p ε ^ p * betaParam p ε ^ 2 := by
        rw [Real.rpow_add hβ, Real.rpow_two]
      dsimp [u, u0]
      rw [upperRateConst_def, corUpperConst_def, hL0_sq, hβ_pow]
      field_simp [hp1_ne, hβ_ne, hpi_ne, hL_ne, hden1, hden2]
      ring
    have hmul : betaParam p ε ^ p * (1 + u)⁻¹ ≤
        betaParam p ε ^ p - corUpperConst p ε / Real.log (b / a) ^ 2 := by
      calc betaParam p ε ^ p * (1 + u)⁻¹
          ≤ betaParam p ε ^ p * (1 - u / (1 + u0)) :=
            mul_le_mul_of_nonneg_left hinv_le hβp.le
        _ = betaParam p ε ^ p - betaParam p ε ^ p * (u / (1 + u0)) := by ring
        _ = betaParam p ε ^ p - corUpperConst p ε / Real.log (b / a) ^ 2 := by rw [halg]
    exact h12.2.2.2.1.trans hmul

/-- Exact $\Theta(\ln^{-2}(b/a))$ convergence-rate sandwich from Corollary 1.4:
for $2 \le p < \infty$, $\epsilon < p - 1$, and $0 < a < b < \infty$ with $b/a > b_0$,
$$C_2(p, \epsilon) \le \ln^2(b/a) \cdot \left(\left(\frac{p}{p-1-\epsilon}\right)^p -
d(a, b, p, \epsilon)\right) \le C_1(p, \epsilon).$$ -/
theorem corollary_1_4_rate {a b p ε : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 2 ≤ p) (hε : ε < p - 1) (hb : thresholdRatio p ε < b / a) :
    corUpperConst p ε ≤
        Real.log (b / a) ^ 2 * (betaParam p ε ^ p - hardyBestConst a b p ε) ∧
      Real.log (b / a) ^ 2 * (betaParam p ε ^ p - hardyBestConst a b p ε) ≤
        corLowerConst p ε := by
  have hba : 1 < b / a := (one_lt_div ha).mpr hab
  have hL : 0 < Real.log (b / a) := Real.log_pos hba
  have hL2 : 0 < Real.log (b / a) ^ 2 := sq_pos_of_pos hL
  have hcor := corollary_1_4 ha hab hp hε hb
  constructor
  · have h1 : corUpperConst p ε / Real.log (b / a) ^ 2 ≤
        betaParam p ε ^ p - hardyBestConst a b p ε := by linarith [hcor.2]
    have h2 := (div_le_iff₀ hL2).mp h1
    rwa [mul_comm] at h2
  · have h1 : betaParam p ε ^ p - hardyBestConst a b p ε ≤
        corLowerConst p ε / Real.log (b / a) ^ 2 := by linarith [hcor.1]
    have h2 := (le_div_iff₀ hL2).mp h1
    rwa [mul_comm] at h2

/-! ### Non-vacuity witness on intended domain -/

/-- Joint satisfiability witness verifying that the hypotheses of Theorem 1.2 and Corollary 1.4
are jointly inhabited on a concrete intended-domain parameter tuple
$(a, b, p, \epsilon) = (1, \exp(10\pi), 3, 0)$. -/
theorem theorem_1_2_nonvacuous_example :
    let a : ℝ := 1
    let b : ℝ := Real.exp (10 * Real.pi)
    let p : ℝ := 3
    let ε : ℝ := 0
    0 < a ∧ a < b ∧ 2 ≤ p ∧ ε < p - 1 ∧ thresholdRatio p ε < b / a ∧
      betaParam p ε ^ p * (1 + lowerRateConst p ε / Real.log (b / a) ^ 2)⁻¹ ≤
        hardyBestConst a b p ε ∧
      hardyBestConst a b p ε ≤
        betaParam p ε ^ p * (1 + upperRateConst p ε / Real.log (b / a) ^ 2)⁻¹ := by
  intro a b p ε
  have ha : 0 < a := zero_lt_one
  have hpi : 0 < Real.pi := Real.pi_pos
  have hab : a < b := by
    dsimp [a, b]
    rw [Real.one_lt_exp_iff]
    positivity
  have hp : 2 ≤ p := by norm_num [p]
  have hε : ε < p - 1 := by norm_num [ε, p]
  have hb : thresholdRatio p ε < b / a := by
    dsimp [a, b]
    rw [div_one, thresholdRatio_def, Real.exp_lt_exp]
    have hβ : betaParam p ε = 3 / 2 := by
      dsimp [p, ε]
      rw [betaParam_def]
      norm_num
    rw [hβ]
    have hsq : Real.sqrt 2 < 2 := by
      have h : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      linarith
    dsimp [p]
    nlinarith [Real.pi_pos]
  have hmain := theorem_1_2_explicit ha hab hp hε hb
  exact ⟨ha, hab, hp, hε, hb, hmain.2.2.1, hmain.2.2.2.1⟩

end

end Papers.arxiv_2606_09067
