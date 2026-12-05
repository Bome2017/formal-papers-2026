module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "Fast Convergence for
   Weighted Least Squares Estimates", arXiv:2605.00198, https://arxiv.org/abs/2605.00198.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00198.WeightsAndScales
public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Analysis.Asymptotics.Karamata
public import PaperLib.Analysis.Asymptotics.KaramataInverse
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import PaperLib.Analysis.CompletelyMonotone.Subordination
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Regular Variation Properties of Weight Tails, Scales, and Limit Theorems for `S(n)`

This module proves Lemma 2 (`lemma:beta`), its `β = 1` boundary witnesses, and the two
weak/probability limit theorems `eq:main-A` (`S(n)/B(n) ⟶^d U_β` for `0 < β < 1`) and
`eq:main-B` (`S(n)/A(n) ⟶^p 1` for `β = 1`) for `arXiv:2605.00198` ("Fast Convergence for
Weighted Least Squares Estimates" by Andrey Sarantsev).

## Main declarations

- `Papers.arxiv_2605_00198.isRegularlyVarying_cdfW_inv`,
  `Papers.arxiv_2605_00198.isSlowlyVarying_id_mul_cdfW_inv`,
  `Papers.arxiv_2605_00198.isSlowlyVarying_truncIntegralW`: Karamata regular and slow
  variation of `u ↦ cdfW gW u⁻¹`, `u ↦ u * cdfW gW u⁻¹`, and `truncIntegralW gW`.
- `Papers.arxiv_2605_00198.expInvWENN_ne_top_of_gt_one`,
  `Papers.arxiv_2605_00198.expInvWENN_eq_top_of_lt_one`,
  `Papers.arxiv_2605_00198.exists_beta_one_expInvWENN_eq_top`,
  `Papers.arxiv_2605_00198.exists_beta_one_expInvWENN_ne_top`: Lemma 2(A), including explicit
  i.i.d. witnesses at `β = 1` with `E[1/W] = ∞` and `E[1/W] < ∞`.
- `Papers.arxiv_2605_00198.isRegularlyVarying_scaleB`,
  `Papers.arxiv_2605_00198.isRegularlyVarying_scaleA_of_beta_one`: Lemma 2(B).
- `Papers.arxiv_2605_00198.tendsto_id_mul_cdfW_inv_div_truncIntegralW_nhds_zero`,
  `Papers.arxiv_2605_00198.tendsto_scaleA_div_scaleB_atTop`: Lemma 2(C).
- `Papers.arxiv_2605_00198.tendstoInDistribution_invWeightSum_div_scaleB`: `eq:main-A`.
- `Papers.arxiv_2605_00198.tendstoInMeasure_invWeightSum_div_scaleA`,
  `Papers.arxiv_2605_00198.tendstoInDistribution_invWeightSum_div_scaleA`: `eq:main-B`.

## Source correspondence

Corresponds to `sts-review.tex` (`arXiv:2605.00198`):
- Lemma 2: Parts (A), (B), (C).
- Section 6.2: proved via Laplace transforms and Potter bounds.
- Section 6.3: proved via truncation at `ε * A(n)`, Lemma 2(C),
  and Karamata integration for the truncated second moment.

## Formalization Notes

See `README.md#formalization-notes` for the `β = 1` `G(u) = u |log u|^γ` divergence issue at
`sts-review.tex:238`; here `exists_beta_one_expInvWENN_ne_top` uses the genuine finite-mean
density `G(u) = 1 - exp(-u / (2 + (log (1 + u⁻¹)) ^ 2))`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology Asymptotics

namespace Papers.arxiv_2605_00198

/-! ### 1. Regular and Slow Variation Helpers for `cdfW` and `truncIntegralW` -/

/-- If `cdfW gW` is regularly varying of index `β` at `0⁺`, then `u ↦ cdfW gW u⁻¹` is
regularly varying of index `-β` at `+∞`. -/
lemma isRegularlyVarying_cdfW_inv {gW : ℝ → ℝ} {β : ℝ}
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) β) :
    Asymptotics.IsRegularlyVarying (fun u ↦ cdfW gW u⁻¹) (-β) :=
  Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp hrv

/-- When `cdfW gW` is regularly varying of index `1` at `0⁺`, `u ↦ u * cdfW gW u⁻¹` is
slowly varying at `+∞`. -/
lemma isSlowlyVarying_id_mul_cdfW_inv {gW : ℝ → ℝ}
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) 1) :
    Asymptotics.IsSlowlyVarying (fun u ↦ u * cdfW gW u⁻¹) := by
  have h1 := Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
    (isRegularlyVarying_cdfW_inv hrv)
  refine h1.congr ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
  dsimp only; rw [neg_neg, Real.rpow_one]

private lemma isSlowlyVarying_comp_isRegularlyVarying {L f : ℝ → ℝ} {ρ : ℝ}
    (hL : Asymptotics.IsSlowlyVarying L) (hL_meas : Measurable L)
    (hf : Asymptotics.IsRegularlyVarying f ρ) (hf_top : Tendsto f atTop atTop) :
    Asymptotics.IsSlowlyVarying (fun x ↦ L (f x)) := by
  refine ⟨hf_top.eventually hL.1, fun c hc ↦ ?_⟩
  have hcr : 0 < c ^ ρ := Real.rpow_pos_of_pos hc ρ
  let a : ℝ := c ^ ρ / 2
  let b : ℝ := 2 * c ^ ρ
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (hL.tendstoUniformlyOn_div hL_meas (half_pos hcr) (b := b))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (hunif ε hε)
  have hmem : ∀ᶠ x in atTop, f (c * x) / f x ∈ Icc a b :=
    ((hf.tendsto_div hc).eventually
      (Ioo_mem_nhds (half_lt_self hcr) (lt_two_mul_self hcr))).mono
      fun _ hx ↦ Ioo_subset_Icc_self hx
  obtain ⟨X, hX⟩ := eventually_atTop.mp ((hf_top.eventually_ge_atTop Y).and (hf.1.and hmem))
  refine ⟨X, fun x hx ↦ ?_⟩
  obtain ⟨hfxY, hfx0, hux⟩ := hX x hx
  have hstep := hY (f x) hfxY (f (c * x) / f x) hux
  rw [dist_comm, div_mul_cancel₀ _ hfx0.ne'] at hstep
  exact hstep

private lemma monotone_tendsto_atTop_or_nhds {f : ℝ → ℝ} (hf : Monotone f) :
    Tendsto f atTop atTop ∨
      ∃ c : ℝ, BddAbove (range f) ∧ Tendsto f atTop (𝓝 c) ∧ ∀ t, f t ≤ c := by
  by_cases hbdd : BddAbove (range f)
  · exact Or.inr ⟨⨆ t, f t, hbdd, tendsto_atTop_ciSup hf hbdd, fun t ↦ le_ciSup hbdd t⟩
  · left; rw [tendsto_atTop]; intro M
    have hex : ∃ t₀ : ℝ, M ≤ f t₀ := by
      by_contra h; push Not at h
      exact hbdd ⟨M, by rintro _ ⟨t, rfl⟩; exact (h t).le⟩
    obtain ⟨t₀, ht₀⟩ := hex
    exact eventually_atTop.mpr ⟨t₀, fun t ht ↦ ht₀.trans (hf ht)⟩

private lemma truncIntegralW_split_one {gW : ℝ → ℝ} {t : ℝ} (ht : 1 ≤ t) :
    truncIntegralW gW t = truncIntegralW gW 1 + ∫ u in (1 : ℝ)..t, cdfW gW u⁻¹ := by
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioc 1 t) :=
    disjoint_left.mpr fun _ h1' h2' ↦ not_le_of_gt h2'.1 h1'.2
  rw [truncIntegralW_def, truncIntegralW_def, ← Ioc_union_Ioc_eq_Ioc zero_le_one ht,
    setIntegral_union hdisj measurableSet_Ioc (integrableOn_cdfW_inv_Ioc gW 1)
      ((integrableOn_cdfW_inv_Ioc gW t).mono_set (Ioc_subset_Ioc_left zero_le_one)),
    intervalIntegral.integral_of_le ht]

private lemma intervalIntegral_id_mul_cdfW_inv_div_eq {gW : ℝ → ℝ} {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1 : ℝ)..x, cdfW gW t⁻¹ = ∫ t in (1 : ℝ)..x, (t * cdfW gW t⁻¹) / t :=
  intervalIntegral.integral_congr fun t ht ↦ by
    rw [uIcc_of_le hx] at ht
    exact (mul_div_cancel_left₀ _ (zero_lt_one.trans_le ht.1).ne').symm

private lemma truncIntegralW_locallyIntegrable_and_tendsto {gW : ℝ → ℝ}
    (hgW0 : ∀ w > 0, 0 ≤ gW w) (hint : IntegrableOn gW (Ioi 0) volume)
    (h1 : ∫ w in Ioi 0, gW w = 1) (hdiv : Tendsto (truncIntegralW gW) atTop atTop) :
    LocallyIntegrableOn (fun u ↦ (u * cdfW gW u⁻¹) / u) (Ici 1) volume ∧
      Tendsto (fun x ↦ ∫ t in (1 : ℝ)..x, (t * cdfW gW t⁻¹) / t) atTop atTop := by
  refine ⟨?_, ?_⟩
  · exact ((continuousOn_id.mul ((continuous_cdfW hgW0 hint h1).comp_continuousOn
      (continuousOn_inv₀.mono fun u hu ↦ (zero_lt_one.trans_le hu).ne'))).div
      continuousOn_id fun u hu ↦ (zero_lt_one.trans_le hu).ne').locallyIntegrableOn
      measurableSet_Ici
  · refine ((tendsto_atTop_add_const_right atTop (-truncIntegralW gW 1) hdiv).congr
      (fun _ ↦ sub_eq_add_neg _ _)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [truncIntegralW_split_one hx, intervalIntegral_id_mul_cdfW_inv_div_eq hx]
    ring

/-- When `cdfW gW` is regularly varying of index `1` at `0⁺`, `truncIntegralW gW` is slowly
varying at `+∞`. -/
lemma isSlowlyVarying_truncIntegralW {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) 1) :
    Asymptotics.IsSlowlyVarying (truncIntegralW gW) := by
  have hgW0 : ∀ w > 0, 0 ≤ gW w := fun w hw ↦ (hgW w hw).le
  let L : ℝ → ℝ := fun u ↦ u * cdfW gW u⁻¹
  have hL : Asymptotics.IsSlowlyVarying L := isSlowlyVarying_id_mul_cdfW_inv hrv
  have hL_meas : Measurable L := measurable_id.mul ((measurable_cdfW gW).comp measurable_inv)
  rcases monotone_tendsto_atTop_or_nhds (mono_truncIntegralW gW) with
    hdiv | ⟨c, _, hc_tend, hc_ge⟩
  · obtain ⟨hloc, hdiv_int⟩ := truncIntegralW_locallyIntegrable_and_tendsto hgW0 hint h1 hdiv
    have hequiv : truncIntegralW gW ~[atTop] fun x ↦ ∫ t in (1 : ℝ)..x, L t / t := by
      refine Asymptotics.isEquivalent_of_tendsto_one ?_
      have hlim : Tendsto (fun x ↦ (truncIntegralW gW 1 /
            ∫ t in (1 : ℝ)..x, L t / t) + 1) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.div_atTop hdiv_int).add tendsto_const_nhds
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ), hdiv_int.eventually_gt_atTop 0]
        with x hx hIx
      dsimp only [Pi.div_apply]
      rw [truncIntegralW_split_one hx, intervalIntegral_id_mul_cdfW_inv_div_eq hx]
      dsimp only [L] at hIx ⊢
      rw [add_div, div_self hIx.ne']
    exact (hL.isSlowlyVarying_integral_div hL_meas one_pos hloc hdiv_int).of_isEquivalent hequiv
  · exact Asymptotics.IsSlowlyVarying.of_tendsto_nhds
      ((truncIntegralW_pos hgW hint h1 one_pos).trans_le (hc_ge 1)) hc_tend

/-! ### 2. Lemma 2(A): Moment Criterion and `β = 1` Boundary Witnesses -/

/-- Lemma 2(A), first part: if `cdfW gW` is regularly varying of index `β > 1` at `0⁺`, then
`E[1/W] < ∞` (`expInvWENN P W ≠ ⊤`). -/
theorem expInvWENN_ne_top_of_gt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW) {β : ℝ} (hβ : 1 < β)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) β) :
    expInvWENN P W ≠ ⊤ := by
  rw [← integrable_inv_W_iff_expInvWENN_ne_top hbasic.pos_W hbasic.measurable_W,
    integrable_inv_W_iff_integrableOn_cdfW_inv hbasic.pos_W hbasic.measurable_W
      (weightMeasure_def gW ▸ hbasic.hasLaw_W)]
  let L : ℝ → ℝ := fun u ↦ u ^ β * cdfW gW u⁻¹
  have hL : Asymptotics.IsSlowlyVarying L := by
    simpa only [L, neg_neg] using
      Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
        (isRegularlyVarying_cdfW_inv hrv)
  have hL_meas : Measurable L :=
    (measurable_id.pow_const β).mul ((measurable_cdfW gW).comp measurable_inv)
  have hev := hL.eventually_integrableOn_Ioi_rpow_mul hL_meas (α := -β) (by linarith)
  obtain ⟨T, hT_int, hT_pos⟩ := (hev.and (eventually_gt_atTop (0 : ℝ))).exists
  have hIoi_T : IntegrableOn (fun u ↦ cdfW gW u⁻¹) (Ioi T) volume := by
    refine hT_int.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    dsimp only [L]
    rw [← mul_assoc, ← Real.rpow_add (hT_pos.trans hu), neg_add_cancel, Real.rpow_zero, one_mul]
  rw [← Ioc_union_Ioi_eq_Ioi hT_pos.le]
  exact (integrableOn_cdfW_inv_Ioc gW T).union hIoi_T

/-- Lemma 2(A), second part: if `cdfW gW` is regularly varying of index `β < 1` at `0⁺`,
then `E[1/W] = ∞` (`expInvWENN P W = ⊤`). -/
theorem expInvWENN_eq_top_of_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW) {β : ℝ} (hβ1 : β < 1)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) β) :
    expInvWENN P W = ⊤ := by
  rw [expInvWENN_eq_top_iff_tendsto_truncIntegralW hbasic.pos_W hbasic.measurable_W
    (weightMeasure_def gW ▸ hbasic.hasLaw_W)]
  let L : ℝ → ℝ := fun u ↦ u ^ β * cdfW gW u⁻¹
  have hL : Asymptotics.IsSlowlyVarying L := by
    simpa only [L, neg_neg] using
      Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
        (isRegularlyVarying_cdfW_inv hrv)
  have hL_meas : Measurable L :=
    (measurable_id.pow_const β).mul ((measurable_cdfW gW).comp measurable_inv)
  obtain ⟨T, hT_pos, _, hequiv⟩ :=
    hL.exists_isEquivalent_integral_rpow_mul hL_meas (α := -β) (by linarith)
  have htop_rhs : Tendsto (fun x ↦ x ^ (-β + 1) * L x / (-β + 1)) atTop atTop := by
    have h1 := hL.tendsto_rpow_mul_atTop hL_meas (ε := 1 - β) (sub_pos.mpr hβ1)
    exact (by simpa only [neg_add_eq_sub] using h1 :
      Tendsto (fun x ↦ x ^ (-β + 1) * L x) atTop atTop).atTop_div_const (by linarith)
  refine tendsto_atTop_mono' atTop ?_ (hequiv.symm.tendsto_atTop htop_rhs)
  filter_upwards [eventually_ge_atTop T] with x hx
  rw [intervalIntegral.integral_of_le hx]
  have heq : ∫ t in Ioc T x, t ^ (-β) * L t = ∫ t in Ioc T x, cdfW gW t⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    dsimp only [L]
    rw [← mul_assoc, ← Real.rpow_add (hT_pos.trans ht.1), neg_add_cancel, Real.rpow_zero, one_mul]
  rw [heq, truncIntegralW_def]
  exact setIntegral_mono_set (integrableOn_cdfW_inv_Ioc gW x)
    (ae_of_all _ fun u ↦ cdfW_nonneg gW u⁻¹)
    (Eventually.of_forall (Ioc_subset_Ioc_left hT_pos.le))

/-- Lemma 2(A), `β = 1` divergent witness: the unit exponential weight (`weibullPDFReal 1 1`)
satisfies `HasLaw (Z 0) (gaussianReal 0 1) P`, `IsBasicAssumption`, `IsIidSample`,
`IsRegularlyVaryingAtZero (cdfW gW) 1`, and `expInvWENN P (W 0) = ⊤`. -/
theorem exists_beta_one_expInvWENN_eq_top (μ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X W Z : ℕ → Ω → ℝ) (gZ gW : ℝ → ℝ),
      HasLaw (Z 0) (gaussianReal 0 1) P ∧
      IsBasicAssumption P (Z 0) (W 0) gZ gW ∧ IsIidSample P X W Z μ ∧
      Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) 1 ∧ expInvWENN P (W 0) = ⊤ := by
  obtain ⟨Ω, mΩ, P, hP, X, W, Z, gZ, gW, hZ0, hbasic, hiid, _, hcdf⟩ :=
    exists_weibull_iid_witness 1 μ one_pos
  refine ⟨Ω, mΩ, P, hP, X, W, Z, gZ, gW, hZ0, hbasic, hiid, ?_, ?_⟩
  · have hid : Asymptotics.IsRegularlyVaryingAtZero (id : ℝ → ℝ) 1 := by
      refine ⟨eventually_mem_nhdsWithin, fun c _ ↦ ?_⟩
      simp only [Real.rpow_one]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      simp only [id_eq, mul_div_cancel_right₀ _ hu.ne']
    have hequiv : cdfW gW ~[𝓝[>] (0 : ℝ)] id := by
      refine Asymptotics.isEquivalent_of_tendsto_one ?_
      have hd : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
      have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ (mem_Ioi.mp hx).ne')
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      dsimp only [Pi.div_apply, id_eq]
      rw [slope_def_field, sub_zero, neg_zero, Real.exp_zero, sub_self, sub_zero,
        hcdf u hu.le, Real.rpow_one]
    exact hid.of_isEquivalent hequiv
  · rw [expInvWENN_eq_top_iff_tendsto_truncIntegralW hbasic.pos_W hbasic.measurable_W
      (weightMeasure_def gW ▸ hbasic.hasLaw_W)]
    have hlow : ∀ᶠ t in atTop, (1 / 2 : ℝ) * Real.log t ≤ truncIntegralW gW t := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hsplit := truncIntegralW_split_one (gW := gW) ht
      have hint_inv : IntervalIntegrable (fun u : ℝ ↦ (1 / 2 : ℝ) * u⁻¹) volume 1 t :=
        (continuousOn_const.mul (continuousOn_inv₀.mono fun u hu ↦ by
          rw [uIcc_of_le ht] at hu; exact (zero_lt_one.trans_le hu.1).ne')).intervalIntegrable
      have hint_cdf : IntervalIntegrable (fun u ↦ cdfW gW u⁻¹) volume 1 t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
          ((integrableOn_cdfW_inv_Ioc gW t).mono_set (Ioc_subset_Ioc_left zero_le_one))
      have hmono := intervalIntegral.integral_mono_on ht hint_inv hint_cdf fun u hu ↦ ?_
      · rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one
          (zero_lt_one.trans_le ht), div_one] at hmono
        linarith [truncIntegralW_nonneg gW 1]
      · have huinv : 0 < u⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hu.1)
        rw [hcdf u⁻¹ huinv.le, Real.rpow_one]
        have hexp : Real.exp (-u⁻¹) ≤ (1 + u⁻¹)⁻¹ := by
          rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u⁻¹])
        have hstep : (1 / 2 : ℝ) * u⁻¹ ≤ u⁻¹ / (1 + u⁻¹) := by
          rw [one_div, mul_comm, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left huinv.le (by positivity)
            (by linarith [inv_le_one_of_one_le₀ hu.1])
        have hid_eq : 1 - (1 + u⁻¹)⁻¹ = u⁻¹ / (1 + u⁻¹) := by
          have hne : 1 + u⁻¹ ≠ 0 := by positivity
          field_simp [hne]; ring
        linarith
    exact tendsto_atTop_mono' atTop hlow
      (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))

private noncomputable def finMeanPhi (u : ℝ) : ℝ :=
  u / (2 + (Real.log (1 + u⁻¹)) ^ 2)

private noncomputable def finMeanPhiDeriv (u : ℝ) : ℝ :=
  (2 + (Real.log (1 + u⁻¹)) ^ 2 + 2 * Real.log (1 + u⁻¹) / (u + 1)) /
    (2 + (Real.log (1 + u⁻¹)) ^ 2) ^ 2

private noncomputable def finMeanDensity (w : ℝ) : ℝ :=
  if 0 < w then finMeanPhiDeriv w * Real.exp (-(finMeanPhi w)) else 0

private lemma finMeanPhi_pos {u : ℝ} (hu : 0 < u) : 0 < finMeanPhi u :=
  div_pos hu (by positivity)

private lemma finMeanPhi_le_half {u : ℝ} (hu : 0 < u) : finMeanPhi u ≤ u / 2 :=
  div_le_div_of_nonneg_left hu.le two_pos (by linarith [sq_nonneg (Real.log (1 + u⁻¹))])

private lemma finMeanPhiDeriv_pos {u : ℝ} (hu : 0 < u) : 0 < finMeanPhiDeriv u := by
  have hlog : 0 < Real.log (1 + u⁻¹) := Real.log_pos (by linarith [inv_pos.mpr hu])
  exact div_pos (by positivity) (by positivity)

private lemma finMeanDensity_pos {w : ℝ} (hw : 0 < w) : 0 < finMeanDensity w := by
  simp only [finMeanDensity, hw, ↓reduceIte]
  exact mul_pos (finMeanPhiDeriv_pos hw) (Real.exp_pos _)

private lemma finMeanDensity_continuousOn : ContinuousOn finMeanDensity (Ioi 0) := by
  have h1 : ContinuousOn (fun w : ℝ ↦ 1 + w⁻¹) (Ioi 0) :=
    continuousOn_const.add (continuousOn_inv₀.mono fun w hw ↦ (mem_Ioi.mp hw).ne')
  have hlog : ContinuousOn (fun w : ℝ ↦ Real.log (1 + w⁻¹)) (Ioi 0) :=
    h1.log fun w hw ↦ (by linarith [inv_pos.mpr (mem_Ioi.mp hw)] : 1 + w⁻¹ ≠ 0)
  have hD : ContinuousOn (fun w : ℝ ↦ 2 + (Real.log (1 + w⁻¹)) ^ 2) (Ioi 0) :=
    continuousOn_const.add (hlog.pow 2)
  have hphi : ContinuousOn finMeanPhi (Ioi 0) :=
    continuousOn_id.div hD fun _ _ ↦ (by positivity : 2 + (Real.log _) ^ 2 ≠ 0)
  have hderiv : ContinuousOn finMeanPhiDeriv (Ioi 0) :=
    ((hD.add ((continuousOn_const.mul hlog).div (continuousOn_id.add continuousOn_const)
      fun w hw ↦ (by linarith [mem_Ioi.mp hw] : w + 1 ≠ 0))).div (hD.pow 2)
      fun _ _ ↦ (by positivity : (2 + (Real.log _) ^ 2) ^ 2 ≠ 0))
  exact (hderiv.mul (Real.continuous_exp.comp_continuousOn hphi.neg)).congr fun w hw ↦ by
    simp [finMeanDensity, mem_Ioi.mp hw]

private lemma finMeanDensity_measurable : Measurable finMeanDensity := by
  rw [show finMeanDensity = (Ioi 0).piecewise finMeanDensity 0 by
    ext w; by_cases hw : 0 < w <;> simp [Set.piecewise, finMeanDensity, hw]]
  exact finMeanDensity_continuousOn.measurable_piecewise continuousOn_const measurableSet_Ioi

private lemma hasDerivAt_finMeanPhi {u : ℝ} (hu : 0 < u) :
    HasDerivAt finMeanPhi (finMeanPhiDeriv u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t⁻¹) (-(u ^ 2)⁻¹) u := by
    simpa using (hasDerivAt_inv hu.ne').const_add 1
  have hlog := h1.log (by positivity : 1 + u⁻¹ ≠ 0)
  have hD : HasDerivAt (fun t : ℝ ↦ 2 + (Real.log (1 + t⁻¹)) ^ 2)
      (2 * Real.log (1 + u⁻¹) * (-(u ^ 2)⁻¹ / (1 + u⁻¹))) u := by
    simpa [pow_two] using ((hlog.pow 2).const_add 2)
  have hD_ne : 2 + (Real.log (1 + u⁻¹)) ^ 2 ≠ 0 := by positivity
  refine ((hasDerivAt_id u).div hD hD_ne).congr_deriv ?_
  dsimp only [finMeanPhiDeriv, id_eq]
  field_simp [hu.ne', (by linarith : u + 1 ≠ 0), hD_ne]; ring

private lemma lintegral_finMeanDensity_Ioc {u : ℝ} (hu : 0 < u) :
    ∫⁻ w in Ioc 0 u, ENNReal.ofReal (finMeanDensity w) =
      ENNReal.ofReal (1 - Real.exp (-(finMeanPhi u))) := by
  let a : ℕ → ℝ := fun n ↦ u / ((n : ℝ) + 2)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ div_pos hu (by positivity)
  have ha_lt : ∀ n : ℕ, a n < u := fun n ↦ div_lt_self hu (by linarith)
  have hunion : Ioc 0 u = ⋃ n : ℕ, Ioc (a n) u := by
    ext w; simp only [mem_Ioc, mem_iUnion]
    refine ⟨fun ⟨hw0, hwu⟩ ↦ ?_, fun ⟨n, hnw, hwu⟩ ↦ ⟨(ha_pos n).trans hnw, hwu⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (u / w); rw [div_lt_iff₀ hw0] at hn
    exact ⟨n, (div_lt_iff₀ (by positivity)).mpr (by nlinarith), hwu⟩
  have hmono : Monotone fun n : ℕ ↦ Ioc (a n) u := fun m n hmn ↦
    Ioc_subset_Ioc_left (div_le_div_of_nonneg_left hu.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 2))
  have hterm : ∀ n : ℕ, ∫⁻ w in Ioc (a n) u, ENNReal.ofReal (finMeanDensity w) =
      ENNReal.ofReal (Real.exp (-(finMeanPhi (a n))) - Real.exp (-(finMeanPhi u))) := fun n ↦ by
    have hcont_cc : ContinuousOn finMeanDensity (Icc (a n) u) :=
      finMeanDensity_continuousOn.mono fun w hw ↦ lt_of_lt_of_le (ha_pos n) hw.1
    have hcongr : EqOn finMeanDensity
        (fun w ↦ finMeanPhiDeriv w * Real.exp (-(finMeanPhi w))) (uIcc (a n) u) := fun w hw ↦ by
      rw [uIcc_of_le (ha_lt n).le] at hw; simp [finMeanDensity, (ha_pos n).trans_le hw.1]
    have hderiv : ∀ w ∈ uIcc (a n) u, HasDerivAt (fun t ↦ -Real.exp (-(finMeanPhi t)))
        (finMeanPhiDeriv w * Real.exp (-(finMeanPhi w))) w := fun w hw ↦ by
      rw [uIcc_of_le (ha_lt n).le] at hw
      refine ((hasDerivAt_finMeanPhi ((ha_pos n).trans_le hw.1)).neg.exp.neg).congr_deriv ?_
      dsimp only [Pi.neg_apply]; ring
    have hint_a : IntervalIntegrable (fun w ↦ finMeanPhiDeriv w * Real.exp (-(finMeanPhi w)))
        volume (a n) u :=
      ((hcont_cc.mono (by rw [uIcc_of_le (ha_lt n).le])).congr fun w hw ↦
        (hcongr hw).symm).intervalIntegrable
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont_cc.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self) (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw ↦
      (finMeanDensity_pos ((ha_pos n).trans hw.1)).le),
      ← intervalIntegral.integral_of_le (ha_lt n).le, intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_a]
    congr 1; ring
  rw [hunion, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  simp_rw [hterm]
  have ha_lim : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hphi_lim : Tendsto (fun n : ℕ ↦ finMeanPhi (a n)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (finMeanPhi_pos (ha_pos n)).le)
      (fun n ↦ finMeanPhi_le_half (ha_pos n)) (by simpa using ha_lim.div_const 2)
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      (Real.exp (-(finMeanPhi (a n))) - Real.exp (-(finMeanPhi u))))
      atTop (𝓝 (ENNReal.ofReal (1 - Real.exp (-(finMeanPhi u))))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa using (Real.continuous_exp.continuousAt.tendsto.comp hphi_lim.neg).sub_const _)
  refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
    (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (finMeanPhi_pos (ha_pos n)).le)]))
    (le_of_tendsto hlim (Eventually.of_forall fun n ↦ le_iSup
      (fun m : ℕ ↦ ENNReal.ofReal (Real.exp (-(finMeanPhi (a m))) -
        Real.exp (-(finMeanPhi u)))) n))

private lemma lintegral_finMeanDensity_Ioi :
    ∫⁻ w in Ioi 0, ENNReal.ofReal (finMeanDensity w) = 1 := by
  have hunion : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc 0 ((n : ℝ) + 1) := by
    ext w; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    exact ⟨fun hw ↦ ⟨⌈w⌉₊, hw, by linarith [Nat.le_ceil w]⟩, fun ⟨_, hw, _⟩ ↦ hw⟩
  have hmono : Monotone fun n : ℕ ↦ Ioc (0 : ℝ) ((n : ℝ) + 1) :=
    fun m n hmn ↦ Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
  rw [hunion, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  simp_rw [fun n : ℕ ↦ lintegral_finMeanDensity_Ioc (u := (n : ℝ) + 1) (by positivity)]
  have hphi_top : Tendsto (fun n : ℕ ↦ finMeanPhi ((n : ℝ) + 1)) atTop atTop := by
    refine tendsto_atTop_mono (fun n : ℕ ↦ ?_) ((tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).atTop_div_const (by norm_num : (0 : ℝ) < 3))
    let u : ℝ := (n : ℝ) + 1
    have hlog_le : Real.log (1 + u⁻¹) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u⁻¹),
        inv_le_one_of_one_le₀ (by dsimp only [u]; linarith : 1 ≤ u)]
    have hlog_nn : 0 ≤ Real.log (1 + u⁻¹) :=
      Real.log_nonneg (by linarith [inv_pos.mpr (by positivity : 0 < u)])
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - Real.exp (-(finMeanPhi ((n : ℝ) + 1)))))
      atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    have hsub : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-(finMeanPhi ((n : ℝ) + 1))))
        atTop (𝓝 1) := by
      simpa only [Function.comp_apply, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hphi_top))
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
  refine le_antisymm (iSup_le fun n ↦ by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-(finMeanPhi ((n : ℝ) + 1)))]))
    (le_of_tendsto hlim (Eventually.of_forall fun n ↦ le_iSup
      (fun m : ℕ ↦ ENNReal.ofReal (1 - Real.exp (-(finMeanPhi ((m : ℝ) + 1))))) n))

private lemma integrableOn_finMeanDensity : IntegrableOn finMeanDensity (Ioi 0) volume := by
  refine ⟨finMeanDensity_measurable.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦
    Real.eNorm_eq_ofReal (finMeanDensity_pos hw).le, lintegral_finMeanDensity_Ioi]
  exact ENNReal.one_lt_top

private lemma integral_finMeanDensity : ∫ w in Ioi 0, finMeanDensity w = 1 := by
  have h1 := lintegral_finMeanDensity_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal integrableOn_finMeanDensity
    (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw ↦ (finMeanDensity_pos hw).le)] at h1
  exact ENNReal.ofReal_eq_one.mp h1

private lemma finMean_cdfW_eq {u : ℝ} (hu : 0 < u) :
    cdfW finMeanDensity u = 1 - Real.exp (-(finMeanPhi u)) := by
  have hlint := lintegral_finMeanDensity_Ioc hu
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_finMeanDensity.mono_set Ioc_subset_Ioi_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw ↦ (finMeanDensity_pos hw.1).le),
    ← cdfW_eq_setIntegral (fun _ hw ↦ (finMeanDensity_pos hw).le)
      integrableOn_finMeanDensity integral_finMeanDensity u] at hlint
  have hres := congrArg ENNReal.toReal hlint
  rwa [ENNReal.toReal_ofReal (cdfW_nonneg finMeanDensity u),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (finMeanPhi_pos hu).le)))] at hres

private lemma exists_iid_witness_of_density (μ : ℝ) (gW : ℝ → ℝ)
    (hgW_cont : ContinuousOn gW (Ioi 0)) (hgW_pos : ∀ w > 0, 0 < gW w) (hgW_meas : Measurable gW)
    (hgW_lint : ∫⁻ w in Ioi 0, ENNReal.ofReal (gW w) = 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X W Z : ℕ → Ω → ℝ) (gZ : ℝ → ℝ),
      HasLaw (Z 0) (gaussianReal 0 1) P ∧
      IsBasicAssumption P (Z 0) (W 0) gZ gW ∧ IsIidSample P X W Z μ := by
  let gZ : ℝ → ℝ := gaussianPDFReal 0 1
  let μZ : Measure ℝ := volume.withDensity (fun z ↦ ENNReal.ofReal (gZ z))
  let μW : Measure ℝ := volume.withDensity (fun w ↦ if 0 < w then ENNReal.ofReal (gW w) else 0)
  have hμZ_eq : μZ = gaussianReal 0 1 := Measure.ext fun s hs ↦ by
    rw [gaussianReal_apply 0 one_ne_zero s, withDensity_apply _ hs]
    exact setLIntegral_congr_fun hs fun x _ ↦ by rw [gaussianPDF_def]
  have hμZ_prob : IsProbabilityMeasure μZ := by rw [hμZ_eq]; infer_instance
  have hμW_prob : IsProbabilityMeasure μW := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← hgW_lint,
      ← lintegral_indicator measurableSet_Ioi]
    exact lintegral_congr fun w ↦ by by_cases hw : 0 < w <;> simp [hw]⟩
  have hμW_Iic : μW (Iic 0) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic, setLIntegral_eq_zero_iff measurableSet_Iic
      (Measurable.ite measurableSet_Ioi hgW_meas.ennreal_ofReal measurable_const)]
    exact ae_of_all _ fun w hw ↦ by simp [not_lt.mpr (mem_Iic.mp hw)]
  let Ω := ℕ → ℝ × ℝ
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ μZ.prod μW)
  let Z : ℕ → Ω → ℝ := fun i ω ↦ (ω i).1
  let W : ℕ → Ω → ℝ := fun i ω ↦ if 0 < (ω i).2 then (ω i).2 else 1
  let X : ℕ → Ω → ℝ := fun i ω ↦ μ + √(W i ω) * Z i ω
  have hmZ : ∀ i, Measurable (Z i) := fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hmW : ∀ i, Measurable (W i) := fun i ↦
    let h2 : Measurable fun ω : Ω ↦ (ω i).2 := measurable_snd.comp (measurable_pi_apply i)
    Measurable.ite (measurableSet_lt measurable_const h2) h2 measurable_const
  have hWpos : ∀ i ω, 0 < W i ω := fun i ω ↦ by
    dsimp only [W]; split_ifs with hw <;> [exact hw; exact one_pos]
  have hm0 : Measurable (fun ω : Ω ↦ ω 0) := measurable_pi_apply 0
  have hπ0 : HasLaw (fun ω : Ω ↦ ω 0) (μZ.prod μW) P :=
    (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ μZ.prod μW) 0).hasLaw
  have hZ0 : HasLaw (Z 0) μZ P := ⟨(hmZ 0).aemeasurable, by
    change P.map (Prod.fst ∘ fun ω : Ω ↦ ω 0) = μZ
    rw [← Measure.map_map measurable_fst hm0, hπ0.map_eq, Measure.map_fst_prod]; simp⟩
  have hW0_raw : HasLaw (fun ω : Ω ↦ (ω 0).2) μW P := ⟨(measurable_snd.comp hm0).aemeasurable, by
    change P.map (Prod.snd ∘ fun ω : Ω ↦ ω 0) = μW
    rw [← Measure.map_map measurable_snd hm0, hπ0.map_eq, Measure.map_snd_prod]; simp⟩
  have hW0_ae : W 0 =ᵐ[P] fun ω : Ω ↦ (ω 0).2 := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {ω : Ω | ¬ W 0 ω = (ω 0).2} ⊆ (fun ω : Ω ↦ (ω 0).2) ⁻¹' Iic 0 := fun ω hω ↦ by
      simp only [mem_ofPred_eq, mem_preimage, mem_Iic, W] at hω ⊢
      by_contra hpos; exact hω (ite_eq_left_iff.mpr fun h ↦ absurd (not_le.mp hpos) h)
    refine measure_mono_null hsub ?_
    have h_eq : P ((fun ω : Ω ↦ (ω 0).2) ⁻¹' Iic 0) =
        (P.map (fun ω : Ω ↦ (ω 0).2)) (Iic 0) :=
      (Measure.map_apply (measurable_snd.comp hm0) measurableSet_Iic).symm
    rw [h_eq, hW0_raw.map_eq, hμW_Iic]
  have hW0 : HasLaw (W 0) μW P :=
    ⟨(hmW 0).aemeasurable, by rw [Measure.map_congr hW0_ae, hW0_raw.map_eq]⟩
  have hZW0_ae : (fun ω : Ω ↦ (Z 0 ω, W 0 ω)) =ᵐ[P] fun ω : Ω ↦ ω 0 :=
    hW0_ae.mono fun _ hω ↦ Prod.ext rfl hω
  have hindep0 : IndepFun (Z 0) (W 0) P := (indepFun_iff_hasLaw_prodMk_prod hZ0 hW0).mpr
    ⟨((hmZ 0).prodMk (hmW 0)).aemeasurable, by rw [Measure.map_congr hZW0_ae, hπ0.map_eq]⟩
  have hZ0_gauss : HasLaw (Z 0) (gaussianReal 0 1) P := by rwa [← hμZ_eq]
  have hm_proj : Measurable (fun p : ℝ × ℝ ↦ (p.1, if 0 < p.2 then p.2 else 1)) :=
    measurable_fst.prodMk (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      measurable_snd measurable_const)
  refine ⟨Ω, inferInstance, P, inferInstance, X, W, Z, gZ, hZ0_gauss, ?_, ?_⟩
  · rw [isBasicAssumption_def]
    refine ⟨hmZ 0, hmW 0, hWpos 0, hindep0,
      by dsimp only [gZ]; rw [gaussianPDFReal_def]; fun_prop,
      fun z ↦ gaussianPDFReal_pos 0 1 z one_ne_zero, hZ0, hgW_cont, fun w hw ↦ hgW_pos w hw, hW0,
      (by rw [hZ0_gauss.map_eq]; exact (memLp_id_gaussianReal 1).integrable le_rfl :
        Integrable id (P.map (Z 0))).comp_measurable (hmZ 0),
      by rw [hZ0_gauss.integral_eq]; exact integral_id_gaussianReal,
      (by rw [hZ0_gauss.map_eq]; exact (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq :
        Integrable (fun x : ℝ ↦ x ^ 2) (P.map (Z 0))).comp_measurable (hmZ 0), ?_⟩
    have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    change Var[id; gaussianReal 0 1] = (1 : ℝ≥0) at hvar
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simp only [id, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hvar
    rwa [← integral_map (hmZ 0).aemeasurable (continuous_pow 2).aestronglyMeasurable,
      hZ0_gauss.map_eq]
  · rw [isIidSample_def]
    exact ⟨fun i ↦ ⟨hmZ i, hmW i⟩, hWpos, fun _ _ ↦ rfl,
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μZ.prod μW)).comp
        (fun _ p ↦ (p.1, if 0 < p.2 then p.2 else 1)) (fun _ ↦ hm_proj),
      fun i ↦ (Measure.identDistrib_eval_infinitePi (μZ.prod μW) i 0).comp hm_proj⟩

/-- Lemma 2(A), `β = 1` convergent witness: there exists an i.i.d. Gaussian-mixture model with
smooth positive weight density `gW` on `(0, ∞)` satisfying `HasLaw (Z 0) (gaussianReal 0 1) P`,
`IsBasicAssumption`, `IsIidSample`, `IsRegularlyVaryingAtZero (cdfW gW) 1`, and
`E[1/W] < ∞` (`expInvWENN P (W 0) ≠ ⊤`). -/
theorem exists_beta_one_expInvWENN_ne_top (μ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X W Z : ℕ → Ω → ℝ) (gZ gW : ℝ → ℝ),
      HasLaw (Z 0) (gaussianReal 0 1) P ∧
      IsBasicAssumption P (Z 0) (W 0) gZ gW ∧ IsIidSample P X W Z μ ∧
      Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) 1 ∧ expInvWENN P (W 0) ≠ ⊤ := by
  obtain ⟨Ω, mΩ, P, hP, X, W, Z, gZ, hZ0, hbasic, hiid⟩ := exists_iid_witness_of_density μ
    finMeanDensity finMeanDensity_continuousOn (fun _ hw ↦ finMeanDensity_pos hw)
    finMeanDensity_measurable lintegral_finMeanDensity_Ioi
  refine ⟨Ω, mΩ, P, hP, X, W, Z, gZ, finMeanDensity, hZ0, hbasic, hiid, ?_, ?_⟩
  · have hlog1 : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ Real.log (1 + x)) := by
      refine Asymptotics.isSlowlyVarying_log.of_isEquivalent
        (Asymptotics.isEquivalent_of_tendsto_one ?_)
      have hnum : Tendsto (fun x : ℝ ↦ Real.log (1 + x⁻¹)) atTop (𝓝 0) := by
        have harg : Tendsto (fun x : ℝ ↦ 1 + x⁻¹) atTop (𝓝 1) := by
          simpa only [add_zero] using
            (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
        simpa only [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp harg
      have h1 : Tendsto (fun x : ℝ ↦ 1 + Real.log (1 + x⁻¹) / Real.log x) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (hnum.div_atTop Real.tendsto_log_atTop)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      dsimp only [Pi.div_apply]
      rw [show 1 + x = x * (1 + x⁻¹) by field_simp [hx0.ne']; ring,
        Real.log_mul hx0.ne' (by positivity), add_div, div_self (Real.log_pos hx).ne']
    have hD : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ 2 + (Real.log (1 + x)) ^ 2) :=
      (Asymptotics.isSlowlyVarying_const two_pos).add
        ((hlog1.mul hlog1).congr (Eventually.of_forall fun x ↦ (sq _).symm))
    have hphi_inv : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ finMeanPhi x⁻¹) (-1) := by
      have hprod : Asymptotics.IsRegularlyVarying
          (fun x : ℝ ↦ x * (2 + (Real.log (1 + x)) ^ 2)) 1 := by
        simpa only [Real.rpow_one] using hD.rpow_mul 1
      refine hprod.inv.congr ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
      dsimp only [finMeanPhi]; rw [inv_inv]; field_simp
    have hphi : Asymptotics.IsRegularlyVaryingAtZero finMeanPhi 1 :=
      Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mpr
        (by simpa only [neg_neg] using hphi_inv)
    have hphi_lim : Tendsto finMeanPhi (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero'
        (eventually_mem_nhdsWithin.mono fun _ (hu : 0 < _) ↦ (finMeanPhi_pos hu).le)
        (eventually_mem_nhdsWithin.mono fun _ (hu : 0 < _) ↦ finMeanPhi_le_half hu)
        (by simpa using ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0)).mono_left
          nhdsWithin_le_nhds).div_const 2),
        eventually_mem_nhdsWithin.mono fun _ (hu : 0 < _) ↦ finMeanPhi_pos hu⟩
    have hequiv : cdfW finMeanDensity ~[𝓝[>] (0 : ℝ)] finMeanPhi := by
      refine Asymptotics.isEquivalent_of_tendsto_one ?_
      have hd : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-y)) 1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
      have hslope := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ hy ↦ (mem_Ioi.mp hy).ne')).comp hphi_lim
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      dsimp only [Function.comp_apply, Pi.div_apply]
      rw [slope_def_field, sub_zero, neg_zero, Real.exp_zero, sub_self, sub_zero,
        finMean_cdfW_eq hu]
    exact hphi.of_isEquivalent hequiv
  · rw [← integrable_inv_W_iff_expInvWENN_ne_top hbasic.pos_W hbasic.measurable_W,
      integrable_inv_W_iff_integrableOn_cdfW_inv hbasic.pos_W hbasic.measurable_W
        (weightMeasure_def finMeanDensity ▸ hbasic.hasLaw_W)]
    have hIoi2 : IntegrableOn (fun u ↦ cdfW finMeanDensity u⁻¹) (Ioi 2) volume := by
      let g : ℝ → ℝ := fun u ↦ (u * (Real.log u) ^ 2)⁻¹
      have hg_cont : ContinuousOn g (Ioi 1) :=
        ((continuousOn_id.mul ((continuousOn_id.log fun u hu ↦
          (zero_lt_one.trans (mem_Ioi.mp hu)).ne').pow 2)).inv₀ fun u hu ↦
          mul_ne_zero (zero_lt_one.trans (mem_Ioi.mp hu)).ne'
            (pow_ne_zero 2 (Real.log_pos (mem_Ioi.mp hu)).ne'))
      have hg_pos : ∀ u ∈ Ioi (1 : ℝ), 0 < g u := fun u hu ↦
        inv_pos.mpr (mul_pos (zero_lt_one.trans hu) (sq_pos_of_pos (Real.log_pos hu)))
      have hg_lint : ∫⁻ u in Ioi 2, ENNReal.ofReal (g u) ≤ ENNReal.ofReal (Real.log 2)⁻¹ := by
        have hunion : Ioi (2 : ℝ) = ⋃ n : ℕ, Ioc 2 ((n : ℝ) + 3) := by
          ext u; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
          exact ⟨fun hu ↦ ⟨⌈u⌉₊, hu, by linarith [Nat.le_ceil u]⟩, fun ⟨_, hu, _⟩ ↦ hu⟩
        have hmono : Monotone fun n : ℕ ↦ Ioc (2 : ℝ) ((n : ℝ) + 3) := fun m n hmn ↦
          Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hmn 3)
        rw [hunion, setLIntegral_iUnion_of_directed _ hmono.directed_le]
        refine iSup_le fun n ↦ ?_
        have hle_n : (2 : ℝ) ≤ (n : ℝ) + 3 := by linarith
        have hcont_cc : ContinuousOn g (Icc 2 ((n : ℝ) + 3)) :=
          hg_cont.mono fun u hu ↦ lt_of_lt_of_le one_lt_two hu.1
        have hderiv : ∀ u ∈ uIcc 2 ((n : ℝ) + 3),
            HasDerivAt (fun t ↦ -(Real.log t)⁻¹) (g u) u := fun u hu ↦ by
          rw [uIcc_of_le hle_n] at hu
          have hu1 : 1 < u := lt_of_lt_of_le one_lt_two hu.1
          have hd := ((Real.hasDerivAt_log (zero_lt_one.trans hu1).ne').inv
            (Real.log_pos hu1).ne').neg
          convert hd using 1; dsimp only [g]; rw [mul_inv]; ring
        rw [← ofReal_integral_eq_lintegral_ofReal
          (hcont_cc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
            (hg_pos u (lt_trans one_lt_two hu.1)).le)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← intervalIntegral.integral_of_le hle_n,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (hcont_cc.mono (by rw [uIcc_of_le hle_n])).intervalIntegrable]
        linarith [inv_pos.mpr (Real.log_pos (by linarith : (1 : ℝ) < (n : ℝ) + 3))]
      have hg_int : IntegrableOn g (Ioi 2) volume := by
        refine ⟨(hg_cont.mono (Ioi_subset_Ioi one_le_two)).aestronglyMeasurable
          measurableSet_Ioi, ?_⟩
        rw [HasFiniteIntegral, show ∫⁻ u in Ioi 2, ‖g u‖ₑ = ∫⁻ u in Ioi 2, ENNReal.ofReal (g u)
          from setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦
            Real.eNorm_eq_ofReal (hg_pos u (lt_trans one_lt_two hu)).le]
        exact lt_of_le_of_lt hg_lint ENNReal.ofReal_lt_top
      refine hg_int.mono' (((measurable_cdfW finMeanDensity).comp
        measurable_inv).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 2 < u)
      have hu0 : 0 < u := by linarith
      rw [Real.norm_of_nonneg (cdfW_nonneg finMeanDensity u⁻¹), finMean_cdfW_eq (inv_pos.mpr hu0)]
      refine (by linarith [Real.add_one_le_exp (-(finMeanPhi u⁻¹))] :
        1 - Real.exp (-(finMeanPhi u⁻¹)) ≤ finMeanPhi u⁻¹).trans ?_
      dsimp only [finMeanPhi, g]; rw [inv_inv, div_eq_mul_inv, mul_comm u⁻¹, ← mul_inv]
      have hsq_le : (Real.log u) ^ 2 ≤ 2 + (Real.log (1 + u)) ^ 2 :=
        (pow_le_pow_left₀ (Real.log_pos (by linarith)).le
          (Real.log_le_log hu0 (by linarith)) 2).trans (le_add_of_nonneg_left two_pos.le)
      exact inv_anti₀ (mul_pos hu0 (sq_pos_of_pos (Real.log_pos (by linarith))))
        (by rw [mul_comm (2 + _)]; exact mul_le_mul_of_nonneg_left hsq_le hu0.le)
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2)]
    exact (integrableOn_cdfW_inv_Ioc finMeanDensity 2).union hIoi2

/-! ### 3. Lemma 2(B): Regular Variation of `B(t)` and `A(t)` -/

/-- Lemma 2(B), first part: if `cdfW gW` is regularly varying of index `β > 0` at `0⁺`, then
`scaleB gW` is regularly varying of index `β⁻¹` at `+∞`. -/
theorem isRegularlyVarying_scaleB {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1)
    {β : ℝ} (hβ0 : 0 < β) (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) β) :
    Asymptotics.IsRegularlyVarying (scaleB gW) β⁻¹ := by
  have hinv : Asymptotics.IsAsymptoticInverseAtZero (cdfW gW) (invCdfW gW) := by
    refine ⟨tendsto_invCdfW_nhdsGT_zero hgW hint h1, Filter.EventuallyEq.isEquivalent ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
    exact cdfW_invCdfW hgW hint h1 hy.1.le hy.2
  have h_inv_rv := hrv.isRegularlyVaryingAtZero_of_comp_isEquivalent_id
    (measurable_cdfW gW) hβ0 hinv
  rw [show scaleB gW = fun t ↦ (invCdfW gW t⁻¹)⁻¹ from funext (scaleB_def gW)]
  simpa only [neg_neg, one_div] using
    (Asymptotics.isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp h_inv_rv).inv

/-- Lemma 2(B), second part: if `cdfW gW` is regularly varying of index `1` at `0⁺`, then
`scaleA gW` is regularly varying of index `1` at `+∞`. -/
theorem isRegularlyVarying_scaleA_of_beta_one {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) 1) :
    Asymptotics.IsRegularlyVarying (scaleA gW) 1 := by
  have hB : Asymptotics.IsRegularlyVarying (scaleB gW) 1 := by
    simpa only [inv_one] using isRegularlyVarying_scaleB hgW hint h1 one_pos hrv
  have hK := isSlowlyVarying_truncIntegralW hgW hint h1 hrv
  have hK_meas : Measurable (truncIntegralW gW) := (mono_truncIntegralW gW).measurable
  have hKB := isSlowlyVarying_comp_isRegularlyVarying hK hK_meas hB
    (tendsto_scaleB_atTop hgW hint h1)
  rw [show scaleA gW = fun t ↦ t * truncIntegralW gW (scaleB gW t) from funext (scaleA_def gW)]
  exact (hKB.rpow_mul 1).congr (Eventually.of_forall fun x ↦ by simp only [Real.rpow_one])

/-! ### 4. Lemma 2(C): Divergence of `A(t) / B(t)` for `β = 1` -/

/-- Auxiliary Karamata ratio limit for `β = 1`: `t * cdfW gW t⁻¹ / truncIntegralW gW t → 0`
as `t → ∞`, covering both divergent and bounded `truncIntegralW gW`. -/
theorem tendsto_id_mul_cdfW_inv_div_truncIntegralW_nhds_zero {gW : ℝ → ℝ}
    (hgW : ∀ w > 0, 0 < gW w) (hint : IntegrableOn gW (Ioi 0) volume)
    (h1 : ∫ w in Ioi 0, gW w = 1) (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) 1) :
    Tendsto (fun t ↦ t * cdfW gW t⁻¹ / truncIntegralW gW t) atTop (𝓝 0) := by
  have hgW0 : ∀ w > 0, 0 ≤ gW w := fun w hw ↦ (hgW w hw).le
  let L : ℝ → ℝ := fun u ↦ u * cdfW gW u⁻¹
  have hL : Asymptotics.IsSlowlyVarying L := isSlowlyVarying_id_mul_cdfW_inv hrv
  have hL_meas : Measurable L := measurable_id.mul ((measurable_cdfW gW).comp measurable_inv)
  rcases monotone_tendsto_atTop_or_nhds (mono_truncIntegralW gW) with
    hdiv | ⟨c, _, hc_tend, _⟩
  · obtain ⟨hloc, hdiv_int⟩ := truncIntegralW_locallyIntegrable_and_tendsto hgW0 hint h1 hdiv
    refine squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun x hx ↦
      div_nonneg (mul_nonneg (zero_lt_one.trans_le hx).le (cdfW_nonneg gW _))
        (truncIntegralW_nonneg gW _)) ?_
      (hL.tendsto_div_integral_div hL_meas one_pos hloc hdiv_int)
    filter_upwards [eventually_ge_atTop (1 : ℝ), hdiv_int.eventually_gt_atTop 0] with x hx hIx
    have hK_eq : truncIntegralW gW x = truncIntegralW gW 1 + ∫ t in (1 : ℝ)..x, L t / t := by
      rw [truncIntegralW_split_one hx, intervalIntegral_id_mul_cdfW_inv_div_eq hx]
    have hLx_nn : 0 ≤ L x := mul_nonneg (zero_lt_one.trans_le hx).le (cdfW_nonneg gW _)
    exact div_le_div_of_nonneg_left hLx_nn hIx (by linarith [truncIntegralW_nonneg gW 1, hK_eq])
  · have h_num : Tendsto (fun t ↦ t * cdfW gW t⁻¹) atTop (𝓝 0) := by
      have h_diff : Tendsto (fun t ↦ 2 * (truncIntegralW gW t - truncIntegralW gW (t / 2)))
          atTop (𝓝 0) := by
        have h_half : Tendsto (fun t : ℝ ↦ truncIntegralW gW (t / 2)) atTop (𝓝 c) :=
          (hc_tend.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).congr
            fun t ↦ by dsimp only [Function.comp_apply, id_eq]; ring_nf
        simpa using (hc_tend.sub h_half).const_mul 2
      refine squeeze_zero' (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦
        mul_nonneg ht.le (cdfW_nonneg gW _)) ?_ h_diff
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hdisj : Disjoint (Ioc 0 (t / 2)) (Ioc (t / 2) t) :=
        disjoint_left.mpr fun _ h1' h2' ↦ not_le_of_gt h2'.1 h1'.2
      have hsub : truncIntegralW gW t - truncIntegralW gW (t / 2) =
          ∫ u in Ioc (t / 2) t, cdfW gW u⁻¹ := by
        rw [truncIntegralW_def, truncIntegralW_def,
          ← Ioc_union_Ioc_eq_Ioc (half_pos ht).le (half_le_self ht.le),
          setIntegral_union hdisj measurableSet_Ioc (integrableOn_cdfW_inv_Ioc gW (t / 2))
            ((integrableOn_cdfW_inv_Ioc gW t).mono_set (Ioc_subset_Ioc_left (half_pos ht).le))]
        ring
      have hint_sub : IntegrableOn (fun u ↦ cdfW gW u⁻¹) (Ioc (t / 2) t) volume :=
        (integrableOn_cdfW_inv_Ioc gW t).mono_set (Ioc_subset_Ioc_left (half_pos ht).le)
      have hconst : (t / 2) * cdfW gW t⁻¹ = ∫ _ in Ioc (t / 2) t, cdfW gW t⁻¹ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)]; ring_nf
      have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hint_sub measurableSet_Ioc fun u hu ↦ cdfW_mono gW
          ((inv_le_inv₀ ht ((half_pos ht).trans hu.1)).mpr hu.2)
      linarith
    have hK1 : 0 < truncIntegralW gW 1 := truncIntegralW_pos hgW hint h1 one_pos
    refine squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun t ht ↦
      div_nonneg (mul_nonneg (zero_lt_one.trans_le ht).le (cdfW_nonneg gW _))
        (truncIntegralW_nonneg gW _)) ?_ (by simpa using h_num.div_const (truncIntegralW gW 1))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact div_le_div_of_nonneg_left (mul_nonneg (zero_lt_one.trans_le ht).le (cdfW_nonneg gW _))
      hK1 (mono_truncIntegralW gW ht)

/-- Lemma 2(C): when `β = 1`, `A(t) / B(t) → ∞` as `t → ∞`. -/
theorem tendsto_scaleA_div_scaleB_atTop {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) 1) :
    Tendsto (fun t ↦ scaleA gW t / scaleB gW t) atTop atTop := by
  have hB_top := tendsto_scaleB_atTop hgW hint h1
  have hratio : Tendsto (fun t ↦ scaleB gW t * cdfW gW (scaleB gW t)⁻¹ /
      truncIntegralW gW (scaleB gW t)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨
      (tendsto_id_mul_cdfW_inv_div_truncIntegralW_nhds_zero hgW hint h1 hrv).comp hB_top, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have hBp := scaleB_pos hgW hint h1 ht
    have hGp : 0 < cdfW gW (scaleB gW t)⁻¹ := by
      rw [cdfW_inv_scaleB hgW hint h1 ht]; exact inv_pos.mpr (zero_lt_one.trans ht)
    exact div_pos (mul_pos hBp hGp) (truncIntegralW_pos hgW hint h1 hBp)
  refine (tendsto_inv_nhdsGT_zero.comp hratio).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hBp := scaleB_pos hgW hint h1 ht
  have hKp := truncIntegralW_pos hgW hint h1 hBp
  have hcdf := cdfW_inv_scaleB hgW hint h1 ht
  dsimp only [Function.comp_apply]
  rw [inv_div, scaleA_def, hcdf]
  field_simp [(zero_lt_one.trans ht).ne', hBp.ne', hKp.ne']

/-! ### 5. Equation `(13)` (`eq:main-A`): Stable Subordinator Limit for `0 < β < 1` -/

private lemma one_sub_expectation_exp_neg_mul_inv_W {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} {gW : ℝ → ℝ}
    (hpos : ∀ ω, 0 < W ω) (hmW : Measurable W)
    (hW : HasLaw W (volume.withDensity (fun w ↦ if 0 < w then ENNReal.ofReal (gW w) else 0)) P)
    {c : ℝ} (hc : 0 < c) :
    1 - ∫ ω, Real.exp (-(c * (W ω)⁻¹)) ∂P =
      ∫ y in Ioi (0 : ℝ), Real.exp (-y) * cdfW gW (c / y) := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let f : Ω × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (if p.2 ≤ (W p.1)⁻¹ then c * Real.exp (-(c * p.2)) else 0)
  have hm_f : Measurable f :=
    (Measurable.ite (measurableSet_le measurable_snd (hmW.comp measurable_fst).inv)
      (measurable_const.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd).neg))
      measurable_const).ennreal_ofReal
  have hton : ∫⁻ ω, (∫⁻ u, f (ω, u) ∂ν) ∂P = ∫⁻ u, (∫⁻ ω, f (ω, u) ∂P) ∂ν := by
    rw [← lintegral_prod _ hm_f.aemeasurable, lintegral_prod_symm' _ hm_f]
  have hlhs_inner : ∀ ω, ∫⁻ u, f (ω, u) ∂ν =
      ENNReal.ofReal (1 - Real.exp (-(c * (W ω)⁻¹))) := fun ω ↦ by
    have hwinv : 0 < (W ω)⁻¹ := inv_pos.mpr (hpos ω)
    have heq : ∫⁻ u, f (ω, u) ∂ν =
        ∫⁻ u in Ioc 0 (W ω)⁻¹, ENNReal.ofReal (c * Real.exp (-(c * u))) := by
      dsimp only [ν, f]
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu0 : 0 < u <;> by_cases hule : u ≤ (W ω)⁻¹ <;> simp [hu0, hule, Ioi, Ioc]
    have hint_u : IntegrableOn (fun u ↦ c * Real.exp (-(c * u))) (Ioc 0 (W ω)⁻¹) volume :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
    have hderiv : ∀ u ∈ uIcc 0 (W ω)⁻¹,
        HasDerivAt (fun t ↦ -Real.exp (-(c * t))) (c * Real.exp (-(c * u))) u := fun u _ ↦ by
      refine (((hasDerivAt_id u).const_mul c).neg.exp.neg).congr_deriv ?_
      dsimp only [Pi.neg_apply, id_eq]; ring
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint_u
      (ae_of_all _ fun u ↦ mul_nonneg hc.le (Real.exp_pos _).le),
      ← intervalIntegral.integral_of_le hwinv.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
        hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, neg_zero, Real.exp_zero]; congr 1; ring
  have hint_exp : Integrable (fun ω ↦ Real.exp (-(c * (W ω)⁻¹))) P := by
    refine Integrable.of_bound (Real.continuous_exp.measurable.comp
      (measurable_const.mul hmW.inv).neg).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hc.le (inv_pos.mpr (hpos ω)).le)
  have hint_1sub : Integrable (fun ω ↦ 1 - Real.exp (-(c * (W ω)⁻¹))) P :=
    (integrable_const 1).sub hint_exp
  have hlhs : ∫⁻ ω, (∫⁻ u, f (ω, u) ∂ν) ∂P =
      ENNReal.ofReal (1 - ∫ ω, Real.exp (-(c * (W ω)⁻¹)) ∂P) := by
    simp_rw [hlhs_inner]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_1sub (ae_of_all _ fun ω ↦ by
      dsimp only [Pi.zero_apply]
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hc.le (inv_pos.mpr (hpos ω)).le)))),
      integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  have hrhs_inner : ∀ u ∈ Ioi (0 : ℝ), ∫⁻ ω, f (ω, u) ∂P =
      ENNReal.ofReal (c * Real.exp (-(c * u)) * cdfW gW u⁻¹) := fun u hu ↦ by
    have hms : MeasurableSet {ω | u ≤ (W ω)⁻¹} := measurableSet_le measurable_const hmW.inv
    have heq : ∫⁻ ω, f (ω, u) ∂P =
        ∫⁻ _ in {ω | u ≤ (W ω)⁻¹}, ENNReal.ofReal (c * Real.exp (-(c * u))) ∂P := by
      rw [← lintegral_indicator hms]; refine lintegral_congr fun ω ↦ ?_
      dsimp only [f]
      by_cases hmem : u ≤ (W ω)⁻¹ <;> simp [hmem, indicator_of_mem, indicator_of_notMem]
    rw [heq, setLIntegral_const, ← ENNReal.ofReal_toReal (measure_ne_top P _),
      ← ENNReal.ofReal_mul (mul_nonneg hc.le (Real.exp_pos _).le),
      ← Measure.real, ← cdfW_inv_eq_measureReal hpos (weightMeasure_def gW ▸ hW) hu]
  rw [hlhs, setLIntegral_congr_fun measurableSet_Ioi hrhs_inner] at hton
  have hint_g : IntegrableOn (fun u ↦ c * Real.exp (-(c * u)) * cdfW gW u⁻¹) (Ioi 0) volume := by
    refine ⟨((measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id).neg)).mul
      ((measurable_cdfW gW).comp measurable_inv)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show ∫⁻ u in Ioi 0, ‖c * Real.exp (-(c * u)) * cdfW gW u⁻¹‖ₑ =
      ∫⁻ u in Ioi 0, ENNReal.ofReal (c * Real.exp (-(c * u)) * cdfW gW u⁻¹) from
        setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ Real.eNorm_eq_ofReal
          (mul_nonneg (mul_nonneg hc.le (Real.exp_pos _).le) (cdfW_nonneg gW _)), ← hton]
    exact ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g (ae_restrict_of_forall_mem measurableSet_Ioi
    fun u _ ↦ mul_nonneg (mul_nonneg hc.le (Real.exp_pos _).le) (cdfW_nonneg gW _))] at hton
  have hreal := congrArg ENNReal.toReal hton
  have h1_nn : 0 ≤ 1 - ∫ ω, Real.exp (-(c * (W ω)⁻¹)) ∂P := by
    have := integral_nonneg_of_ae (ae_of_all P fun ω ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hc.le (inv_pos.mpr (hpos ω)).le))))
    rwa [integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ, smul_eq_mul,
      one_mul] at this
  rw [ENNReal.toReal_ofReal h1_nn, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
    fun u _ ↦ mul_nonneg (mul_nonneg hc.le (Real.exp_pos _).le) (cdfW_nonneg gW _))] at hreal
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun y ↦ Real.exp (-y) * cdfW gW (c / y)) 0 hc
  rw [mul_zero, ← integral_smul] at hcomp
  rw [hreal, ← hcomp]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  simp only [smul_eq_mul, mem_Ioi] at hu ⊢
  rw [show c / (c * u) = u⁻¹ by field_simp [hc.ne', hu.ne'], mul_assoc]

private lemma tendsto_mul_one_sub_exp_neg_inv_W {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} {gW : ℝ → ℝ}
    (hpos : ∀ ω, 0 < W ω) (hmW : Measurable W)
    (hW : HasLaw W (volume.withDensity (fun w ↦ if 0 < w then ENNReal.ofReal (gW w) else 0)) P)
    (hgW : ∀ w > 0, 0 < gW w) (hint : IntegrableOn gW (Ioi 0) volume)
    (h1 : ∫ w in Ioi 0, gW w = 1) {β lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) β) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - ∫ ω, Real.exp (-((lam / scaleB gW n) * (W ω)⁻¹)) ∂P))
      atTop (𝓝 (Real.Gamma (1 - β) * lam ^ β)) := by
  have hgW0 : ∀ w > 0, 0 ≤ gW w := fun w hw ↦ (hgW w hw).le
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun n y ↦
    Real.exp (-y) * (cdfW gW ((lam / y) * (scaleB gW n)⁻¹) / cdfW gW (scaleB gW n)⁻¹)
  let δ : ℝ := min (β / 2) ((1 - β) / 2)
  have hδ : 0 < δ := lt_min (half_pos hβ0) (half_pos (sub_pos.mpr hβ1))
  have hβ_add_lt : β + δ < 1 := by linarith [min_le_right (β / 2) ((1 - β) / 2)]
  obtain ⟨A, hA, x₀, hx₀, _, hpot⟩ := (hrv.hasPotterBoundAtZero (measurable_cdfW gW)) δ hδ
  have hGx₀_pos : 0 < cdfW gW x₀ := by
    have := cdfW_strictMonoOn hgW hint h1 le_rfl hx₀.le hx₀; rwa [cdfW_zero hgW0 hint h1] at this
  let C : ℝ := A / cdfW gW x₀
  have hC_ge_A : A ≤ C := le_div_self hA.le hGx₀_pos (cdfW_le_one gW x₀)
  let bound : ℝ → ℝ := fun y ↦
    C * lam ^ (β + δ) * (Real.exp (-y) * y ^ (1 - (β + δ) - 1)) +
      C * lam ^ (β - δ) * (Real.exp (-y) * y ^ (1 - (β - δ) - 1))
  have hF_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) μ₀ :=
    Eventually.of_forall fun n ↦ ((Real.continuous_exp.measurable.comp measurable_neg).mul
      (((measurable_cdfW gW).comp ((measurable_const.div measurable_id).mul
        measurable_const)).div_const _)).aestronglyMeasurable
  have hB_top := tendsto_scaleB_atTop hgW hint h1
  have hF_le : ∀ᶠ n in atTop, ∀ᵐ y ∂μ₀, ‖F n y‖ ≤ bound y := by
    filter_upwards [eventually_ge_atTop 2,
      (hB_top.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop x₀⁻¹] with n hn hBx
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le one_lt_two hn)
    have hBn_pos : 0 < scaleB gW n := scaleB_pos hgW hint h1 hn1
    have hx_pos : 0 < (scaleB gW n)⁻¹ := inv_pos.mpr hBn_pos
    dsimp only [Function.comp_apply] at hBx
    have hx_le : (scaleB gW n)⁻¹ ≤ x₀ := (inv_le_comm₀ hx₀ hBn_pos).mp hBx
    have hGx_pos : 0 < cdfW gW (scaleB gW n)⁻¹ := by
      rw [cdfW_inv_scaleB hgW hint h1 hn1]; exact inv_pos.mpr (zero_lt_one.trans hn1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (cdfW_nonneg gW _) hGx_pos.le))]
    let u : ℝ := (lam / y) * (scaleB gW n)⁻¹
    have hu_pos : 0 < u := mul_pos (div_pos hlam hy) hx_pos
    have hratio : cdfW gW u / cdfW gW (scaleB gW n)⁻¹ ≤
        C * ((lam / y) ^ (β + δ) + (lam / y) ^ (β - δ)) := by
      by_cases hu_le : u ≤ x₀
      · have hstep := hpot (scaleB gW n)⁻¹ ⟨hx_pos, hx_le⟩ u ⟨hu_pos, hu_le⟩
        rw [show u / (scaleB gW n)⁻¹ = lam / y by
          dsimp only [u]; rw [mul_div_cancel_right₀ _ hx_pos.ne']] at hstep
        have hmax : (lam / y) ^ β * max ((lam / y) ^ δ) ((lam / y) ^ (-δ)) ≤
            (lam / y) ^ (β + δ) + (lam / y) ^ (β - δ) := by
          have h_mul := mul_le_mul_of_nonneg_left
            (max_le (le_add_of_nonneg_right (Real.rpow_nonneg (div_pos hlam hy).le (-δ)))
              (le_add_of_nonneg_left (Real.rpow_nonneg (div_pos hlam hy).le δ)))
            (Real.rpow_nonneg (div_pos hlam hy).le β)
          rw [mul_add, ← Real.rpow_add (div_pos hlam hy),
            ← Real.rpow_add (div_pos hlam hy), ← sub_eq_add_neg] at h_mul
          exact h_mul
        calc cdfW gW u / cdfW gW (scaleB gW n)⁻¹
            ≤ A * ((lam / y) ^ β * max ((lam / y) ^ δ) ((lam / y) ^ (-δ))) := by
              simpa only [mul_assoc] using hstep
          _ ≤ C * ((lam / y) ^ (β + δ) + (lam / y) ^ (β - δ)) :=
              mul_le_mul hC_ge_A hmax (mul_nonneg (Real.rpow_nonneg (div_pos hlam hy).le _)
                (le_trans (Real.rpow_nonneg (div_pos hlam hy).le _) (le_max_left _ _)))
                (div_pos hA hGx₀_pos).le
      · have hux₀ : x₀ < u := not_le.mp hu_le
        have hstep := hpot (scaleB gW n)⁻¹ ⟨hx_pos, hx_le⟩ x₀ ⟨hx₀, le_rfl⟩
        rw [Asymptotics.max_rpow_eq_of_one_le ((one_le_div hx_pos).mpr hx_le) hδ, mul_assoc,
          ← Real.rpow_add (div_pos hx₀ hx_pos)] at hstep
        have h_pow_le : (x₀ / (scaleB gW n)⁻¹) ^ (β + δ) ≤ (lam / y) ^ (β + δ) :=
          Real.rpow_le_rpow (div_pos hx₀ hx_pos).le
            (by rw [div_le_iff₀ hx_pos]; dsimp only [u] at hux₀; linarith) (add_pos hβ0 hδ).le
        have hinv_bd : (cdfW gW (scaleB gW n)⁻¹)⁻¹ ≤ C * (lam / y) ^ (β + δ) := by
          have hmul := div_le_div_of_nonneg_right hstep hGx₀_pos.le
          rw [div_div, mul_comm (cdfW gW (scaleB gW n)⁻¹), ← div_div, div_self hGx₀_pos.ne',
            one_div] at hmul
          exact hmul.trans ((by dsimp only [C]; ring :
            A * (x₀ / (scaleB gW n)⁻¹) ^ (β + δ) / cdfW gW x₀ =
              C * (x₀ / (scaleB gW n)⁻¹) ^ (β + δ)).le.trans
            (mul_le_mul_of_nonneg_left h_pow_le (div_pos hA hGx₀_pos).le))
        calc cdfW gW u / cdfW gW (scaleB gW n)⁻¹
            ≤ 1 / cdfW gW (scaleB gW n)⁻¹ :=
              div_le_div_of_nonneg_right (cdfW_le_one gW u) hGx_pos.le
          _ ≤ C * (lam / y) ^ (β + δ) := by rwa [one_div]
          _ ≤ C * ((lam / y) ^ (β + δ) + (lam / y) ^ (β - δ)) := by
              rw [mul_add]; exact le_add_of_nonneg_right (mul_nonneg (div_pos hA hGx₀_pos).le
                (Real.rpow_nonneg (div_pos hlam hy).le _))
    have hpow_eq : ∀ p : ℝ, (lam / y) ^ p = lam ^ p * y ^ (1 - p - 1) := fun p ↦ by
      rw [Real.div_rpow hlam.le hy.le, div_eq_mul_inv, ← Real.rpow_neg hy.le]; congr 2; ring
    refine (mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le).trans_eq ?_
    dsimp only [bound]; rw [hpow_eq (β + δ), hpow_eq (β - δ)]; ring
  have h_bound_int : Integrable bound μ₀ :=
    ((Real.GammaIntegral_convergent (sub_pos.mpr hβ_add_lt)).const_mul _).add
      ((Real.GammaIntegral_convergent (by
        linarith [min_le_left (β / 2) ((1 - β) / 2)] : 0 < 1 - (β - δ))).const_mul _)
  have hF_lim : ∀ᵐ y ∂μ₀, Tendsto (fun n ↦ F n y) atTop
      (𝓝 (Real.exp (-y) * lam ^ β * y ^ (1 - β - 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hdiv_lim := (hrv.tendsto_div (div_pos hlam hy)).comp
      (tendsto_inv_atTop_nhdsGT_zero.comp (hB_top.comp tendsto_natCast_atTop_atTop))
    have heq_lim : Real.exp (-y) * (lam / y) ^ β = Real.exp (-y) * lam ^ β * y ^ (1 - β - 1) := by
      rw [Real.div_rpow hlam.le hy.le, div_eq_mul_inv, ← Real.rpow_neg hy.le, mul_assoc,
        show (-β : ℝ) = 1 - β - 1 by ring]
    rw [← heq_lim]; exact tendsto_const_nhds.mul hdiv_lim
  have h_dct := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_le
    h_bound_int hF_lim
  have h_eval : ∫ y, Real.exp (-y) * lam ^ β * y ^ (1 - β - 1) ∂μ₀ =
      Real.Gamma (1 - β) * lam ^ β := by
    change ∫ y in Ioi (0 : ℝ), Real.exp (-y) * lam ^ β * y ^ (1 - β - 1) = _
    rw [show ∫ y in Ioi (0 : ℝ), Real.exp (-y) * lam ^ β * y ^ (1 - β - 1) =
        lam ^ β * ∫ y in Ioi (0 : ℝ), Real.exp (-y) * y ^ ((1 - β) - 1) from by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring,
      ← Real.Gamma_eq_integral (sub_pos.mpr hβ1), mul_comm]
  rw [h_eval] at h_dct
  refine h_dct.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le one_lt_two hn)
  have hBn_pos : 0 < scaleB gW n := scaleB_pos hgW hint h1 hn1
  rw [one_sub_expectation_exp_neg_mul_inv_W hpos hmW hW (div_pos hlam hBn_pos),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  dsimp only [F]
  rw [cdfW_inv_scaleB hgW hint h1 hn1,
    show lam / scaleB gW n / y = lam / y * (scaleB gW n)⁻¹ by ring]
  field_simp [(zero_lt_one.trans hn1).ne']

/-- Equation `(13)` (`eq:main-A`): for `0 < β < 1` and `cdfW gW` regularly varying of index `β`
at `0⁺`, `S(n) / B(n) →^d U_β` (`stableSubLaw β`) as `n → ∞`. -/
theorem tendstoInDistribution_invWeightSum_div_scaleB {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ} {μ β : ℝ}
    (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW) (hiid : IsIidSample P X W Z μ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) β) :
    @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ Ω) _ _ _ _ _
      (fun n ω ↦ invWeightSum W n ω / scaleB gW n) atTop id (fun _ ↦ P)
      (fun _ ↦ inferInstance) (stableSubLaw β) (isProbabilityMeasure_stableSubLaw hβ0 hβ1) := by
  have : IsProbabilityMeasure (stableSubLaw β) := isProbabilityMeasure_stableSubLaw hβ0 hβ1
  let Y : ℕ → Ω → ℝ≥0 := fun n ω ↦ Real.toNNReal (invWeightSum W n ω / scaleB gW n)
  have hmY : ∀ n, Measurable (Y n) := fun n ↦
    ((measurable_invWeightSum hiid.measurable_W n).div_const _).real_toNNReal
  let μs : ℕ → Measure ℝ≥0 := fun n ↦ P.map (Y n)
  have hprob_μs : ∀ n, IsProbabilityMeasure (μs n) := fun n ↦
    (Measure.isProbabilityMeasure_map_iff (hmY n).aemeasurable).mpr inferInstance
  let ν : Measure ℝ≥0 := (stableSubLaw β).map Real.toNNReal
  have hprob_ν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr inferInstance
  have hY_coe : ∀ n ω, (Y n ω : ℝ) = invWeightSum W n ω / scaleB gW n := fun n ω ↦
    Real.coe_toNNReal _ (div_nonneg (invWeightSum_nonneg hiid.pos_W n ω)
      (scaleB_nonneg (fun _ hw ↦ (hbasic.pos_gW hw).le) hbasic.integrableOn_gW
        hbasic.integral_gW n))
  have hlap : ∀ k : ℕ, Tendsto (fun n ↦ TauCeti.laplaceTransform (μs n) (k : ℝ)) atTop
      (𝓝 (TauCeti.laplaceTransform ν (k : ℝ))) := fun k ↦ by
    rw [laplaceTransform_stableSubLaw hβ0 hβ1 (Nat.cast_nonneg k)]
    have heq_lap : ∀ n : ℕ, TauCeti.laplaceTransform (μs n) (k : ℝ) =
        ∫ ω, Real.exp (-((k : ℝ) * (invWeightSum W n ω / scaleB gW n))) ∂P := fun n ↦ by
      have hc : Continuous fun x : ℝ≥0 ↦ Real.exp (-((k : ℝ) * (x : ℝ))) :=
        Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe).neg
      rw [TauCeti.laplaceTransform_apply,
        integral_map (hmY n).aemeasurable hc.aestronglyMeasurable]
      simp_rw [hY_coe]
    simp_rw [heq_lap]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [Real.zero_rpow hβ0.ne']
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hev_prod : ∀ᶠ n in atTop,
          ∫ ω, Real.exp (-((k : ℝ) * (invWeightSum W n ω / scaleB gW n))) ∂P =
            (∫ ω, Real.exp (-(((k : ℝ) / scaleB gW n) * (W 0 ω)⁻¹)) ∂P) ^ n := by
        filter_upwards [eventually_ge_atTop 2] with n _
        let f_i : Fin n → Ω → ℝ := fun i ω ↦
          Real.exp (-(((k : ℝ) / scaleB gW n) * (W i.1 ω)⁻¹))
        have hf_eq : (fun ω ↦ Real.exp (-((k : ℝ) * (invWeightSum W n ω / scaleB gW n)))) =
            ∏ i : Fin n, f_i i := by
          ext ω
          rw [invWeightSum_def, Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib,
            Real.exp_sum, Fintype.prod_apply,
            ← Fin.prod_univ_eq_prod_range
              (fun i ↦ Real.exp (-((k : ℝ) * ((W i ω)⁻¹ / scaleB gW n)))) n]
          exact Finset.prod_congr rfl fun i _ ↦ by dsimp only [f_i]; congr 1; ring
        have hf_meas : ∀ i : Fin n, Measurable (f_i i) := fun i ↦
          Real.continuous_exp.measurable.comp
            (measurable_const.mul (hiid.measurable_W i.1).inv).neg
        have hf_ind : iIndepFun f_i P :=
          (hiid.iIndepFun_W.precomp Fin.val_injective).comp
            (fun _ w ↦ Real.exp (-(((k : ℝ) / scaleB gW n) * w⁻¹)))
            (fun _ ↦ Real.continuous_exp.measurable.comp
              (measurable_const.mul measurable_inv).neg)
        rw [hf_eq]
        change P[∏ i : Fin n, f_i i] = _
        rw [hf_ind.integral_prod_eq_prod_integral fun i ↦ (hf_meas i).aestronglyMeasurable]
        have h_ident : ∀ i : Fin n, P[f_i i] =
            ∫ ω, Real.exp (-(((k : ℝ) / scaleB gW n) * (W 0 ω)⁻¹)) ∂P := fun i ↦
          ((hiid.identDistrib_W i.1).comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_inv).neg)).integral_eq
        simp_rw [h_ident, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h_exp_lim := tendsto_mul_one_sub_exp_neg_inv_W hbasic.pos_W hbasic.measurable_W
        hbasic.hasLaw_W (fun _ hw ↦ hbasic.pos_gW hw) hbasic.integrableOn_gW hbasic.integral_gW
        hβ0 hβ1 hk_pos hrv
      have h_pow_lim := Real.tendsto_one_add_pow_exp_of_tendsto (g := fun n : ℕ ↦
        -(1 - ∫ ω, Real.exp (-(((k : ℝ) / scaleB gW n) * (W 0 ω)⁻¹)) ∂P))
        (h_exp_lim.neg.congr fun n ↦ (mul_neg (n : ℝ) _).symm)
      refine h_pow_lim.congr' ?_
      filter_upwards [hev_prod] with n hpn
      rw [hpn]; ring_nf
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ ((measurable_invWeightSum hiid.measurable_W n).div_const _).aemeasurable)
    aemeasurable_id).mpr fun f ↦ ?_
  have h_tau := TauCeti.tendsto_integral_of_tendsto_laplaceTransform_natCast (μ := ν) (μs := μs)
    hlap (f.continuous.comp NNReal.continuous_coe) ⟨‖f‖, fun x ↦ f.norm_coe_le_norm (x : ℝ)⟩
  have h_lhs : ∀ n : ℕ, ∫ x : ℝ≥0, (⇑f ∘ NNReal.toReal) x ∂(μs n) =
      ∫ ω, f (invWeightSum W n ω / scaleB gW n) ∂P := fun n ↦ by
    rw [integral_map (hmY n).aemeasurable
      (f.continuous.comp NNReal.continuous_coe).aestronglyMeasurable]
    simp_rw [Function.comp_apply, hY_coe]
  have h_rhs : ∫ x : ℝ≥0, (⇑f ∘ NNReal.toReal) x ∂ν =
      ∫ s : ℝ, f (id s) ∂(stableSubLaw β) := by
    rw [integral_map measurable_real_toNNReal.aemeasurable
      (f.continuous.comp NNReal.continuous_coe).aestronglyMeasurable]
    refine integral_congr_ae ?_
    have hnn : ∀ᵐ s ∂(stableSubLaw β), 0 ≤ s := by
      rw [ae_iff]; convert stableSubLaw_Iio_zero hβ0 hβ1 using 2; ext s; simp
    filter_upwards [hnn] with s hs
    simp [Real.coe_toNNReal s hs]
  simpa only [h_lhs, h_rhs] using h_tau

/-! ### 6. Equation `(14)` (`eq:main-B`): Law of Large Numbers for `β = 1` -/

private lemma expectation_min_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} {gW : ℝ → ℝ}
    (hpos : ∀ ω, 0 < W ω) (hmW : Measurable W)
    (hW : HasLaw W (volume.withDensity (fun w ↦ if 0 < w then ENNReal.ofReal (gW w) else 0)) P)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ ω, (min (W ω)⁻¹ T) ^ 2 ∂P = 2 * ∫ u in Ioc 0 T, u * cdfW gW u⁻¹ := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  let f : Ω × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (if p.2 ≤ (W p.1)⁻¹ then 2 * p.2 else 0)
  have hm_f : Measurable f :=
    (Measurable.ite (measurableSet_le measurable_snd (hmW.comp measurable_fst).inv)
      (measurable_const.mul measurable_snd) measurable_const).ennreal_ofReal
  have hton : ∫⁻ ω, (∫⁻ u, f (ω, u) ∂ν) ∂P = ∫⁻ u, (∫⁻ ω, f (ω, u) ∂P) ∂ν := by
    rw [← lintegral_prod _ hm_f.aemeasurable, lintegral_prod_symm' _ hm_f]
  have hlhs_inner : ∀ ω, ∫⁻ u, f (ω, u) ∂ν = ENNReal.ofReal ((min (W ω)⁻¹ T) ^ 2) := fun ω ↦ by
    let m : ℝ := min (W ω)⁻¹ T
    have hm_nn : 0 ≤ m := le_min (inv_pos.mpr (hpos ω)).le hT
    have heq : ∫⁻ u, f (ω, u) ∂ν = ∫⁻ u in Ioc 0 m, ENNReal.ofReal (2 * u) := by
      dsimp only [ν, f]
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu0 : 0 < u <;> by_cases hule : u ≤ (W ω)⁻¹ <;> by_cases huT : u ≤ T <;>
        simp [m, hu0, hule, huT, le_min_iff]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal
      ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ mul_nonneg two_pos.le hu.1.le),
      ← intervalIntegral.integral_of_le hm_nn,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ by simpa using hasDerivAt_pow 2 u)
        (Continuous.intervalIntegrable (by fun_prop) 0 m)]
    congr 1; ring
  have hint_sq : Integrable (fun ω ↦ (min (W ω)⁻¹ T) ^ 2) P := by
    refine Integrable.of_bound ((hmW.inv.min measurable_const).pow_const 2).aestronglyMeasurable
      (T ^ 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_min (inv_pos.mpr (hpos ω)).le hT) (min_le_right _ _) 2
  have hlhs : ∫⁻ ω, (∫⁻ u, f (ω, u) ∂ν) ∂P =
      ENNReal.ofReal (∫ ω, (min (W ω)⁻¹ T) ^ 2 ∂P) := by
    simp_rw [hlhs_inner]
    exact (ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have hrhs_inner : ∀ u ∈ Ioc (0 : ℝ) T, ∫⁻ ω, f (ω, u) ∂P =
      ENNReal.ofReal (2 * (u * cdfW gW u⁻¹)) := fun u hu ↦ by
    have hms : MeasurableSet {ω | u ≤ (W ω)⁻¹} := measurableSet_le measurable_const hmW.inv
    have heq : ∫⁻ ω, f (ω, u) ∂P =
        ∫⁻ _ in {ω | u ≤ (W ω)⁻¹}, ENNReal.ofReal (2 * u) ∂P := by
      rw [← lintegral_indicator hms]; refine lintegral_congr fun ω ↦ ?_
      dsimp only [f]
      by_cases hmem : u ≤ (W ω)⁻¹ <;> simp [hmem, indicator_of_mem, indicator_of_notMem]
    rw [heq, setLIntegral_const, ← ENNReal.ofReal_toReal (measure_ne_top P _),
      ← ENNReal.ofReal_mul (mul_nonneg two_pos.le hu.1.le), ← Measure.real,
      ← cdfW_inv_eq_measureReal hpos (weightMeasure_def gW ▸ hW) hu.1, mul_assoc]
  have hint_rhs : IntegrableOn (fun u ↦ 2 * (u * cdfW gW u⁻¹)) (Ioc 0 T) volume := by
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 2 * T))
      (measurable_const.mul (measurable_id.mul
        ((measurable_cdfW gW).comp measurable_inv))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg two_pos.le (mul_nonneg hu.1.le (cdfW_nonneg gW _)))]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul hu.2 (cdfW_le_one gW u⁻¹)
      (cdfW_nonneg gW _) hT).trans_eq (mul_one T)) two_pos.le
  rw [hlhs, setLIntegral_congr_fun measurableSet_Ioc hrhs_inner,
    ← ofReal_integral_eq_lintegral_ofReal hint_rhs (ae_restrict_of_forall_mem measurableSet_Ioc
      fun u hu ↦ mul_nonneg two_pos.le (mul_nonneg hu.1.le (cdfW_nonneg gW _)))] at hton
  have hreal := congrArg ENNReal.toReal hton
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun u hu ↦
      mul_nonneg two_pos.le (mul_nonneg hu.1.le (cdfW_nonneg gW _))),
    integral_const_mul] at hreal

private lemma eventually_expectation_min_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} {gW : ℝ → ℝ}
    (hpos : ∀ ω, 0 < W ω) (hmW : Measurable W)
    (hW : HasLaw W (volume.withDensity (fun w ↦ if 0 < w then ENNReal.ofReal (gW w) else 0)) P)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) 1) :
    ∀ᶠ T in atTop, ∫ ω, (min (W ω)⁻¹ T) ^ 2 ∂P ≤ 4 * T ^ 2 * cdfW gW T⁻¹ := by
  let L : ℝ → ℝ := fun u ↦ u * cdfW gW u⁻¹
  have hL := isSlowlyVarying_id_mul_cdfW_inv hrv
  have hL_meas : Measurable L := measurable_id.mul ((measurable_cdfW gW).comp measurable_inv)
  obtain ⟨T₀, hT₀, _, hequiv⟩ :=
    hL.exists_isEquivalent_integral_rpow_mul hL_meas (α := 0) (by norm_num : (-1 : ℝ) < 0)
  have hL_int : IntegrableOn L (Ioc 0 T₀) volume := by
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := T₀))
      hL_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg hu.1.le (cdfW_nonneg gW _))]
    exact (mul_le_mul hu.2 (cdfW_le_one gW u⁻¹) (cdfW_nonneg gW _) hT₀.le).trans_eq
      (mul_one T₀)
  have h_top : Tendsto (fun T ↦ T * L T) atTop atTop := by
    simpa only [Real.rpow_one] using hL.tendsto_rpow_mul_atTop hL_meas (ε := 1) one_pos
  have h_diff : (fun T ↦ ∫ u in Ioc 0 T, L u) =ᶠ[atTop]
      (fun T ↦ (∫ u in Ioc 0 T₀, L u) + ∫ u in T₀..T, u ^ (0 : ℝ) * L u) := by
    filter_upwards [eventually_ge_atTop T₀] with T hT
    have hL_int2 : IntegrableOn L (Ioc T₀ T) volume := by
      refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := T))
        hL_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_of_nonneg (mul_nonneg (hT₀.le.trans hu.1.le) (cdfW_nonneg gW _))]
      exact (mul_le_mul hu.2 (cdfW_le_one gW u⁻¹) (cdfW_nonneg gW _)
        (hT₀.le.trans hT)).trans_eq (mul_one T)
    rw [← Ioc_union_Ioc_eq_Ioc hT₀.le hT, setIntegral_union
      (disjoint_left.mpr fun _ h1' h2' ↦ not_le_of_gt h2'.1 h1'.2 :
        Disjoint (Ioc 0 T₀) (Ioc T₀ T))
      measurableSet_Ioc hL_int hL_int2, ← intervalIntegral.integral_of_le hT]
    congr 1; exact intervalIntegral.integral_congr fun u _ ↦ by simp [L]
  have h_norm : Tendsto (fun T : ℝ ↦ ‖T ^ (0 + 1 : ℝ) * L T / (0 + 1)‖) atTop atTop := by
    simpa only [Function.comp_def, zero_add, Real.rpow_one, div_one] using
      tendsto_norm_atTop_atTop.comp h_top
  have hequiv_full : (fun T ↦ ∫ u in Ioc 0 T, L u) ~[atTop] (fun T ↦ T * L T) :=
    (h_diff.isEquivalent.trans
      ((Asymptotics.isLittleO_const_left.mpr (Or.inr h_norm)).add_isEquivalent hequiv)).trans
      (Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun T ↦ by simp))
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one (h_top.eventually_ne_atTop 0)).mp
    hequiv_full
  filter_upwards [eventually_gt_atTop (0 : ℝ), h_top.eventually_gt_atTop 0,
    hratio.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with T hT hTL hdiv
  rw [expectation_min_sq_eq hpos hmW hW hT.le]
  calc 2 * ∫ u in Ioc 0 T, u * cdfW gW u⁻¹
      ≤ 2 * (2 * (T * L T)) :=
        mul_le_mul_of_nonneg_left ((div_lt_iff₀ hTL).mp hdiv).le two_pos.le
    _ = 4 * T ^ 2 * cdfW gW T⁻¹ := by dsimp only [L]; ring

private lemma truncIntegralW_sub_scaleB_le {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1)
    {t T : ℝ} (ht : 1 < t) (hBT : scaleB gW t ≤ T) :
    truncIntegralW gW (scaleB gW t) ≤ truncIntegralW gW T ∧
      truncIntegralW gW T - truncIntegralW gW (scaleB gW t) ≤ T * t⁻¹ := by
  have hBp := scaleB_pos hgW hint h1 ht
  refine ⟨mono_truncIntegralW gW hBT, ?_⟩
  rw [truncIntegralW_def, truncIntegralW_def, ← Ioc_union_Ioc_eq_Ioc hBp.le hBT,
    setIntegral_union
      (disjoint_left.mpr fun _ h1' h2' ↦ not_le_of_gt h2'.1 h1'.2 :
        Disjoint (Ioc 0 (scaleB gW t)) (Ioc (scaleB gW t) T))
      measurableSet_Ioc (integrableOn_cdfW_inv_Ioc gW (scaleB gW t))
      ((integrableOn_cdfW_inv_Ioc gW T).mono_set (Ioc_subset_Ioc_left hBp.le)),
    add_sub_cancel_left]
  have hmono := setIntegral_mono_on
    ((integrableOn_cdfW_inv_Ioc gW T).mono_set (Ioc_subset_Ioc_left hBp.le))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
    fun u hu ↦ cdfW_mono gW ((inv_le_inv₀ (hBp.trans hu.1) hBp).mpr hu.1.le)
  rw [cdfW_inv_scaleB hgW hint h1 ht, setIntegral_const, smul_eq_mul, Measure.real,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hBT)] at hmono
  exact hmono.trans
    (mul_le_mul_of_nonneg_right (by linarith) (inv_pos.mpr (zero_lt_one.trans ht)).le)

/-- Equation `(14)` (`eq:main-B`), convergence in probability: when `cdfW gW` is regularly varying
of index `1` at `0⁺`, `S(n) / A(n) →^p 1` as `n → ∞`. -/
theorem tendstoInMeasure_invWeightSum_div_scaleA {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ} {μ : ℝ}
    (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW) (hiid : IsIidSample P X W Z μ)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) 1) :
    TendstoInMeasure P (fun n ω ↦ invWeightSum W n ω / scaleA gW n) atTop (fun _ ↦ (1 : ℝ)) := by
  have hgW : ∀ w > 0, 0 < gW w := fun _ hw ↦ hbasic.pos_gW hw
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  let δ : ℝ := min (ε / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  let T_seq : ℕ → ℝ := fun n ↦ δ * scaleA gW n
  have hT_top : Tendsto T_seq atTop atTop :=
    ((tendsto_scaleA_atTop hgW hbasic.integrableOn_gW hbasic.integral_gW).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hδ
  have hAB_top : Tendsto (fun n : ℕ ↦ scaleA gW n / scaleB gW n) atTop atTop :=
    (tendsto_scaleA_div_scaleB_atTop hgW hbasic.integrableOn_gW hbasic.integral_gW
      hrv).comp tendsto_natCast_atTop_atTop
  have h_nG_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) * cdfW gW (T_seq n)⁻¹) atTop (𝓝 0) := by
    have h_ratio := (tendsto_id_mul_cdfW_inv_div_truncIntegralW_nhds_zero hgW
      hbasic.integrableOn_gW hbasic.integral_gW hrv).comp hT_top
    refine squeeze_zero' (eventually_ge_atTop 2 |>.mono fun n _ ↦ mul_nonneg (Nat.cast_nonneg n)
      (cdfW_nonneg gW _)) ?_ (by simpa using h_ratio.const_mul ((1 + δ) / δ))
    filter_upwards [eventually_ge_atTop 2, hAB_top.eventually_ge_atTop δ⁻¹] with n hn hAB
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le one_lt_two hn)
    have hBp := scaleB_pos hgW hbasic.integrableOn_gW hbasic.integral_gW hn1
    have hBT : scaleB gW n ≤ T_seq n := by
      have h1' := mul_le_mul_of_nonneg_left ((le_div_iff₀ hBp).mp hAB) hδ.le
      rwa [mul_inv_cancel_left₀ hδ.ne'] at h1'
    obtain ⟨hK_le, hK_sub⟩ := truncIntegralW_sub_scaleB_le hgW hbasic.integrableOn_gW
      hbasic.integral_gW hn1 hBT
    have hKB_pos := truncIntegralW_pos hgW hbasic.integrableOn_gW hbasic.integral_gW hBp
    have hKT_pos := hKB_pos.trans_le hK_le
    have hKT_bd : truncIntegralW gW (T_seq n) ≤ (1 + δ) * truncIntegralW gW (scaleB gW n) := by
      have hAn : δ * scaleA gW n * (n : ℝ)⁻¹ = δ * truncIntegralW gW (scaleB gW n) := by
        rw [scaleA_def]; field_simp [(zero_lt_one.trans hn1).ne']
      dsimp only [T_seq] at hK_sub ⊢; linarith
    have hn_eq : (n : ℝ) = scaleA gW n / truncIntegralW gW (scaleB gW n) := by
      rw [scaleA_def, mul_div_cancel_right₀ _ hKB_pos.ne']
    have hinv_le : (truncIntegralW gW (scaleB gW n))⁻¹ ≤
        (1 + δ) * (truncIntegralW gW (T_seq n))⁻¹ := by
      rw [le_mul_inv_iff₀ hKT_pos, inv_mul_le_iff₀ hKB_pos, mul_comm]; exact hKT_bd
    rw [hn_eq, div_eq_mul_inv, mul_right_comm]
    refine (mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (scaleA_nonneg gW
      (Nat.cast_nonneg n)) (cdfW_nonneg gW _))).trans_eq ?_
    dsimp only [T_seq, Function.comp_apply]; field_simp [hδ.ne']
  let S' : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range n, min (W i ω)⁻¹ (T_seq n)
  let Z' : ℕ → Ω → ℝ := fun n ω ↦ S' n ω / scaleA gW n
  have h2mom := hT_top.eventually (eventually_expectation_min_sq_le hbasic.pos_W
    hbasic.measurable_W hbasic.hasLaw_W hrv)
  let err_bd : ℕ → ℝ := fun n ↦
    (4 * δ ^ 2 / (ε / 2) ^ 2 + 1) * ((n : ℝ) * cdfW gW (T_seq n)⁻¹)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [mul_zero] using h_nG_zero.const_mul (4 * δ ^ 2 / (ε / 2) ^ 2 + 1) :
      Tendsto err_bd atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop 2, hAB_top.eventually_ge_atTop δ⁻¹, h2mom] with
    n hn hAB hsq
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le one_lt_two hn)
  have hBp := scaleB_pos hgW hbasic.integrableOn_gW hbasic.integral_gW hn1
  have hAp := scaleA_pos hgW hbasic.integrableOn_gW hbasic.integral_gW hn1
  have hTp : 0 < T_seq n := mul_pos hδ hAp
  have hBT : scaleB gW n ≤ T_seq n := by
    have h1' := mul_le_mul_of_nonneg_left ((le_div_iff₀ hBp).mp hAB) hδ.le
    rwa [mul_inv_cancel_left₀ hδ.ne'] at h1'
  have hY_meas : ∀ i : ℕ, Measurable (fun ω ↦ min (W i ω)⁻¹ (T_seq n)) := fun i ↦
    (hiid.measurable_W i).inv.min measurable_const
  have hY_mem : ∀ i ∈ Finset.range n, MemLp (fun ω ↦ min (W i ω)⁻¹ (T_seq n)) 2 P := fun i _ ↦
    MemLp.of_bound (hY_meas i).aestronglyMeasurable (T_seq n) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (le_min (inv_pos.mpr (hiid.pos_W i ω)).le hTp.le)]
      exact min_le_right _ _)
  have hS'_eq : S' n = ∑ i ∈ Finset.range n, fun ω ↦ min (W i ω)⁻¹ (T_seq n) := by
    ext ω; simp [S']
  have hZ'_eq : Z' n = fun ω ↦ (scaleA gW n)⁻¹ * S' n ω := by
    ext ω; simp [Z', div_eq_mul_inv, mul_comm]
  have hZ'_mem : MemLp (Z' n) 2 P := by
    rw [show Z' n = (scaleA gW n)⁻¹ • S' n from hZ'_eq, hS'_eq]
    exact (memLp_finsetSum' (Finset.range n) hY_mem).const_smul _
  have h_mean_Z' : |∫ ω, Z' n ω ∂P - 1| ≤ ε / 4 := by
    have h_eq_mean : ∀ i : ℕ, ∫ ω, min (W i ω)⁻¹ (T_seq n) ∂P =
        truncIntegralW gW (T_seq n) := fun i ↦ by
      change ∫ ω, ((fun w : ℝ ↦ min w⁻¹ (T_seq n)) ∘ W i) ω ∂P = _
      rw [((hiid.identDistrib_W i).comp (measurable_inv.min measurable_const)).integral_eq]
      exact truncIntegralW_eq_expectation_min hbasic.pos_W hbasic.measurable_W
        (weightMeasure_def gW ▸ hbasic.hasLaw_W) hTp.le
    have hKBp := truncIntegralW_pos hgW hbasic.integrableOn_gW hbasic.integral_gW hBp
    have hZ'_mean : ∫ ω, Z' n ω ∂P =
        truncIntegralW gW (T_seq n) / truncIntegralW gW (scaleB gW n) := by
      dsimp only [Z', S']
      rw [integral_div, integral_finsetSum _ fun i hi ↦ (hY_mem i hi).integrable one_le_two]
      simp_rw [h_eq_mean, Finset.sum_const, Finset.card_range, nsmul_eq_mul, scaleA_def]
      field_simp [hKBp.ne', (zero_lt_one.trans hn1).ne']
    obtain ⟨hK_le, hK_sub⟩ := truncIntegralW_sub_scaleB_le hgW hbasic.integrableOn_gW
      hbasic.integral_gW hn1 hBT
    have h1_le : 1 ≤ ∫ ω, Z' n ω ∂P := by rw [hZ'_mean]; exact (one_le_div hKBp).mpr hK_le
    have h_le_1d : ∫ ω, Z' n ω ∂P ≤ 1 + δ := by
      rw [hZ'_mean, div_le_iff₀ hKBp, add_mul, one_mul]
      have hAn : T_seq n * (n : ℝ)⁻¹ = δ * truncIntegralW gW (scaleB gW n) := by
        dsimp only [T_seq]; rw [scaleA_def]; field_simp [(zero_lt_one.trans hn1).ne']
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr h1_le)]; linarith [min_le_left (ε / 4) (1 / 2 : ℝ)]
  have h_var_Z' : variance (Z' n) P ≤ 4 * δ ^ 2 * ((n : ℝ) * cdfW gW (T_seq n)⁻¹) := by
    rw [hZ'_eq, variance_const_mul]
    have hpair : Set.Pairwise (Finset.range n : Set ℕ) fun i j ↦
        (fun ω ↦ min (W i ω)⁻¹ (T_seq n)) ⟂ᵢ[P] (fun ω ↦ min (W j ω)⁻¹ (T_seq n)) :=
      fun i _ j _ hij ↦ (hiid.iIndepFun_W.indepFun hij).comp
        (measurable_inv.min measurable_const) (measurable_inv.min measurable_const)
    have h_vsum := IndepFun.variance_sum (s := Finset.range n) hY_mem hpair
    rw [← hS'_eq] at h_vsum; rw [h_vsum]
    have h_vi : ∀ i ∈ Finset.range n, variance (fun ω ↦ min (W i ω)⁻¹ (T_seq n)) P ≤
        4 * (T_seq n) ^ 2 * cdfW gW (T_seq n)⁻¹ := fun i _ ↦ by
      refine (variance_le_expectation_sq (hY_meas i).aestronglyMeasurable).trans ?_
      have hid := (hiid.identDistrib_W i).comp
        ((measurable_inv.min measurable_const).pow_const 2 :
          Measurable fun w : ℝ ↦ (min w⁻¹ (T_seq n)) ^ 2)
      change ∫ ω, ((fun x : ℝ ↦ min x⁻¹ (T_seq n) ^ 2) ∘ W i) ω ∂P ≤ _
      rw [hid.integral_eq]; exact hsq
    have h_sum_le : ∑ i ∈ Finset.range n, variance (fun ω ↦ min (W i ω)⁻¹ (T_seq n)) P ≤
        (n : ℝ) * (4 * (T_seq n) ^ 2 * cdfW gW (T_seq n)⁻¹) :=
      (Finset.sum_le_sum h_vi).trans_eq (by simp)
    refine (mul_le_mul_of_nonneg_left h_sum_le (sq_nonneg _)).trans_eq ?_
    dsimp only [T_seq]; field_simp [hAp.ne']
  let A_bad : Set Ω := {ω | ε ≤ dist (invWeightSum W n ω / scaleA gW n) 1}
  let A_cheb : Set Ω := {ω | ε / 2 ≤ |Z' n ω - ∫ ω', Z' n ω' ∂P|}
  let A_tail : Set Ω := ⋃ i ∈ Finset.range n, {ω | T_seq n < (W i ω)⁻¹}
  have h_sub : A_bad ⊆ A_cheb ∪ A_tail := fun ω hω ↦ by
    by_cases h_tail : ω ∈ A_tail
    · exact Or.inr h_tail
    · left
      have h_le : ∀ i ∈ Finset.range n, (W i ω)⁻¹ ≤ T_seq n := fun i hi ↦ by
        by_contra hgt; exact h_tail (mem_biUnion hi (not_le.mp hgt))
      have h_eq_S : invWeightSum W n ω = S' n ω := by
        rw [invWeightSum_def]
        exact Finset.sum_congr rfl fun i hi ↦ (min_eq_left (h_le i hi)).symm
      simp only [A_bad, A_cheb, mem_ofPred_eq] at hω ⊢
      rw [Real.dist_eq, h_eq_S] at hω
      change ε ≤ |Z' n ω - 1| at hω
      have := abs_sub_abs_le_abs_sub (Z' n ω - 1) (∫ ω', Z' n ω' ∂P - 1)
      rw [show (Z' n ω - 1) - (∫ ω', Z' n ω' ∂P - 1) = Z' n ω - ∫ ω', Z' n ω' ∂P by ring] at this
      linarith [this, h_mean_Z', hε]
  have h_cheb_le : P.real A_cheb ≤
      (4 * δ ^ 2 / (ε / 2) ^ 2) * ((n : ℝ) * cdfW gW (T_seq n)⁻¹) := by
    have h_real : P.real A_cheb ≤ variance (Z' n) P / (ε / 2) ^ 2 := by
      rw [Measure.real, ← ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (meas_ge_le_variance_div_sq hZ'_mem (half_pos hε))
    refine h_real.trans (by
      rw [div_eq_mul_inv, mul_comm (variance _ _)]
      exact (mul_le_mul_of_nonneg_left h_var_Z' (inv_nonneg.mpr (sq_nonneg _))).trans_eq
        (by ring))
  have h_tail_le : P.real A_tail ≤ (n : ℝ) * cdfW gW (T_seq n)⁻¹ := by
    have h_real : P.real A_tail ≤ ∑ i ∈ Finset.range n, P.real {ω | T_seq n < (W i ω)⁻¹} := by
      simp_rw [Measure.real]; rw [← ENNReal.toReal_sum (fun i _ ↦ measure_ne_top P _)]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top P _)
        (measure_biUnion_finset_le (μ := P) (Finset.range n) fun i ↦ {ω | T_seq n < (W i ω)⁻¹})
    have h_each : ∀ i : ℕ, P.real {ω | T_seq n < (W i ω)⁻¹} = cdfW gW (T_seq n)⁻¹ := fun i ↦ by
      have hm_set : MeasurableSet {w : ℝ | T_seq n < w⁻¹} :=
        measurableSet_lt measurable_const measurable_inv
      have h_eq_m : P {ω | T_seq n < (W i ω)⁻¹} = P {ω | T_seq n < (W 0 ω)⁻¹} := by
        change P (W i ⁻¹' {w : ℝ | T_seq n < w⁻¹}) = P (W 0 ⁻¹' {w : ℝ | T_seq n < w⁻¹})
        rw [← Measure.map_apply (hiid.measurable_W i) hm_set,
          ← Measure.map_apply (hiid.measurable_W 0) hm_set, (hiid.identDistrib_W i).map_eq]
      rw [Measure.real, h_eq_m, ← Measure.real,
        ← cdfW_inv_eq_measureReal_lt hbasic.pos_W (weightMeasure_def gW ▸ hbasic.hasLaw_W) hTp]
    simpa [h_each] using h_real
  exact ((measureReal_mono h_sub).trans (measureReal_union_le A_cheb A_tail)).trans
    (by dsimp only [err_bd]; linarith)

/-- Equation `(14)` (`eq:main-B`), convergence in distribution to `1` on `P`: when `cdfW gW` is
regularly varying of index `1` at `0⁺`, `S(n) / A(n) →^d 1` as `n → ∞`. -/
theorem tendstoInDistribution_invWeightSum_div_scaleA {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ} {μ : ℝ}
    (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW) (hiid : IsIidSample P X W Z μ)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) 1) :
    TendstoInDistribution (fun n ω ↦ invWeightSum W n ω / scaleA gW n) atTop
      (fun _ : Ω ↦ (1 : ℝ)) (fun _ ↦ P) P :=
  (tendstoInMeasure_invWeightSum_div_scaleA hbasic hiid hrv).tendstoInDistribution fun n ↦
    ((measurable_invWeightSum hiid.measurable_W n).div_const (scaleA gW n)).aemeasurable

/-- Equation `(14)` (`eq:main-B`), `Measure.dirac 1` target form: `S(n) / A(n) →^d dirac 1`. -/
theorem tendstoInDistribution_invWeightSum_div_scaleA_dirac {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ} {μ : ℝ}
    (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW) (hiid : IsIidSample P X W Z μ)
    (hrv : Asymptotics.IsRegularlyVaryingAtZero (cdfW gW) 1) :
    TendstoInDistribution (fun n ω ↦ invWeightSum W n ω / scaleA gW n) atTop
      (id : ℝ → ℝ) (fun _ ↦ P) (Measure.dirac (1 : ℝ)) := by
  have h := tendstoInDistribution_invWeightSum_div_scaleA hbasic hiid hrv
  refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hmap : (⟨(Measure.dirac (1 : ℝ)).map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨P.map (fun _ : Ω ↦ (1 : ℝ)), inferInstance⟩ :=
    Subtype.ext (by simp [Measure.map_const, measure_univ])
  simpa only [hmap] using h.tendsto

end Papers.arxiv_2605_00198
