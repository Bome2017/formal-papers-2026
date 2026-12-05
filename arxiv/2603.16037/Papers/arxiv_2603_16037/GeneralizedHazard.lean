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

public import PaperLib.Probability.ConvexOrder.Increasing
public import Papers.arxiv_2603_16037.Defs
public import TauCeti.Probability.Renewal.Equilibrium

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.Probability.Cdf
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Generalized Failure Rate and Doubly Truncated Mean Residual Lifetime (Section 2)

Formalization of Section 2 (Lemmas 1–5 and Remark 3) of Chadjiconstantinidis and Bozikas
(`arXiv:2603.16037`), together with the equilibrium excess-life measure and survival-order bridges:

- `genFailureRate_inversion_ratio`, `dtMrl_eq_integral_exp_neg_genFailureRate`:
  Lemma 1, eqs (11)–(12).
- `antitoneOn_shift_ratio_of_monotoneOn_genFailureRate`,
  `monotoneOn_shift_ratio_of_antitoneOn_genFailureRate`,
  `monotoneOn_genFailureRate_of_antitoneOn_shift_ratio`,
  `antitoneOn_genFailureRate_of_monotoneOn_shift_ratio`,
  `antitoneOn_dtMrl_of_monotoneOn_genFailureRate`: Lemma 2 (non-vacuous increasing-$h_{X,1}$ /
  decreasing-$m_{X,1}$ branch and subinterval shift equivalence; global-to-`τ₂` decreasing-$h_{X,1}$
  impossibility is proved in `Errata.lean`).
- `gfrRatio`, `gfrRatio_eq_exp_integral_sub`, `monotoneOn_gfrRatio_of_genFailureRate_le`,
  `genFailureRate_le_of_monotoneOn_gfrRatio`: eq (15) and Lemma 4.
- `dtExpectation_eq_add_integral_deriv_ratio`,
  `stochOrderLe_truncIntervalMeasure_of_genFailureRate_le`,
  `integral_truncIntervalMeasure_le_of_genFailureRate_le`: eq (14) and Lemma 3.
- `genFailureRate_le_of_isLikelihoodRatioDominated`,
  `isLikelihoodRatioDominated_iff_genFailureRate_le`,
  `isIncreasingConvexOrder_truncIntervalMeasure_of_lr`: Remark 3(i)–(ii).
- `equilibriumMeasure`, `equilibriumPDFReal`, `genFailureRate_equilibriumMeasure_le_of_isDFR`,
  `le_genFailureRate_equilibriumMeasure_of_isIFR`: Lemma 5 on
  `MeasureTheory.Measure.equilibriumExcessLaw`.

## Source correspondence

- Section 2 (`arXiv:2603.16037`, Lemmas 1–5, Remark 3, eqs (11)–(15)).

## Mathematical notes

Lemma 2(ii) and Lemma 5 in decreasing-$h_{X,1}$ form require $h_{X,1}(x, y)$ globally decreasing
up to $y$, which cannot occur for continuous laws (`not_antitoneOn_genFailureRate_of_continuous`
in `Errata.lean`); Lemma 5 holds genuinely under `IsDFR μ` as used in its proof, and Lemma 2(i)
decreasing-$h_{X,1}$ holds on proper subintervals where $x + t < y$.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_16037

/-! ### Exponential inversion and monotonicity (Lemmas 1–2) -/

section Lemma1And2

private lemma absolutelyContinuousOnInterval_survivalFun_sub {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) (a b τ₂ : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ survivalFun μ t - survivalFun μ τ₂) a b := by
  have hcdf : AbsolutelyContinuousOnInterval (cdf μ) a b :=
    TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity hμ hfm hnn a b
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ 1 - survivalFun μ τ₂) a b :=
    continuousOn_const.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun t _ ↦ hasDerivAt_const t _) intervalIntegrable_const
  have hS : (fun t ↦ survivalFun μ t - survivalFun μ τ₂) =
      fun t ↦ (1 - survivalFun μ τ₂) - cdf μ t := by
    ext t; rw [survivalFun_def]; ring
  rw [hS]
  exact hconst.sub hcdf

private lemma ae_hasDerivAt_survivalFun_sub {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) (τ₂ : ℝ) :
    ∀ᵐ t, HasDerivAt (fun s ↦ survivalFun μ s - survivalFun μ τ₂) (-f t) t := by
  filter_upwards [TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hnn] with t ht
  have hS : (fun s ↦ survivalFun μ s - survivalFun μ τ₂) =
      fun s ↦ (1 - survivalFun μ τ₂) - cdf μ s := by
    ext s; rw [survivalFun_def]; ring
  rw [hS]
  exact ((hasDerivAt_const t _).sub ht).congr_deriv (by ring)

/-- Lemma 1(i), eq (11): for any `τ₁ ≤ x` with `(x, τ₂) ∈ intervalDomain μ`,
`(S_μ x - S_μ τ₂) / (S_μ τ₁ - S_μ τ₂) = exp (-∫ t in τ₁..x, h_{X,1}(t, τ₂))`. -/
theorem genFailureRate_inversion_ratio {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ x : ℝ}
    (hxτ₁ : τ₁ ≤ x) (hx_dom : (x, τ₂) ∈ intervalDomain μ) :
    IntervalIntegrable (fun t ↦ genFailureRate μ f t τ₂) volume τ₁ x ∧
      (survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂) =
        Real.exp (-∫ t in τ₁..x, genFailureRate μ f t τ₂) := by
  have hS := absolutelyContinuousOnInterval_survivalFun_sub hμ hfm hnn τ₁ x τ₂
  have hpos : ∀ t ∈ Set.uIcc τ₁ x, 0 < survivalFun μ t - survivalFun μ τ₂ := by
    intro t ht
    rw [Set.uIcc_of_le hxτ₁] at ht
    have hlt : survivalFun μ x ≤ survivalFun μ t := antitone_survivalFun μ ht.2
    linarith [survivalFun_sub_pos_of_mem_intervalDomain hx_dom]
  have hderiv : ∀ᵐ t, t ∈ Set.uIoc τ₁ x →
      HasDerivAt (fun s ↦ survivalFun μ s - survivalFun μ τ₂) (-f t) t :=
    (ae_hasDerivAt_survivalFun_sub hμ hfm hnn τ₂).mono fun t ht _ ↦ ht
  have ⟨hint, hmul⟩ := TauCeti.Probability.survival_eq_exp_integral_hazard hS hpos hderiv
  have hτ₁_pos : 0 < survivalFun μ τ₁ - survivalFun μ τ₂ := hpos τ₁ Set.left_mem_uIcc
  refine ⟨?_, ?_⟩
  · simpa only [genFailureRate_def] using hint
  · simp_rw [genFailureRate_def]
    rw [hmul, mul_div_cancel_left₀ _ hτ₁_pos.ne']

/-- Lemma 1(ii), eq (12): whenever `(x, τ₂) ∈ intervalDomain μ` on `(τ₁, τ₂)`,
$m_{X,1}(\tau_1, \tau_2) =
\int_{\tau_1}^{\tau_2} \exp(-\int_{\tau_1}^x h_{X,1}(t, \tau_2)\,dt)\,dx$.
-/
theorem dtMrl_eq_integral_exp_neg_genFailureRate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ)
    (hdom : ∀ x ∈ Set.Ioo τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ) :
    dtMrl μ τ₁ τ₂ =
      ∫ x in Set.Ioc τ₁ τ₂, Real.exp (-∫ t in τ₁..x, genFailureRate μ f t τ₂) := by
  rw [dtMrl_eq_integral_ratio h, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  exact (genFailureRate_inversion_ratio hμ hfm hnn hx.1.le (hdom x hx)).2

/-- Shifted exponential identity for Lemma 2(i): for `0 ≤ t` and `(x + t, y) ∈ intervalDomain μ`,
`(S_μ(x + t) - S_μ y) / (S_μ x - S_μ y) = exp (-∫ s in 0..t, h_{X,1}(x + s, y))`. -/
theorem genFailureRate_shift_ratio_eq_exp {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) {x y t : ℝ} (ht : 0 ≤ t)
    (hdom : (x + t, y) ∈ intervalDomain μ) :
    IntervalIntegrable (fun s ↦ genFailureRate μ f (x + s) y) volume 0 t ∧
      (survivalFun μ (x + t) - survivalFun μ y) / (survivalFun μ x - survivalFun μ y) =
        Real.exp (-∫ s in (0 : ℝ)..t, genFailureRate μ f (x + s) y) := by
  obtain ⟨hint, hexp⟩ := genFailureRate_inversion_ratio hμ hfm hnn (le_add_of_nonneg_right ht) hdom
  have hint' : IntervalIntegrable (fun s ↦ genFailureRate μ f (x + s) y) volume 0 t := by
    have hcomp := hint.comp_add_right x
    rw [sub_self, add_sub_cancel_left] at hcomp
    exact ⟨hcomp.1.congr_fun (fun s _ ↦ by simp [add_comm]) measurableSet_Ioc,
      hcomp.2.congr_fun (fun s _ ↦ by simp [add_comm]) measurableSet_Ioc⟩
  have heq_int : ∫ s in (0 : ℝ)..t, genFailureRate μ f (x + s) y =
      ∫ u in x..(x + t), genFailureRate μ f u y := by
    have h := intervalIntegral.integral_comp_add_right (f := fun u ↦ genFailureRate μ f u y)
      (a := 0) (b := t) x
    simpa only [zero_add, add_comm x] using h
  rw [heq_int]
  exact ⟨hint', hexp⟩

/-- Lemma 2(i), increasing-$h_{X,1}$ forward direction: if `h_{X,1}(·, y)` is monotone on `D`,
then for `t ≥ 0` the shifted ratio is antitone on `{x | x ∈ D ∧ x + t ∈ D ∧ [x, x+t] ⊆ D}`. -/
theorem antitoneOn_shift_ratio_of_monotoneOn_genFailureRate {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) {y : ℝ} {D : Set ℝ}
    (hD_dom : ∀ x ∈ D, (x, y) ∈ intervalDomain μ)
    (hmono : MonotoneOn (fun x ↦ genFailureRate μ f x y) D) {t : ℝ} (ht : 0 ≤ t) :
    AntitoneOn
      (fun x ↦ (survivalFun μ (x + t) - survivalFun μ y) / (survivalFun μ x - survivalFun μ y))
      {x | x ∈ D ∧ x + t ∈ D ∧ ∀ s ∈ Set.Icc 0 t, x + s ∈ D} := by
  intro x₁ hx₁ x₂ hx₂ hle
  dsimp only
  obtain ⟨hi1, hr1⟩ := genFailureRate_shift_ratio_eq_exp hμ hfm hnn ht (hD_dom _ hx₁.2.1)
  obtain ⟨hi2, hr2⟩ := genFailureRate_shift_ratio_eq_exp hμ hfm hnn ht (hD_dom _ hx₂.2.1)
  rw [hr1, hr2, Real.exp_le_exp, neg_le_neg_iff]
  exact intervalIntegral.integral_mono_on ht hi1 hi2 fun s hs ↦
    hmono (hx₁.2.2 s hs) (hx₂.2.2 s hs) (by linarith)

/-- Lemma 2(i), decreasing-$h_{X,1}$ forward direction on subintervals where `x + t` stays in `D`.
-/
theorem monotoneOn_shift_ratio_of_antitoneOn_genFailureRate {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) {y : ℝ} {D : Set ℝ}
    (hD_dom : ∀ x ∈ D, (x, y) ∈ intervalDomain μ)
    (hanti : AntitoneOn (fun x ↦ genFailureRate μ f x y) D) {t : ℝ} (ht : 0 ≤ t) :
    MonotoneOn
      (fun x ↦ (survivalFun μ (x + t) - survivalFun μ y) / (survivalFun μ x - survivalFun μ y))
      {x | x ∈ D ∧ x + t ∈ D ∧ ∀ s ∈ Set.Icc 0 t, x + s ∈ D} := by
  intro x₁ hx₁ x₂ hx₂ hle
  dsimp only
  obtain ⟨hi1, hr1⟩ := genFailureRate_shift_ratio_eq_exp hμ hfm hnn ht (hD_dom _ hx₁.2.1)
  obtain ⟨hi2, hr2⟩ := genFailureRate_shift_ratio_eq_exp hμ hfm hnn ht (hD_dom _ hx₂.2.1)
  rw [hr1, hr2, Real.exp_le_exp, neg_le_neg_iff]
  exact intervalIntegral.integral_mono_on ht hi2 hi1 fun s hs ↦
    hanti (hx₁.2.2 s hs) (hx₂.2.2 s hs) (by linarith)

private lemma hasDerivAt_shift_ratio_zero {μ : Measure ℝ} {f : ℝ → ℝ} (x y : ℝ)
    (hderiv : HasDerivAt (cdf μ) (f x) x) :
    HasDerivAt (fun t ↦
      (survivalFun μ (x + t) - survivalFun μ y) / (survivalFun μ x - survivalFun μ y))
      (-genFailureRate μ f x y) 0 := by
  have hS : (fun t ↦ survivalFun μ (x + t) - survivalFun μ y) =
      fun t ↦ (1 - cdf μ (x + t)) - survivalFun μ y := by
    ext t; rw [survivalFun_def]
  have hnum : HasDerivAt (fun t ↦ survivalFun μ (x + t) - survivalFun μ y) (-f x) 0 := by
    rw [hS]
    have hcomp : HasDerivAt (fun t ↦ cdf μ (x + t)) (f x) 0 := by
      have hg : HasDerivAt (fun t : ℝ ↦ x + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add x
      have hf : HasDerivAt (cdf μ) (f x) (x + 0) := by simpa using hderiv
      simpa only [Function.comp_def, one_smul] using hf.scomp (0 : ℝ) hg
    exact ((hasDerivAt_const 0 (1 : ℝ)).sub hcomp).sub_const _ |>.congr_deriv (by ring)
  exact (hnum.div_const _).congr_deriv (by rw [genFailureRate_def]; ring)

/-- Lemma 2(i), increasing-$h_{X,1}$ converse on open subintervals `D`. -/
theorem monotoneOn_genFailureRate_of_antitoneOn_shift_ratio {μ : Measure ℝ} {f : ℝ → ℝ}
    {y : ℝ} {D : Set ℝ} (hD_open : IsOpen D)
    (hD_dom : ∀ x ∈ D, (x, y) ∈ intervalDomain μ)
    (hderiv_cdf : ∀ x ∈ D, HasDerivAt (cdf μ) (f x) x)
    (hanti : ∀ t > 0, AntitoneOn
      (fun x ↦ (survivalFun μ (x + t) - survivalFun μ y) / (survivalFun μ x - survivalFun μ y))
      {x | x ∈ D ∧ x + t ∈ D}) :
    MonotoneOn (fun x ↦ genFailureRate μ f x y) D := by
  intro x₁ hx₁ x₂ hx₂ hle
  dsimp only
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hD_open x₁ hx₁
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hD_open x₂ hx₂
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hmem₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), x₁ + t ∈ D :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hr) fun t ht ↦
      hball₁ (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2.trans_le (min_le_left _ _))
  have hmem₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), x₂ + t ∈ D :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hr) fun t ht ↦
      hball₂ (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2.trans_le (min_le_right _ _))
  have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ * ((survivalFun μ (x₂ + t) - survivalFun μ y) / (survivalFun μ x₂ - survivalFun μ y) - 1)
        ≤ t⁻¹ * ((survivalFun μ (x₁ + t) - survivalFun μ y) /
          (survivalFun μ x₁ - survivalFun μ y) - 1) := by
    filter_upwards [self_mem_nhdsWithin, hmem₁, hmem₂] with t (ht : 0 < t) h1 h2
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hanti t ht ⟨hx₁, h1⟩ ⟨hx₂, h2⟩ hle) 1)
      (inv_nonneg.mpr ht.le)
  have htend (x : ℝ) (hx : x ∈ D) :
      Tendsto (fun t ↦ t⁻¹ *
        ((survivalFun μ (x + t) - survivalFun μ y) / (survivalFun μ x - survivalFun μ y) - 1))
        (𝓝[>] (0 : ℝ)) (𝓝 (-genFailureRate μ f x y)) := by
    have hd := (hasDerivAt_shift_ratio_zero x y (hderiv_cdf x hx)).tendsto_slope_zero
    have h0 : (survivalFun μ (x + 0) - survivalFun μ y) / (survivalFun μ x - survivalFun μ y) = 1 :=
      by rw [add_zero, div_self (survivalFun_sub_pos_of_mem_intervalDomain (hD_dom x hx)).ne']
    have hcongr : ∀ t : ℝ, t⁻¹ • ((survivalFun μ (x + t) - survivalFun μ y) /
        (survivalFun μ x - survivalFun μ y) -
        (survivalFun μ (x + 0) - survivalFun μ y) / (survivalFun μ x - survivalFun μ y)) =
        t⁻¹ * ((survivalFun μ (x + t) - survivalFun μ y) /
          (survivalFun μ x - survivalFun μ y) - 1) := fun t ↦ by rw [h0, smul_eq_mul]
    simp_rw [← hcongr]
    simpa only [zero_add] using hd.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt (mem_Ioi.mp hx))
  exact neg_le_neg_iff.mp (le_of_tendsto_of_tendsto (htend x₂ hx₂) (htend x₁ hx₁) hslope_le)

/-- Lemma 2(i), decreasing-$h_{X,1}$ converse on open subintervals `D`. -/
theorem antitoneOn_genFailureRate_of_monotoneOn_shift_ratio {μ : Measure ℝ} {f : ℝ → ℝ}
    {y : ℝ} {D : Set ℝ} (hD_open : IsOpen D)
    (hD_dom : ∀ x ∈ D, (x, y) ∈ intervalDomain μ)
    (hderiv_cdf : ∀ x ∈ D, HasDerivAt (cdf μ) (f x) x)
    (hmono : ∀ t > 0, MonotoneOn
      (fun x ↦ (survivalFun μ (x + t) - survivalFun μ y) / (survivalFun μ x - survivalFun μ y))
      {x | x ∈ D ∧ x + t ∈ D}) :
    AntitoneOn (fun x ↦ genFailureRate μ f x y) D := by
  intro x₁ hx₁ x₂ hx₂ hle
  dsimp only
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hD_open x₁ hx₁
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hD_open x₂ hx₂
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hmem₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), x₁ + t ∈ D :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hr) fun t ht ↦
      hball₁ (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2.trans_le (min_le_left _ _))
  have hmem₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), x₂ + t ∈ D :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hr) fun t ht ↦
      hball₂ (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2.trans_le (min_le_right _ _))
  have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ * ((survivalFun μ (x₁ + t) - survivalFun μ y) / (survivalFun μ x₁ - survivalFun μ y) - 1)
        ≤ t⁻¹ * ((survivalFun μ (x₂ + t) - survivalFun μ y) /
          (survivalFun μ x₂ - survivalFun μ y) - 1) := by
    filter_upwards [self_mem_nhdsWithin, hmem₁, hmem₂] with t (ht : 0 < t) h1 h2
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hmono t ht ⟨hx₁, h1⟩ ⟨hx₂, h2⟩ hle) 1)
      (inv_nonneg.mpr ht.le)
  have htend (x : ℝ) (hx : x ∈ D) :
      Tendsto (fun t ↦ t⁻¹ *
        ((survivalFun μ (x + t) - survivalFun μ y) / (survivalFun μ x - survivalFun μ y) - 1))
        (𝓝[>] (0 : ℝ)) (𝓝 (-genFailureRate μ f x y)) := by
    have hd := (hasDerivAt_shift_ratio_zero x y (hderiv_cdf x hx)).tendsto_slope_zero
    have h0 : (survivalFun μ (x + 0) - survivalFun μ y) / (survivalFun μ x - survivalFun μ y) = 1 :=
      by rw [add_zero, div_self (survivalFun_sub_pos_of_mem_intervalDomain (hD_dom x hx)).ne']
    have hcongr : ∀ t : ℝ, t⁻¹ • ((survivalFun μ (x + t) - survivalFun μ y) /
        (survivalFun μ x - survivalFun μ y) -
        (survivalFun μ (x + 0) - survivalFun μ y) / (survivalFun μ x - survivalFun μ y)) =
        t⁻¹ * ((survivalFun μ (x + t) - survivalFun μ y) /
          (survivalFun μ x - survivalFun μ y) - 1) := fun t ↦ by rw [h0, smul_eq_mul]
    simp_rw [← hcongr]
    simpa only [zero_add] using hd.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt (mem_Ioi.mp hx))
  exact neg_le_neg_iff.mp (le_of_tendsto_of_tendsto (htend x₁ hx₁) (htend x₂ hx₂) hslope_le)

private lemma dtMrl_eq_integral_shift_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ] {x y : ℝ}
    (h : (x, y) ∈ intervalDomain μ) :
    dtMrl μ x y = ∫ t in Set.Ioo 0 (y - x),
      (survivalFun μ (x + t) - survivalFun μ y) / (survivalFun μ x - survivalFun μ y) := by
  rw [dtMrl_eq_integral_ratio h, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← integral_indicator measurableSet_Ioo,
    ← integral_indicator measurableSet_Ioo, ← integral_add_left_eq_self _ x]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  by_cases ht : t ∈ Set.Ioo 0 (y - x)
  · rw [Set.indicator_of_mem ht,
      Set.indicator_of_mem (s := Set.Ioo x y) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  · have ht' : x + t ∉ Set.Ioo x y := fun hm ↦ ht ⟨by linarith [hm.1], by linarith [hm.2]⟩
    rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (s := Set.Ioo x y) ht']

private lemma integrableOn_shift_ratio_Ioo {μ : Measure ℝ} {x y : ℝ}
    (h : (x, y) ∈ intervalDomain μ) :
    IntegrableOn
      (fun t ↦ (survivalFun μ (x + t) - survivalFun μ y) / (survivalFun μ x - survivalFun μ y))
      (Set.Ioo 0 (y - x)) := by
  have hden := survivalFun_sub_pos_of_mem_intervalDomain h
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
    ((((measurable_survivalFun μ).comp (measurable_const.add measurable_id)).sub_const _).div_const
      _).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
  have h0 : 0 ≤ (survivalFun μ (x + t) - survivalFun μ y) / (survivalFun μ x - survivalFun μ y) :=
    div_nonneg (sub_nonneg.mpr (antitone_survivalFun μ (by linarith [ht.2]))) hden.le
  have h1 : (survivalFun μ (x + t) - survivalFun μ y) / (survivalFun μ x - survivalFun μ y) ≤ 1 :=
    (div_le_one hden).mpr (sub_le_sub_right (antitone_survivalFun μ (by linarith [ht.1])) _)
  rwa [Real.norm_of_nonneg h0]

/-- Lemma 2(ii), increasing-$h_{X,1}$ branch: if `h_{X,1}(·, y)` is monotone on `[a, y)`, then
`m_{X,1}(·, y)` is antitone (decreasing) on `[a, y)`. -/
theorem antitoneOn_dtMrl_of_monotoneOn_genFailureRate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) {a y : ℝ}
    (hdom : ∀ x ∈ Set.Ico a y, (x, y) ∈ intervalDomain μ)
    (hmono : MonotoneOn (fun x ↦ genFailureRate μ f x y) (Set.Ico a y)) :
    AntitoneOn (fun x ↦ dtMrl μ x y) (Set.Ico a y) := by
  intro x₁ hx₁ x₂ hx₂ hle
  dsimp only
  have hsub : Set.Ioo 0 (y - x₂) ⊆ Set.Ioo 0 (y - x₁) := Set.Ioo_subset_Ioo_right (by linarith)
  have hint1 := integrableOn_shift_ratio_Ioo (hdom x₁ hx₁)
  have hint2 := integrableOn_shift_ratio_Ioo (hdom x₂ hx₂)
  rw [dtMrl_eq_integral_shift_Ioo (hdom x₁ hx₁), dtMrl_eq_integral_shift_Ioo (hdom x₂ hx₂)]
  refine (setIntegral_mono_on hint2 (hint1.mono_set hsub) measurableSet_Ioo fun t ht ↦ ?_).trans
    (setIntegral_mono_set hint1
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
        div_nonneg (sub_nonneg.mpr (antitone_survivalFun μ (by linarith [ht.2])))
          (survivalFun_sub_pos_of_mem_intervalDomain (hdom x₁ hx₁)).le)
      (Eventually.of_forall hsub))
  have hx₁_t : x₁ + t ∈ Set.Ico a y := ⟨by linarith [hx₁.1, ht.1], by linarith [ht.2, hle]⟩
  have hx₂_t : x₂ + t ∈ Set.Ico a y := ⟨by linarith [hx₂.1, ht.1], by linarith [ht.2]⟩
  obtain ⟨hi1, hr1⟩ := genFailureRate_shift_ratio_eq_exp hμ hfm hnn ht.1.le (hdom _ hx₁_t)
  obtain ⟨hi2, hr2⟩ := genFailureRate_shift_ratio_eq_exp hμ hfm hnn ht.1.le (hdom _ hx₂_t)
  rw [hr1, hr2, Real.exp_le_exp, neg_le_neg_iff]
  exact intervalIntegral.integral_mono_on ht.1.le hi1 hi2 fun s hs ↦
    hmono ⟨by linarith [hx₁.1, hs.1], by linarith [hs.2, ht.2, hle]⟩
      ⟨by linarith [hx₂.1, hs.1], by linarith [hs.2, ht.2]⟩ (by linarith)

end Lemma1And2

/-! ### Ratio `g_{X,Y}`, Lemma 4, Lemma 3, and Remark 3 -/

section Lemma3And4AndRemark3

/-- The truncated survival ratio $g_{X,Y}(x; \tau_1, \tau_2) =
\overline{F}_{Y_{\tau_1,\tau_2}}(x) / \overline{F}_{X_{\tau_1,\tau_2}}(x)$ from eq (15). -/
noncomputable def gfrRatio (μ ν : Measure ℝ) (x τ₁ τ₂ : ℝ) : ℝ :=
  survivalFun (truncIntervalMeasure ν τ₁ τ₂) x / survivalFun (truncIntervalMeasure μ τ₁ τ₂) x

/-- Definitional expansion of `gfrRatio`. -/
theorem gfrRatio_def (μ ν : Measure ℝ) (x τ₁ τ₂ : ℝ) :
    gfrRatio μ ν x τ₁ τ₂ =
      survivalFun (truncIntervalMeasure ν τ₁ τ₂) x /
        survivalFun (truncIntervalMeasure μ τ₁ τ₂) x := by rfl

/-- Explicit eq (15) expression of `gfrRatio` for `x ∈ [τ₁, τ₂]`. -/
theorem gfrRatio_eq_div {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {τ₁ τ₂ x : ℝ} (hμ : (τ₁, τ₂) ∈ intervalDomain μ) (hν : (τ₁, τ₂) ∈ intervalDomain ν)
    (hx : x ∈ Set.Icc τ₁ τ₂) :
    gfrRatio μ ν x τ₁ τ₂ =
      ((survivalFun ν x - survivalFun ν τ₂) / (survivalFun ν τ₁ - survivalFun ν τ₂)) /
        ((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) := by
  rw [gfrRatio_def, survivalFun_truncIntervalMeasure_of_mem_Icc hν hx,
    survivalFun_truncIntervalMeasure_of_mem_Icc hμ hx]

/-- Exponential integral formula in Lemma 4: for `x ∈ [τ₁, τ₂)` with `(x, τ₂) ∈ D_μ ∩ D_ν`,
$g_{X,Y}(x; \tau_1, \tau_2) = \exp(\int_{\tau_1}^x [h_{X,1}(t,\tau_2) - h_{Y,1}(t,\tau_2)]\,dt)$. -/
theorem gfrRatio_eq_exp_integral_sub {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hgnn : 0 ≤ᵐ[volume] g) {τ₁ τ₂ x : ℝ} (hxτ₁ : τ₁ ≤ x)
    (hxμ : (x, τ₂) ∈ intervalDomain μ) (hxν : (x, τ₂) ∈ intervalDomain ν) :
    gfrRatio μ ν x τ₁ τ₂ =
      Real.exp (∫ t in τ₁..x, (genFailureRate μ f t τ₂ - genFailureRate ν g t τ₂)) := by
  have hτ₁μ : (τ₁, τ₂) ∈ intervalDomain μ := mem_intervalDomain_iff.mpr
    ((monotone_cdf μ hxτ₁).trans_lt (mem_intervalDomain_iff.mp hxμ))
  have hτ₁ν : (τ₁, τ₂) ∈ intervalDomain ν := mem_intervalDomain_iff.mpr
    ((monotone_cdf ν hxτ₁).trans_lt (mem_intervalDomain_iff.mp hxν))
  obtain ⟨hiμ, hexpμ⟩ := genFailureRate_inversion_ratio hμ hfm hfnn hxτ₁ hxμ
  obtain ⟨hiν, hexpν⟩ := genFailureRate_inversion_ratio hν hgm hgnn hxτ₁ hxν
  have hx_lt : x ≤ τ₂ := (lt_of_mem_intervalDomain hxμ).le
  rw [gfrRatio_eq_div hτ₁μ hτ₁ν ⟨hxτ₁, hx_lt⟩, hexpμ, hexpν, ← Real.exp_sub]
  congr 1
  rw [intervalIntegral.integral_sub hiμ hiν]
  ring

/-- Lemma 4, forward direction: `h_{Y,1}(t, τ₂) ≤ h_{X,1}(t, τ₂)` on `[τ₁, τ₂)` implies
`gfrRatio μ ν · τ₁ τ₂` is monotone on `[τ₁, τ₂)`. -/
theorem monotoneOn_gfrRatio_of_genFailureRate_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hgnn : 0 ≤ᵐ[volume] g) {τ₁ τ₂ : ℝ}
    (hdom : ∀ x ∈ Set.Ico τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ ∧ (x, τ₂) ∈ intervalDomain ν)
    (hle : ∀ t ∈ Set.Ico τ₁ τ₂, genFailureRate ν g t τ₂ ≤ genFailureRate μ f t τ₂) :
    MonotoneOn (fun x ↦ gfrRatio μ ν x τ₁ τ₂) (Set.Ico τ₁ τ₂) := by
  intro x₁ hx₁ x₂ hx₂ hx12
  dsimp only
  rw [gfrRatio_eq_exp_integral_sub hμ hfm hfnn hν hgm hgnn hx₁.1 (hdom x₁ hx₁).1 (hdom x₁ hx₁).2,
    gfrRatio_eq_exp_integral_sub hμ hfm hfnn hν hgm hgnn hx₂.1 (hdom x₂ hx₂).1 (hdom x₂ hx₂).2,
    Real.exp_le_exp]
  obtain ⟨hiμ1, _⟩ := genFailureRate_inversion_ratio hμ hfm hfnn hx₁.1 (hdom x₁ hx₁).1
  obtain ⟨hiν1, _⟩ := genFailureRate_inversion_ratio hν hgm hgnn hx₁.1 (hdom x₁ hx₁).2
  obtain ⟨hiμ2, _⟩ := genFailureRate_inversion_ratio hμ hfm hfnn hx₂.1 (hdom x₂ hx₂).1
  obtain ⟨hiν2, _⟩ := genFailureRate_inversion_ratio hν hgm hgnn hx₂.1 (hdom x₂ hx₂).2
  have hsub := intervalIntegral.integral_add_adjacent_intervals (hiμ1.sub hiν1)
    ((hiμ2.sub hiν2).mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hx₁.1 hx12)
      Set.right_mem_uIcc))
  have hnonneg : 0 ≤ ∫ t in x₁..x₂, (genFailureRate μ f t τ₂ - genFailureRate ν g t τ₂) :=
    intervalIntegral.integral_nonneg hx12 fun t ht ↦ sub_nonneg.mpr
      (hle t ⟨hx₁.1.trans ht.1, ht.2.trans_lt hx₂.2⟩)
  linarith

/-- Lemma 4, converse: if `gfrRatio μ ν · τ₁ τ₂` is monotone on `[τ₁, τ₂)` and densities `f, g`
are continuous at `t ∈ (τ₁, τ₂)`, then `genFailureRate ν g t τ₂ ≤ genFailureRate μ f t τ₂`. -/
theorem genFailureRate_le_of_monotoneOn_gfrRatio {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hgnn : 0 ≤ᵐ[volume] g) {τ₁ τ₂ : ℝ}
    (hdom : ∀ x ∈ Set.Ico τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ ∧ (x, τ₂) ∈ intervalDomain ν)
    {t : ℝ} (ht : t ∈ Set.Ioo τ₁ τ₂) (hf_cont : ContinuousAt f t) (hg_cont : ContinuousAt g t)
    (hmono : MonotoneOn (fun x ↦ gfrRatio μ ν x τ₁ τ₂) (Set.Ico τ₁ τ₂)) :
    genFailureRate ν g t τ₂ ≤ genFailureRate μ f t τ₂ := by
  have hτ₁ : τ₁ ∈ Set.Ico τ₁ τ₂ := ⟨le_rfl, ht.1.trans ht.2⟩
  have hτ₁μ := (hdom τ₁ hτ₁).1
  have hτ₁ν := (hdom τ₁ hτ₁).2
  have htμ := (hdom t ⟨ht.1.le, ht.2⟩).1
  have htν := (hdom t ⟨ht.1.le, ht.2⟩).2
  have hDμ : HasDerivAt (fun x ↦ survivalFun μ x - survivalFun μ τ₂) (-f t) t := by
    have heq : (fun x ↦ survivalFun μ x - survivalFun μ τ₂) =
        fun x ↦ (1 - survivalFun μ τ₂) - cdf μ x := by
      ext x; rw [survivalFun_def]; ring
    rw [heq]
    exact ((hasDerivAt_const t _).sub
      (TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ hfm hfnn hf_cont)).congr_deriv
      (by ring)
  have hDν : HasDerivAt (fun x ↦ survivalFun ν x - survivalFun ν τ₂) (-g t) t := by
    have heq : (fun x ↦ survivalFun ν x - survivalFun ν τ₂) =
        fun x ↦ (1 - survivalFun ν τ₂) - cdf ν x := by
      ext x; rw [survivalFun_def]; ring
    rw [heq]
    exact ((hasDerivAt_const t _).sub
      (TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hν hgm hgnn hg_cont)).congr_deriv
      (by ring)
  have hd_q : HasDerivAt
      (fun x ↦ (survivalFun ν x - survivalFun ν τ₂) / (survivalFun μ x - survivalFun μ τ₂))
      (((-g t) * (survivalFun μ t - survivalFun μ τ₂) -
        (survivalFun ν t - survivalFun ν τ₂) * (-f t)) /
          (survivalFun μ t - survivalFun μ τ₂) ^ 2) t :=
    hDν.div hDμ (survivalFun_sub_pos_of_mem_intervalDomain htμ).ne'
  set c : ℝ := (survivalFun μ τ₁ - survivalFun μ τ₂) / (survivalFun ν τ₁ - survivalFun ν τ₂)
  have hc_pos : 0 < c := div_pos (survivalFun_sub_pos_of_mem_intervalDomain hτ₁μ)
    (survivalFun_sub_pos_of_mem_intervalDomain hτ₁ν)
  have hev_eq : (fun x ↦ gfrRatio μ ν x τ₁ τ₂) =ᶠ[𝓝 t]
      fun x ↦ c *
        ((survivalFun ν x - survivalFun ν τ₂) / (survivalFun μ x - survivalFun μ τ₂)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    rw [gfrRatio_eq_div hτ₁μ hτ₁ν ⟨hx.1.le, hx.2.le⟩]
    dsimp only [c]; field_simp
  have hd_gfr : HasDerivAt (fun x ↦ gfrRatio μ ν x τ₁ τ₂)
      (c * (((-g t) * (survivalFun μ t - survivalFun μ τ₂) -
        (survivalFun ν t - survivalFun ν τ₂) * (-f t)) /
          (survivalFun μ t - survivalFun μ τ₂) ^ 2)) t :=
    (hd_q.const_mul c).congr_of_eventuallyEq hev_eq
  have hderiv_nn : 0 ≤ c * (((-g t) * (survivalFun μ t - survivalFun μ τ₂) -
      (survivalFun ν t - survivalFun ν τ₂) * (-f t)) /
        (survivalFun μ t - survivalFun μ τ₂) ^ 2) := by
    have htend := hd_gfr.tendsto_slope_zero_right
    have hev_nn : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        0 ≤ h⁻¹ • (gfrRatio μ ν (t + h) τ₁ τ₂ - gfrRatio μ ν t τ₁ τ₂) := by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh hlt
      rw [smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hh.le)
        (sub_nonneg.mpr (hmono ⟨ht.1.le, ht.2⟩
          ⟨by linarith [ht.1, (mem_Ioi.mp hh)], by linarith [hlt.2]⟩
          (by linarith [mem_Ioi.mp hh])))
    exact ge_of_tendsto htend hev_nn
  have hnum_nn : 0 ≤ f t * (survivalFun ν t - survivalFun ν τ₂) -
      g t * (survivalFun μ t - survivalFun μ τ₂) := by
    have h1 := nonneg_of_mul_nonneg_right hderiv_nn hc_pos
    have hsq : 0 < (survivalFun μ t - survivalFun μ τ₂) ^ 2 :=
      pow_pos (survivalFun_sub_pos_of_mem_intervalDomain htμ) 2
    have h2 := mul_nonneg h1 hsq.le
    rw [div_mul_cancel₀ _ hsq.ne'] at h2
    linarith
  have hSμ := survivalFun_sub_pos_of_mem_intervalDomain htμ
  have hSν := survivalFun_sub_pos_of_mem_intervalDomain htν
  rw [genFailureRate_def, genFailureRate_def, div_le_div_iff₀ hSν hSμ]
  linarith

/-- Eq (14): integration by parts formula for $\mathbb{E}[\varphi(X) \mid \tau_1 < X \le \tau_2]$.
-/
theorem dtExpectation_eq_add_integral_deriv_ratio {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f φ φ' : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f)
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ)
    (hφ : AbsolutelyContinuousOnInterval φ τ₁ τ₂)
    (hφ' : ∀ᵐ x, x ∈ Set.uIoc τ₁ τ₂ → HasDerivAt φ (φ' x) x) :
    ∫ x, φ x ∂(truncIntervalMeasure μ τ₁ τ₂) = φ τ₁ + ∫ x in Set.Ioc τ₁ τ₂,
      φ' x * ((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) := by
  have hlt := (lt_of_mem_intervalDomain h).le
  have hden := survivalFun_sub_pos_of_mem_intervalDomain h
  have hS := absolutelyContinuousOnInterval_survivalFun_sub hμ hfm hfnn τ₁ τ₂ τ₂
  have hSd : ∀ᵐ t, t ∈ Set.uIoc τ₁ τ₂ →
      HasDerivAt (fun s ↦ survivalFun μ s - survivalFun μ τ₂) (-f t) t :=
    (ae_hasDerivAt_survivalFun_sub hμ hfm hfnn τ₂).mono fun t ht _ ↦ ht
  have hibp := hφ.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hS hφ' hSd
  have hmul : ∫ x in Set.Ioc τ₁ τ₂, φ x * f x =
      φ τ₁ * (survivalFun μ τ₁ - survivalFun μ τ₂) +
        ∫ x in Set.Ioc τ₁ τ₂, φ' x * (survivalFun μ x - survivalFun μ τ₂) := by
    have heq1 : ∫ x in τ₁..τ₂, φ x * (-f x) = -(∫ x in Set.Ioc τ₁ τ₂, φ x * f x) := by
      rw [intervalIntegral.integral_of_le hlt, ← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by ring
    have heq2 : ∫ x in τ₁..τ₂, φ' x * (survivalFun μ x - survivalFun μ τ₂) =
        ∫ x in Set.Ioc τ₁ τ₂, φ' x * (survivalFun μ x - survivalFun μ τ₂) :=
      intervalIntegral.integral_of_le hlt
    rw [heq1, heq2, sub_self, mul_zero, zero_sub] at hibp
    linarith
  have hcongr : ∫ x in Set.Ioc τ₁ τ₂, φ' x *
      ((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) =
      (∫ x in Set.Ioc τ₁ τ₂, φ' x * (survivalFun μ x - survivalFun μ τ₂)) /
        (survivalFun μ τ₁ - survivalFun μ τ₂) := by
    rw [← integral_div]
    exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by ring
  rw [integral_truncIntervalMeasure_eq_density hμ hfm hfnn h, hmul, add_div,
    mul_div_cancel_right₀ _ hden.ne', hcongr]

/-- `truncIntervalMeasure μ τ₁ τ₂` integrates any function continuous on `[τ₁, τ₂]`. -/
theorem integrable_of_continuousOn_truncIntervalMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ)
    (hφ : ContinuousOn φ (Set.Icc τ₁ τ₂)) :
    Integrable φ (truncIntervalMeasure μ τ₁ τ₂) := by
  let _ : IsProbabilityMeasure (truncIntervalMeasure μ τ₁ τ₂) :=
    isProbabilityMeasure_truncIntervalMeasure h
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have hcompl : {a : ℝ | a ∉ Set.Ioc τ₁ τ₂} = (Set.Ioc τ₁ τ₂)ᶜ := rfl
  have hae : ∀ᵐ x ∂(truncIntervalMeasure μ τ₁ τ₂), x ∈ Set.Ioc τ₁ τ₂ := by
    rw [ae_iff, hcompl, truncIntervalMeasure_def, ProbabilityTheory.cond_apply measurableSet_Ioc,
      Set.inter_compl_self, measure_empty, mul_zero]
  let ψ : ℝ → ℝ := (Set.Icc τ₁ τ₂).piecewise φ 0
  have hψ_meas : Measurable ψ := hφ.measurable_piecewise continuousOn_const measurableSet_Icc
  have hψ_int : Integrable ψ (truncIntervalMeasure μ τ₁ τ₂) :=
    (integrable_const C).mono' hψ_meas.aestronglyMeasurable
      (hae.mono fun x hx ↦ by
        dsimp only [ψ]
        rw [Set.piecewise_eq_of_mem _ _ _ (Set.Ioc_subset_Icc_self hx)]
        exact hC x (Set.Ioc_subset_Icc_self hx))
  exact hψ_int.congr (hae.mono fun x hx ↦ by
    dsimp only [ψ]
    exact Set.piecewise_eq_of_mem _ _ _ (Set.Ioc_subset_Icc_self hx))

/-- First-order stochastic ordering of doubly truncated laws from `h_{X,1} ≤ h_{Y,1}`. -/
theorem stochOrderLe_truncIntervalMeasure_of_genFailureRate_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hgnn : 0 ≤ᵐ[volume] g) {τ₁ τ₂ : ℝ} (hτ₁τ₂ : τ₁ < τ₂)
    (hdom : ∀ x ∈ Set.Ico τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ ∧ (x, τ₂) ∈ intervalDomain ν)
    (hle : ∀ t ∈ Set.Ico τ₁ τ₂, genFailureRate μ f t τ₂ ≤ genFailureRate ν g t τ₂) :
    StochOrderLe (truncIntervalMeasure ν τ₁ τ₂) (truncIntervalMeasure μ τ₁ τ₂) := by
  have hτ₁μ := (hdom τ₁ ⟨le_rfl, hτ₁τ₂⟩).1
  have hτ₁ν := (hdom τ₁ ⟨le_rfl, hτ₁τ₂⟩).2
  rw [stochOrderLe_iff]
  intro x
  rw [survivalFun_truncIntervalMeasure hτ₁ν x, survivalFun_truncIntervalMeasure hτ₁μ x]
  by_cases h1 : x ≤ τ₁
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : τ₂ ≤ x
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      have hx_mem : x ∈ Set.Ico τ₁ τ₂ := ⟨(not_le.mp h1).le, not_le.mp h2⟩
      obtain ⟨hiμ, hexpμ⟩ := genFailureRate_inversion_ratio hμ hfm hfnn hx_mem.1 (hdom x hx_mem).1
      obtain ⟨hiν, hexpν⟩ := genFailureRate_inversion_ratio hν hgm hgnn hx_mem.1 (hdom x hx_mem).2
      rw [hexpν, hexpμ, Real.exp_le_exp, neg_le_neg_iff]
      exact intervalIntegral.integral_mono_on hx_mem.1 hiμ hiν fun t ht ↦
        hle t ⟨ht.1, ht.2.trans_lt hx_mem.2⟩

/-- Lemma 3 (increasing $\varphi$): if `h_{X,1}(t, τ₂) ≤ h_{Y,1}(t, τ₂)` on `[τ₁, τ₂)`, then for
any increasing function `φ` integrable on both truncated laws,
`∫ y, φ y ∂(truncIntervalMeasure ν τ₁ τ₂) ≤ ∫ x, φ x ∂(truncIntervalMeasure μ τ₁ τ₂)`. -/
theorem integral_truncIntervalMeasure_le_of_genFailureRate_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g φ : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hgnn : 0 ≤ᵐ[volume] g) {τ₁ τ₂ : ℝ} (hτ₁τ₂ : τ₁ < τ₂)
    (hdom : ∀ x ∈ Set.Ico τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ ∧ (x, τ₂) ∈ intervalDomain ν)
    (hle : ∀ t ∈ Set.Ico τ₁ τ₂, genFailureRate μ f t τ₂ ≤ genFailureRate ν g t τ₂)
    (hφ : Monotone φ)
    (hiμ : Integrable φ (truncIntervalMeasure μ τ₁ τ₂))
    (hiν : Integrable φ (truncIntervalMeasure ν τ₁ τ₂)) :
    ∫ y, φ y ∂(truncIntervalMeasure ν τ₁ τ₂) ≤ ∫ x, φ x ∂(truncIntervalMeasure μ τ₁ τ₂) := by
  have hτ₁μ := (hdom τ₁ ⟨le_rfl, hτ₁τ₂⟩).1
  have hτ₁ν := (hdom τ₁ ⟨le_rfl, hτ₁τ₂⟩).2
  let _ : IsProbabilityMeasure (truncIntervalMeasure μ τ₁ τ₂) :=
    isProbabilityMeasure_truncIntervalMeasure hτ₁μ
  let _ : IsProbabilityMeasure (truncIntervalMeasure ν τ₁ τ₂) :=
    isProbabilityMeasure_truncIntervalMeasure hτ₁ν
  have hst := stochOrderLe_truncIntervalMeasure_of_genFailureRate_le hμ hfm hfnn hν hgm hgnn hτ₁τ₂
    hdom hle
  obtain ⟨P, hP, hae⟩ := stochOrderLe_iff_exists_isCoupling.mp hst
  rw [← hP.integral_comp_fst hiν.aestronglyMeasurable,
    ← hP.integral_comp_snd hiμ.aestronglyMeasurable]
  exact integral_mono_ae (hP.integrable_comp_fst hiν) (hP.integrable_comp_snd hiμ)
    (hae.mono fun z hz ↦ hφ hz)

/-- Lemma 3 (decreasing $\varphi$, same-direction hazard order): if
`h_{X,1}(t, τ₂) ≤ h_{Y,1}(t, τ₂)` on `[τ₁, τ₂)`, then for any antitone function `φ` integrable on
both truncated laws,
`∫ x, φ x ∂(truncIntervalMeasure μ τ₁ τ₂) ≤ ∫ y, φ y ∂(truncIntervalMeasure ν τ₁ τ₂)`. -/
theorem integral_truncIntervalMeasure_le_of_genFailureRate_le_antitone {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g φ : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hgnn : 0 ≤ᵐ[volume] g) {τ₁ τ₂ : ℝ} (hτ₁τ₂ : τ₁ < τ₂)
    (hdom : ∀ x ∈ Set.Ico τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ ∧ (x, τ₂) ∈ intervalDomain ν)
    (hle : ∀ t ∈ Set.Ico τ₁ τ₂, genFailureRate μ f t τ₂ ≤ genFailureRate ν g t τ₂)
    (hφ : Antitone φ)
    (hiμ : Integrable φ (truncIntervalMeasure μ τ₁ τ₂))
    (hiν : Integrable φ (truncIntervalMeasure ν τ₁ τ₂)) :
    ∫ x, φ x ∂(truncIntervalMeasure μ τ₁ τ₂) ≤ ∫ y, φ y ∂(truncIntervalMeasure ν τ₁ τ₂) := by
  have h1 := integral_truncIntervalMeasure_le_of_genFailureRate_le hμ hfm hfnn hν hgm hgnn hτ₁τ₂
    hdom hle hφ.neg hiμ.neg hiν.neg
  simp only [integral_neg] at h1
  exact neg_le_neg_iff.mp h1

/-- Lemma 3 (decreasing $\varphi$, reverse-hazard order — sharp repair of eq (13)): if
`h_{Y,1}(t, τ₂) ≤ h_{X,1}(t, τ₂)` on `[τ₁, τ₂)`, then for any antitone function `φ`,
`∫ y, φ y ∂(truncIntervalMeasure ν τ₁ τ₂) ≤ ∫ x, φ x ∂(truncIntervalMeasure μ τ₁ τ₂)`. -/
theorem integral_truncIntervalMeasure_le_of_genFailureRate_ge_antitone {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g φ : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hgnn : 0 ≤ᵐ[volume] g) {τ₁ τ₂ : ℝ} (hτ₁τ₂ : τ₁ < τ₂)
    (hdom : ∀ x ∈ Set.Ico τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ ∧ (x, τ₂) ∈ intervalDomain ν)
    (hge : ∀ t ∈ Set.Ico τ₁ τ₂, genFailureRate ν g t τ₂ ≤ genFailureRate μ f t τ₂)
    (hφ : Antitone φ)
    (hiμ : Integrable φ (truncIntervalMeasure μ τ₁ τ₂))
    (hiν : Integrable φ (truncIntervalMeasure ν τ₁ τ₂)) :
    ∫ y, φ y ∂(truncIntervalMeasure ν τ₁ τ₂) ≤ ∫ x, φ x ∂(truncIntervalMeasure μ τ₁ τ₂) :=
  integral_truncIntervalMeasure_le_of_genFailureRate_le_antitone hν hgm hgnn hμ hfm hfnn hτ₁τ₂
    (fun x hx ↦ (hdom x hx).symm) hge hφ hiν hiμ

/-- Remark 3(i), forward direction: $Y \le_{\mathrm{lr}} X$ implies
$h_{X,1}(\tau_1, \tau_2) \le h_{Y,1}(\tau_1, \tau_2)$ for all $(\tau_1, \tau_2) \in D_X \cap D_Y$.
-/
theorem genFailureRate_le_of_isLikelihoodRatioDominated {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hgnn : 0 ≤ᵐ[volume] g) (hlr : IsLikelihoodRatioDominated g f)
    {τ₁ τ₂ : ℝ} (hμ_dom : (τ₁, τ₂) ∈ intervalDomain μ) (hν_dom : (τ₁, τ₂) ∈ intervalDomain ν) :
    genFailureRate μ f τ₁ τ₂ ≤ genFailureRate ν g τ₁ τ₂ := by
  have hlt := (lt_of_mem_intervalDomain hμ_dom).le
  have hSμ := survivalFun_sub_pos_of_mem_intervalDomain hμ_dom
  have hSν := survivalFun_sub_pos_of_mem_intervalDomain hν_dom
  have hif : IntegrableOn f (Set.Ioc τ₁ τ₂) :=
    (TauCeti.Probability.integrable_of_eq_withDensity hμ hfm hfnn).integrableOn
  have hig : IntegrableOn g (Set.Ioc τ₁ τ₂) :=
    (TauCeti.Probability.integrable_of_eq_withDensity hν hgm hgnn).integrableOn
  have hdifμ : survivalFun μ τ₁ - survivalFun μ τ₂ = ∫ y in Set.Ioc τ₁ τ₂, f y := by
    rw [survivalFun_def, survivalFun_def, sub_sub_sub_cancel_left,
      TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hμ hfm hfnn τ₁ τ₂,
      intervalIntegral.integral_of_le hlt]
  have hdifν : survivalFun ν τ₁ - survivalFun ν τ₂ = ∫ y in Set.Ioc τ₁ τ₂, g y := by
    rw [survivalFun_def, survivalFun_def, sub_sub_sub_cancel_left,
      TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hν hgm hgnn τ₁ τ₂,
      intervalIntegral.integral_of_le hlt]
  have hmul : f τ₁ * ∫ y in Set.Ioc τ₁ τ₂, g y ≤ g τ₁ * ∫ y in Set.Ioc τ₁ τ₂, f y := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact setIntegral_mono_on (hig.const_mul _) (hif.const_mul _) measurableSet_Ioc
      fun y hy ↦ by simpa [mul_comm] using hlr.mul_le_mul hy.1.le
  rw [genFailureRate_def, genFailureRate_def, div_le_div_iff₀ hSμ hSν, hdifμ, hdifν]
  exact hmul

/-- Remark 3(i), full equivalence on `(0, ∞)` for continuous positive densities supported on
`(0, ∞)`: `IsLikelihoodRatioDominated g f ↔ ∀ τ₁ τ₂, 0 < τ₁ → τ₁ < τ₂ → h_{X,1} ≤ h_{Y,1}`. -/
theorem isLikelihoodRatioDominated_iff_genFailureRate_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : Measurable f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : Measurable g)
    (hf0 : ∀ x ∈ Set.Iic (0 : ℝ), f x = 0) (hg0 : ∀ x ∈ Set.Iic (0 : ℝ), g x = 0)
    (hf_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < f x) (hg_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < g x)
    (hf_cont : ∀ x ∈ Set.Ioi (0 : ℝ), ContinuousAt f x)
    (hg_cont : ∀ x ∈ Set.Ioi (0 : ℝ), ContinuousAt g x) :
    IsLikelihoodRatioDominated g f ↔
      ∀ τ₁ τ₂, 0 < τ₁ → τ₁ < τ₂ → genFailureRate μ f τ₁ τ₂ ≤ genFailureRate ν g τ₁ τ₂ := by
  have hfnn : 0 ≤ᵐ[volume] f := ae_of_all _ fun x ↦ by
    rcases le_or_gt x 0 with hx | hx
    · exact show (0 : ℝ) ≤ f x by rw [hf0 x hx]
    · exact (hf_pos x hx).le
  have hgnn : 0 ≤ᵐ[volume] g := ae_of_all _ fun x ↦ by
    rcases le_or_gt x 0 with hx | hx
    · exact show (0 : ℝ) ≤ g x by rw [hg0 x hx]
    · exact (hg_pos x hx).le
  have hif : Integrable f volume := TauCeti.Probability.integrable_of_eq_withDensity hμ
    hfm.aemeasurable hfnn
  have hig : Integrable g volume := TauCeti.Probability.integrable_of_eq_withDensity hν
    hgm.aemeasurable hgnn
  have hdom_pos : ∀ {a b : ℝ}, 0 < a → a < b →
      (a, b) ∈ intervalDomain μ ∧ (a, b) ∈ intervalDomain ν := by
    intro a b ha hab
    have hμ_diff : 0 < survivalFun μ a - survivalFun μ b := by
      rw [survivalFun_def, survivalFun_def, sub_sub_sub_cancel_left,
        TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hμ hfm.aemeasurable hfnn a b,
        intervalIntegral.integral_of_le hab.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      have hsupp : Function.support f ∩ Set.Ioo a b = Set.Ioo a b :=
        Set.inter_eq_right.mpr fun x hx ↦ (hf_pos x (ha.trans hx.1)).ne'
      exact (setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ (hf_pos x (ha.trans hx.1)).le)
        hif.integrableOn).mpr (by
          rw [hsupp, Real.volume_Ioo]
          exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
    have hν_diff : 0 < survivalFun ν a - survivalFun ν b := by
      rw [survivalFun_def, survivalFun_def, sub_sub_sub_cancel_left,
        TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hν hgm.aemeasurable hgnn a b,
        intervalIntegral.integral_of_le hab.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      have hsupp : Function.support g ∩ Set.Ioo a b = Set.Ioo a b :=
        Set.inter_eq_right.mpr fun x hx ↦ (hg_pos x (ha.trans hx.1)).ne'
      exact (setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ (hg_pos x (ha.trans hx.1)).le)
        hig.integrableOn).mpr (by
          rw [hsupp, Real.volume_Ioo]
          exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
    exact ⟨mem_intervalDomain_iff.mpr
        (by rw [survivalFun_def, survivalFun_def] at hμ_diff; linarith),
      mem_intervalDomain_iff.mpr
        (by rw [survivalFun_def, survivalFun_def] at hν_diff; linarith)⟩
  constructor
  · intro hlr τ₁ τ₂ hτ₁ hlt
    have ⟨hμd, hνd⟩ := hdom_pos hτ₁ hlt
    exact genFailureRate_le_of_isLikelihoodRatioDominated hμ hfm.aemeasurable hfnn
      hν hgm.aemeasurable hgnn hlr hμd hνd
  · intro hle
    refine isLikelihoodRatioDominated_of_Ioi_monotoneOn_div hg0 hf0 hg_pos
      (fun x hx ↦ (hf_pos x hx).le)
      fun x₁ hx₁ x₂ hx₂ hx12 ↦ ?_
    rcases hx12.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have ⟨hμ12, hν12⟩ := hdom_pos hx₁ hlt
      have hSμ12 := survivalFun_sub_pos_of_mem_intervalDomain hμ12
      have hSν12 := survivalFun_sub_pos_of_mem_intervalDomain hν12
      have hstep1 : f x₁ / g x₁ ≤
          (survivalFun μ x₁ - survivalFun μ x₂) / (survivalFun ν x₁ - survivalFun ν x₂) := by
        have h12 := hle x₁ x₂ hx₁ hlt
        rw [genFailureRate_def, genFailureRate_def, div_le_div_iff₀ hSμ12 hSν12] at h12
        rw [div_le_div_iff₀ (hg_pos x₁ hx₁) hSν12]
        linarith
      have hstep2 : (survivalFun μ x₁ - survivalFun μ x₂) / (survivalFun ν x₁ - survivalFun ν x₂) ≤
          f x₂ / g x₂ := by
        have hratio_le : ∀ ε > 0,
            (survivalFun μ x₁ - survivalFun μ (x₂ + ε)) /
                (survivalFun ν x₁ - survivalFun ν (x₂ + ε)) ≤
              (survivalFun μ x₂ - survivalFun μ (x₂ + ε)) /
                (survivalFun ν x₂ - survivalFun ν (x₂ + ε)) := by
          intro ε hε
          have hdom_eps : ∀ t ∈ Set.Ico x₁ (x₂ + ε),
              (t, x₂ + ε) ∈ intervalDomain ν ∧ (t, x₂ + ε) ∈ intervalDomain μ := fun t ht ↦
            (hdom_pos (hx₁.trans_le ht.1) ht.2).symm
          have hmono := monotoneOn_gfrRatio_of_genFailureRate_le hν hgm.aemeasurable hgnn
            hμ hfm.aemeasurable hfnn hdom_eps
            fun t ht ↦ hle t (x₂ + ε) (hx₁.trans_le ht.1) ht.2
          have hineq : gfrRatio ν μ x₁ x₁ (x₂ + ε) ≤ gfrRatio ν μ x₂ x₁ (x₂ + ε) :=
            hmono ⟨le_rfl, by linarith⟩ ⟨hlt.le, by linarith⟩ hlt.le
          have ⟨hνd, hμd⟩ := hdom_eps x₁ ⟨le_rfl, by linarith⟩
          have hνd2 := (hdom_eps x₂ ⟨hlt.le, by linarith⟩).1
          rw [gfrRatio_eq_div hνd hμd ⟨le_rfl, by linarith⟩,
            gfrRatio_eq_div hνd hμd ⟨hlt.le, by linarith⟩] at hineq
          have hSν_pos := survivalFun_sub_pos_of_mem_intervalDomain hνd
          have hSμ_pos := survivalFun_sub_pos_of_mem_intervalDomain hμd
          have hSν2_pos := survivalFun_sub_pos_of_mem_intervalDomain hνd2
          have hc : 0 < (survivalFun μ x₁ - survivalFun μ (x₂ + ε)) /
              (survivalFun ν x₁ - survivalFun ν (x₂ + ε)) := div_pos hSμ_pos hSν_pos
          have hmul : (survivalFun μ x₁ - survivalFun μ (x₂ + ε)) /
              (survivalFun ν x₁ - survivalFun ν (x₂ + ε)) =
              ((survivalFun μ x₁ - survivalFun μ (x₂ + ε)) /
                (survivalFun μ x₁ - survivalFun μ (x₂ + ε))) /
              ((survivalFun ν x₁ - survivalFun ν (x₂ + ε)) /
                (survivalFun ν x₁ - survivalFun ν (x₂ + ε))) *
                ((survivalFun μ x₁ - survivalFun μ (x₂ + ε)) /
                  (survivalFun ν x₁ - survivalFun ν (x₂ + ε))) := by
            rw [div_self hSμ_pos.ne', div_self hSν_pos.ne', one_div_one, one_mul]
          have hmul2 : (survivalFun μ x₂ - survivalFun μ (x₂ + ε)) /
              (survivalFun ν x₂ - survivalFun ν (x₂ + ε)) =
              ((survivalFun μ x₂ - survivalFun μ (x₂ + ε)) /
                (survivalFun μ x₁ - survivalFun μ (x₂ + ε))) /
              ((survivalFun ν x₂ - survivalFun ν (x₂ + ε)) /
                (survivalFun ν x₁ - survivalFun ν (x₂ + ε))) *
                ((survivalFun μ x₁ - survivalFun μ (x₂ + ε)) /
                  (survivalFun ν x₁ - survivalFun ν (x₂ + ε))) := by
            field_simp [hSν_pos.ne', hSμ_pos.ne', hSν2_pos.ne']
          rw [hmul, hmul2]
          exact mul_le_mul_of_nonneg_right hineq hc.le
        have hSμ_deriv : HasDerivAt (survivalFun μ) (-f x₂) x₂ := by
          have : (survivalFun μ : ℝ → ℝ) = fun x ↦ 1 - cdf μ x := funext (survivalFun_def μ)
          rw [this]
          exact ((hasDerivAt_const x₂ (1 : ℝ)).sub
            (TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ hfm.aemeasurable hfnn
              (hf_cont x₂ hx₂))).congr_deriv (by ring)
        have hSν_deriv : HasDerivAt (survivalFun ν) (-g x₂) x₂ := by
          have : (survivalFun ν : ℝ → ℝ) = fun x ↦ 1 - cdf ν x := funext (survivalFun_def ν)
          rw [this]
          exact ((hasDerivAt_const x₂ (1 : ℝ)).sub
            (TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hν hgm.aemeasurable hgnn
              (hg_cont x₂ hx₂))).congr_deriv (by ring)
        have hlhs : Tendsto (fun ε ↦ (survivalFun μ x₁ - survivalFun μ (x₂ + ε)) /
            (survivalFun ν x₁ - survivalFun ν (x₂ + ε))) (𝓝[>] (0 : ℝ))
            (𝓝 ((survivalFun μ x₁ - survivalFun μ x₂) /
              (survivalFun ν x₁ - survivalFun ν x₂))) := by
          have hadd0 : Tendsto (fun ε : ℝ ↦ x₂ + ε) (𝓝 0) (𝓝 (x₂ + 0)) :=
            tendsto_const_nhds.add tendsto_id
          have hadd : Tendsto (fun ε : ℝ ↦ x₂ + ε) (𝓝[>] 0) (𝓝 x₂) := by
            simpa using hadd0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          have hμ_c : Tendsto (fun ε ↦ survivalFun μ x₁ - survivalFun μ (x₂ + ε)) (𝓝[>] 0)
              (𝓝 (survivalFun μ x₁ - survivalFun μ x₂)) :=
            tendsto_const_nhds.sub (hSμ_deriv.continuousAt.tendsto.comp hadd)
          have hν_c : Tendsto (fun ε ↦ survivalFun ν x₁ - survivalFun ν (x₂ + ε)) (𝓝[>] 0)
              (𝓝 (survivalFun ν x₁ - survivalFun ν x₂)) :=
            tendsto_const_nhds.sub (hSν_deriv.continuousAt.tendsto.comp hadd)
          exact hμ_c.div hν_c hSν12.ne'
        have hrhs : Tendsto (fun ε ↦ (survivalFun μ x₂ - survivalFun μ (x₂ + ε)) /
            (survivalFun ν x₂ - survivalFun ν (x₂ + ε))) (𝓝[>] (0 : ℝ))
            (𝓝 (f x₂ / g x₂)) := by
          have hμ_s : Tendsto (fun ε ↦ -(ε⁻¹ • (survivalFun μ (x₂ + ε) - survivalFun μ x₂)))
              (𝓝[>] 0) (𝓝 (f x₂)) := by
            simpa using (hSμ_deriv.tendsto_slope_zero_right).neg
          have hν_s : Tendsto (fun ε ↦ -(ε⁻¹ • (survivalFun ν (x₂ + ε) - survivalFun ν x₂)))
              (𝓝[>] 0) (𝓝 (g x₂)) := by
            simpa using (hSν_deriv.tendsto_slope_zero_right).neg
          have hq : Tendsto (fun ε ↦ (-(ε⁻¹ • (survivalFun μ (x₂ + ε) - survivalFun μ x₂))) /
              (-(ε⁻¹ • (survivalFun ν (x₂ + ε) - survivalFun ν x₂)))) (𝓝[>] 0)
              (𝓝 (f x₂ / g x₂)) :=
            hμ_s.div hν_s (hg_pos x₂ hx₂).ne'
          refine hq.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          simp only [smul_eq_mul, neg_div_neg_eq]
          rw [mul_div_mul_left _ _ (inv_ne_zero hε.ne'),
            ← neg_sub (survivalFun μ x₂), ← neg_sub (survivalFun ν x₂), neg_div_neg_eq]
        exact le_of_tendsto_of_tendsto hlhs hrhs
          (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ hratio_le ε hε)
      exact hstep1.trans hstep2

/-- Remark 3(ii): $Y \le_{\mathrm{lr}} X$ implies
$Y_{\tau_1,\tau_2} \le_{\mathrm{icx}} X_{\tau_1,\tau_2}$ and $\mu_Y(\tau_1,\tau_2) \le
\mu_X(\tau_1,\tau_2)$. -/
theorem isIncreasingConvexOrder_truncIntervalMeasure_of_lr {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f)
    (hν : ν = volume.withDensity fun x ↦ ENNReal.ofReal (g x)) (hgm : AEMeasurable g)
    (hgnn : 0 ≤ᵐ[volume] g) (hlr : IsLikelihoodRatioDominated g f)
    {τ₁ τ₂ : ℝ} (hτ₁τ₂ : τ₁ < τ₂)
    (hdom : ∀ x ∈ Set.Ico τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ ∧ (x, τ₂) ∈ intervalDomain ν) :
    IsIncreasingConvexOrder (truncIntervalMeasure ν τ₁ τ₂) (truncIntervalMeasure μ τ₁ τ₂) ∧
      dtMean ν τ₁ τ₂ ≤ dtMean μ τ₁ τ₂ := by
  have hτ₁μ := (hdom τ₁ ⟨le_rfl, hτ₁τ₂⟩).1
  have hτ₁ν := (hdom τ₁ ⟨le_rfl, hτ₁τ₂⟩).2
  let _ : IsProbabilityMeasure (truncIntervalMeasure μ τ₁ τ₂) :=
    isProbabilityMeasure_truncIntervalMeasure hτ₁μ
  let _ : IsProbabilityMeasure (truncIntervalMeasure ν τ₁ τ₂) :=
    isProbabilityMeasure_truncIntervalMeasure hτ₁ν
  have hst := stochOrderLe_truncIntervalMeasure_of_genFailureRate_le hμ hfm hfnn hν hgm hgnn hτ₁τ₂
    hdom fun t ht ↦ genFailureRate_le_of_isLikelihoodRatioDominated hμ hfm hfnn hν hgm hgnn hlr
      (hdom t ht).1 (hdom t ht).2
  have hsd : IsStochasticallyDominated (truncIntervalMeasure ν τ₁ τ₂)
      (truncIntervalMeasure μ τ₁ τ₂) :=
    (isStochasticallyDominated_iff_cdf_le _ _).mpr (stochOrderLe_iff_cdf_le.mp hst)
  have hfm_μ : HasFiniteFirstMoment (truncIntervalMeasure μ τ₁ τ₂) :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, integrable_id_truncIntervalMeasure hτ₁μ⟩
  have hfm_ν : HasFiniteFirstMoment (truncIntervalMeasure ν τ₁ τ₂) :=
    hasFiniteFirstMoment_iff.mpr ⟨inferInstance, integrable_id_truncIntervalMeasure hτ₁ν⟩
  have hicx := hsd.isIncreasingConvexOrder hfm_ν hfm_μ
  have hmean := hicx.integral_le monotone_id (convexOn_id convex_univ)
    (integrable_id_truncIntervalMeasure hτ₁ν) (integrable_id_truncIntervalMeasure hτ₁μ)
  exact ⟨hicx, by simpa only [dtMean_def, id_eq] using hmean⟩

end Lemma3And4AndRemark3

/-! ### Equilibrium excess-life distribution and Lemma 5 -/

section EquilibriumAndLemma5

/-- Equilibrium excess-life measure $X_e$ associated to a probability law `μ` on `[0, ∞)`, built
directly on `MeasureTheory.Measure.equilibriumExcessLaw`. -/
noncomputable def equilibriumMeasure (μ : Measure ℝ) : Measure ℝ :=
  MeasureTheory.Measure.equilibriumExcessLaw (μ.map Real.toNNReal)

/-- Definitional expansion of `equilibriumMeasure`. -/
theorem equilibriumMeasure_def (μ : Measure ℝ) :
    equilibriumMeasure μ = MeasureTheory.Measure.equilibriumExcessLaw (μ.map Real.toNNReal) := by
  rfl

/-- Probability density function $f_{X_e}(x) = \overline{F}_X(x) / \mathbb{E}(X)$ for $x > 0$
of the equilibrium distribution (Section 2). -/
noncomputable def equilibriumPDFReal (μ : Measure ℝ) (x : ℝ) : ℝ :=
  if 0 < x then survivalFun μ x / ∫ y, y ∂μ else 0

/-- Definitional expansion of `equilibriumPDFReal`. -/
theorem equilibriumPDFReal_def (μ : Measure ℝ) (x : ℝ) :
    equilibriumPDFReal μ x = if 0 < x then survivalFun μ x / ∫ y, y ∂μ else 0 := by rfl

/-- Measurability of `equilibriumPDFReal μ`. -/
@[fun_prop]
theorem measurable_equilibriumPDFReal (μ : Measure ℝ) : Measurable (equilibriumPDFReal μ) :=
  Measurable.ite measurableSet_Ioi ((measurable_survivalFun μ).div_const _) measurable_const

private lemma ae_nonneg_of_Iio_zero {μ : Measure ℝ} (h0 : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
  rw [ae_iff]; convert h0 using 2; ext x; simp

private lemma lintegral_map_toNNReal_eq {μ : Measure ℝ}
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    ∫⁻ u, (u : ℝ≥0∞) ∂(μ.map Real.toNNReal) = ENNReal.ofReal (∫ x, x ∂μ) := by
  rw [lintegral_map measurable_coe_nnreal_ennreal measurable_real_toNNReal]
  have heq : (fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ≥0∞)) = fun x ↦ ENNReal.ofReal x := by
    ext x; rfl
  have hfin : (∫⁻ x, ENNReal.ofReal x ∂μ) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hint.aestronglyMeasurable
      (ae_nonneg_of_Iio_zero h0)).mpr hint
  rw [heq, integral_eq_lintegral_of_nonneg_ae (ae_nonneg_of_Iio_zero h0)
    hint.aestronglyMeasurable, ENNReal.ofReal_toReal hfin]

/-- For an integrable probability measure on `[0, ∞)` with positive mean, `equilibriumMeasure μ`
is a probability measure equal to `volume.withDensity (ENNReal.ofReal ∘ equilibriumPDFReal μ)`. -/
theorem equilibriumMeasure_eq_withDensity_ofReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (hmean : 0 < ∫ y, y ∂μ) :
    IsProbabilityMeasure (equilibriumMeasure μ) ∧
      equilibriumMeasure μ =
        volume.withDensity (fun x ↦ ENNReal.ofReal (equilibriumPDFReal μ x)) := by
  have hlint := lintegral_map_toNNReal_eq h0 hint
  have hprob : IsProbabilityMeasure (equilibriumMeasure μ) := by
    rw [equilibriumMeasure_def, Measure.isProbabilityMeasure_equilibriumExcessLaw_iff, hlint]
    exact ⟨(ENNReal.ofReal_pos.mpr hmean).ne', ENNReal.ofReal_ne_top⟩
  refine ⟨hprob, ?_⟩
  rw [equilibriumMeasure_def, Measure.equilibriumExcessLaw_def,
    ← MeasureTheory.withDensity_indicator measurableSet_Ioi]
  congr 1
  ext t
  by_cases ht : 0 < t
  · rw [Set.indicator_of_mem ht, equilibriumPDFReal_def, ite_eq_left ht, hlint,
      ← ENNReal.ofReal_inv_of_pos hmean]
    have hpre : (μ.map Real.toNNReal) {u | t < (u : ℝ)} = μ (Set.Ioi t) := by
      have hm : MeasurableSet {u : ℝ≥0 | t < (u : ℝ)} :=
        measurableSet_lt measurable_const measurable_coe_nnreal_real
      rw [Measure.map_apply measurable_real_toNNReal hm]
      congr 1; ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
      exact ⟨fun h ↦ by
        by_contra hx
        rcases le_or_gt x 0 with hx0 | hx0
        · rw [Real.toNNReal_of_nonpos hx0, NNReal.coe_zero] at h; linarith
        · rw [Real.coe_toNNReal x hx0.le] at h; exact hx h,
        fun hx ↦ by simpa [Real.coe_toNNReal x (ht.trans hx).le] using hx⟩
    rw [hpre, survivalFun_eq_measureReal_Ioi, measureReal_def, div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr hmean.le),
      ENNReal.ofReal_toReal (measure_ne_top μ (Set.Ioi t))]
  · rw [Set.indicator_of_notMem ht, equilibriumPDFReal_def, ite_eq_right ht, ENNReal.ofReal_zero]

/-- On `t ≥ 0`, the survival function of `equilibriumMeasure μ` equals
`(∫ u in Set.Ioi t, survivalFun μ u) / ∫ y, y ∂μ`. -/
theorem survivalFun_equilibriumMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (hmean : 0 < ∫ y, y ∂μ)
    {t : ℝ} (ht : 0 ≤ t) :
    survivalFun (equilibriumMeasure μ) t = (∫ u in Set.Ioi t, survivalFun μ u) / ∫ y, y ∂μ := by
  have ⟨hprob, hwd⟩ := equilibriumMeasure_eq_withDensity_ofReal h0 hint hmean
  rw [survivalFun_eq_measureReal_Ioi, hwd]
  have hint_pdf : IntegrableOn (equilibriumPDFReal μ) (Set.Ioi t) :=
    (TauCeti.Probability.integrable_of_eq_withDensity hwd
      (measurable_equilibriumPDFReal μ).aemeasurable
      (ae_of_all _ fun x ↦ by
        rw [equilibriumPDFReal_def]; split_ifs
        · exact div_nonneg (survivalFun_nonneg μ x) hmean.le
        · exact le_rfl)).integrableOn
  rw [TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ fun x ↦ by
        rw [equilibriumPDFReal_def]; split_ifs
        · exact div_nonneg (survivalFun_nonneg μ x) hmean.le
        · exact le_rfl) measurableSet_Ioi hint_pdf.aemeasurable]
  have hcongr : ∫ x in Set.Ioi t, equilibriumPDFReal μ x =
      ∫ x in Set.Ioi t, survivalFun μ x / ∫ y, y ∂μ :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [equilibriumPDFReal_def, ite_eq_left (ht.trans_lt (mem_Ioi.mp hx))]
  rw [hcongr, integral_div]

/-- Lemma 5 (decreasing hazard / `IsDFR` form): for an integrable `[IsDFR μ]` density `μ` on
`[0, ∞)` with positive mean, `genFailureRate (equilibriumMeasure μ) (equilibriumPDFReal μ) τ₁ τ₂
≤ genFailureRate μ f τ₁ τ₂` for `0 < τ₁ < τ₂` with `(τ₁, τ₂) ∈ intervalDomain μ` and
`ContinuousAt f τ₁`. -/
theorem genFailureRate_equilibriumMeasure_le_of_isDFR {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [IsDFR μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmean : 0 < ∫ y, y ∂μ) {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hdom : (τ₁, τ₂) ∈ intervalDomain μ)
    (hf_cont : ContinuousAt f τ₁) :
    genFailureRate (equilibriumMeasure μ) (equilibriumPDFReal μ) τ₁ τ₂ ≤
      genFailureRate μ f τ₁ τ₂ := by
  have hlt : τ₁ < τ₂ := lt_of_mem_intervalDomain hdom
  have ⟨hprob_e, _⟩ := equilibriumMeasure_eq_withDensity_ofReal h0 hint hmean
  have hd_eq : survivalFun (equilibriumMeasure μ) τ₁ - survivalFun (equilibriumMeasure μ) τ₂ =
      (∫ u in Set.Ioc τ₁ τ₂, survivalFun μ u) / ∫ y, y ∂μ := by
    rw [survivalFun_equilibriumMeasure h0 hint hmean hτ₁.le,
      survivalFun_equilibriumMeasure h0 hint hmean (hτ₁.le.trans hlt.le), ← sub_div]
    congr 1
    rw [← Set.Ioc_union_Ioi_eq_Ioi hlt.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (integrableOn_survivalFun_Ioc μ τ₁ τ₂) (integrableOn_survivalFun_Ioi hint τ₂)]
    ring
  have hS_pos : 0 < ∫ u in Set.Ioc τ₁ τ₂, survivalFun μ u := by
    have hm_pos := dtMrl_pos hdom
    rw [dtMrl_eq_integral_survivalFun_sub hdom] at hm_pos
    have hden := survivalFun_sub_pos_of_mem_intervalDomain hdom
    have h1 := mul_pos hm_pos hden
    rw [div_mul_cancel₀ _ hden.ne'] at h1
    nlinarith [sub_pos.mpr hlt, survivalFun_nonneg μ τ₂]
  have hτ₁_d : HasDerivAt (cdf μ) (f τ₁) τ₁ :=
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ hfm hfnn hf_cont
  have hcross_ae : ∀ᵐ t, t ∈ Set.Ioc τ₁ τ₂ → f t * survivalFun μ τ₁ ≤ f τ₁ * survivalFun μ t := by
    filter_upwards [TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hfnn]
      with t ht_d hmem
    have hle_slope : ∀ δ > 0, (cdf μ (t + δ) - cdf μ t) / δ * survivalFun μ τ₁ ≤
        (cdf μ (τ₁ + δ) - cdf μ τ₁) / δ * survivalFun μ t := fun δ hδ ↦ by
      have hdfr := survivalFun_mul_le_add_mul μ hτ₁.le hmem.1.le hδ.le
      simp only [survivalFun_def] at hdfr ⊢
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ]
      linarith
    have ht_lim : Tendsto (fun δ ↦ (cdf μ (t + δ) - cdf μ t) / δ * survivalFun μ τ₁)
        (𝓝[>] (0 : ℝ)) (𝓝 (f t * survivalFun μ τ₁)) := by
      have h1 : Tendsto (fun δ ↦ δ⁻¹ • (cdf μ (t + δ) - cdf μ t)) (𝓝[>] 0) (𝓝 (f t)) :=
        ht_d.tendsto_slope_zero_right
      exact (h1.congr fun δ ↦ by rw [smul_eq_mul, inv_mul_eq_div]).mul_const _
    have hτ₁_lim : Tendsto (fun δ ↦ (cdf μ (τ₁ + δ) - cdf μ τ₁) / δ * survivalFun μ t)
        (𝓝[>] (0 : ℝ)) (𝓝 (f τ₁ * survivalFun μ t)) := by
      have h1 : Tendsto (fun δ ↦ δ⁻¹ • (cdf μ (τ₁ + δ) - cdf μ τ₁)) (𝓝[>] 0) (𝓝 (f τ₁)) :=
        hτ₁_d.tendsto_slope_zero_right
      exact (h1.congr fun δ ↦ by rw [smul_eq_mul, inv_mul_eq_div]).mul_const _
    exact le_of_tendsto_of_tendsto ht_lim hτ₁_lim
      (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ hle_slope δ hδ)
  have hif : IntegrableOn f (Set.Ioc τ₁ τ₂) :=
    (TauCeti.Probability.integrable_of_eq_withDensity hμ hfm hfnn).integrableOn
  have hint_cross : (∫ t in Set.Ioc τ₁ τ₂, f t) * survivalFun μ τ₁ ≤
      f τ₁ * ∫ t in Set.Ioc τ₁ τ₂, survivalFun μ t := by
    rw [← integral_mul_const, ← integral_const_mul]
    exact setIntegral_mono_ae_restrict (hif.mul_const _)
      ((integrableOn_survivalFun_Ioc μ τ₁ τ₂).const_mul _)
      ((ae_restrict_iff' measurableSet_Ioc).mpr hcross_ae)
  have hdif_eq : survivalFun μ τ₁ - survivalFun μ τ₂ = ∫ t in Set.Ioc τ₁ τ₂, f t := by
    rw [survivalFun_def, survivalFun_def, sub_sub_sub_cancel_left,
      TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hμ hfm hfnn τ₁ τ₂,
      intervalIntegral.integral_of_le hlt.le]
  rw [genFailureRate_def, genFailureRate_def, equilibriumPDFReal_def, ite_eq_left hτ₁, hd_eq]
  have hSμ := survivalFun_sub_pos_of_mem_intervalDomain hdom
  rw [div_div_div_cancel_right₀ hmean.ne', div_le_div_iff₀ hS_pos hSμ, hdif_eq]
  simpa only [mul_comm] using hint_cross

/-- Lemma 5 (increasing hazard / `IsIFR` form): for an integrable `[IsIFR μ]` density `μ` on
`[0, ∞)` with positive mean, `genFailureRate μ f τ₁ τ₂ ≤ genFailureRate (equilibriumMeasure μ)
(equilibriumPDFReal μ) τ₁ τ₂` for `0 < τ₁ < τ₂` with `(τ₁, τ₂) ∈ intervalDomain μ` and
`ContinuousAt f τ₁`. -/
theorem le_genFailureRate_equilibriumMeasure_of_isIFR {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [IsIFR μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmean : 0 < ∫ y, y ∂μ) {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hdom : (τ₁, τ₂) ∈ intervalDomain μ)
    (hf_cont : ContinuousAt f τ₁) :
    genFailureRate μ f τ₁ τ₂ ≤
      genFailureRate (equilibriumMeasure μ) (equilibriumPDFReal μ) τ₁ τ₂ := by
  have hlt : τ₁ < τ₂ := lt_of_mem_intervalDomain hdom
  have ⟨hprob_e, _⟩ := equilibriumMeasure_eq_withDensity_ofReal h0 hint hmean
  have hd_eq : survivalFun (equilibriumMeasure μ) τ₁ - survivalFun (equilibriumMeasure μ) τ₂ =
      (∫ u in Set.Ioc τ₁ τ₂, survivalFun μ u) / ∫ y, y ∂μ := by
    rw [survivalFun_equilibriumMeasure h0 hint hmean hτ₁.le,
      survivalFun_equilibriumMeasure h0 hint hmean (hτ₁.le.trans hlt.le), ← sub_div]
    congr 1
    rw [← Set.Ioc_union_Ioi_eq_Ioi hlt.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (integrableOn_survivalFun_Ioc μ τ₁ τ₂) (integrableOn_survivalFun_Ioi hint τ₂)]
    ring
  have hS_pos : 0 < ∫ u in Set.Ioc τ₁ τ₂, survivalFun μ u := by
    have hm_pos := dtMrl_pos hdom
    rw [dtMrl_eq_integral_survivalFun_sub hdom] at hm_pos
    have hden := survivalFun_sub_pos_of_mem_intervalDomain hdom
    have h1 := mul_pos hm_pos hden
    rw [div_mul_cancel₀ _ hden.ne'] at h1
    nlinarith [sub_pos.mpr hlt, survivalFun_nonneg μ τ₂]
  have hτ₁_d : HasDerivAt (cdf μ) (f τ₁) τ₁ :=
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ hfm hfnn hf_cont
  have hcross_ae : ∀ᵐ t, t ∈ Set.Ioc τ₁ τ₂ → f τ₁ * survivalFun μ t ≤ f t * survivalFun μ τ₁ := by
    filter_upwards [TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hfnn]
      with t ht_d hmem
    have hle_slope : ∀ δ > 0, (cdf μ (τ₁ + δ) - cdf μ τ₁) / δ * survivalFun μ t ≤
        (cdf μ (t + δ) - cdf μ t) / δ * survivalFun μ τ₁ := fun δ hδ ↦ by
      have hifr := survivalFun_add_mul_le μ hτ₁.le hmem.1.le hδ.le
      simp only [survivalFun_def] at hifr ⊢
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ]
      linarith
    have ht_lim : Tendsto (fun δ ↦ (cdf μ (t + δ) - cdf μ t) / δ * survivalFun μ τ₁)
        (𝓝[>] (0 : ℝ)) (𝓝 (f t * survivalFun μ τ₁)) := by
      have h1 : Tendsto (fun δ ↦ δ⁻¹ • (cdf μ (t + δ) - cdf μ t)) (𝓝[>] 0) (𝓝 (f t)) :=
        ht_d.tendsto_slope_zero_right
      exact (h1.congr fun δ ↦ by rw [smul_eq_mul, inv_mul_eq_div]).mul_const _
    have hτ₁_lim : Tendsto (fun δ ↦ (cdf μ (τ₁ + δ) - cdf μ τ₁) / δ * survivalFun μ t)
        (𝓝[>] (0 : ℝ)) (𝓝 (f τ₁ * survivalFun μ t)) := by
      have h1 : Tendsto (fun δ ↦ δ⁻¹ • (cdf μ (τ₁ + δ) - cdf μ τ₁)) (𝓝[>] 0) (𝓝 (f τ₁)) :=
        hτ₁_d.tendsto_slope_zero_right
      exact (h1.congr fun δ ↦ by rw [smul_eq_mul, inv_mul_eq_div]).mul_const _
    exact le_of_tendsto_of_tendsto hτ₁_lim ht_lim
      (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ hle_slope δ hδ)
  have hif : IntegrableOn f (Set.Ioc τ₁ τ₂) :=
    (TauCeti.Probability.integrable_of_eq_withDensity hμ hfm hfnn).integrableOn
  have hint_cross : f τ₁ * ∫ t in Set.Ioc τ₁ τ₂, survivalFun μ t ≤
      (∫ t in Set.Ioc τ₁ τ₂, f t) * survivalFun μ τ₁ := by
    rw [← integral_const_mul, ← integral_mul_const]
    exact setIntegral_mono_ae_restrict ((integrableOn_survivalFun_Ioc μ τ₁ τ₂).const_mul _)
      (hif.mul_const _) ((ae_restrict_iff' measurableSet_Ioc).mpr hcross_ae)
  have hdif_eq : survivalFun μ τ₁ - survivalFun μ τ₂ = ∫ t in Set.Ioc τ₁ τ₂, f t := by
    rw [survivalFun_def, survivalFun_def, sub_sub_sub_cancel_left,
      TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hμ hfm hfnn τ₁ τ₂,
      intervalIntegral.integral_of_le hlt.le]
  rw [genFailureRate_def, genFailureRate_def, equilibriumPDFReal_def, ite_eq_left hτ₁, hd_eq]
  have hSμ := survivalFun_sub_pos_of_mem_intervalDomain hdom
  rw [div_div_div_cancel_right₀ hmean.ne', div_le_div_iff₀ hSμ hS_pos, hdif_eq]
  simpa only [mul_comm] using hint_cross

end EquilibriumAndLemma5

end Papers.arxiv_2603_16037
