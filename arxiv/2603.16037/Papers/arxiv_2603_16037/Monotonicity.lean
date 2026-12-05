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

public import Papers.arxiv_2603_16037.Bounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Cdf
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Monotonicity Classes and Further Bounds for CRIE (Section 5)

Formalization of Section 5 (Definition 5, eqs (43)–(49), Theorems 9 and 11, Propositions 10–11,
Corollaries 7–9, Example 3 with Figures 5.1–5.2, and Remark 9) of Chadjiconstantinidis and Bozikas
(`arXiv:2603.16037`; Theorem 10 is formalized in `MonotonicityMaps.lean`).

## Main declarations

- `IsICRIEOn`, `IsDCRIEOn`, `IsICRIE`, `IsDCRIE`: Definition 5 monotonicity classes.
- `hasDerivAt_crie_left`, `isDCRIEOn_iff_crie_le_dtMrl`, `isICRIEOn_iff_dtMrl_le_crie`,
  `isDCRIE_iff_crie_le_dtMrl`, `isDCRIE_of_Iio_cutoff_and_crie_le`: eq (43) and Theorem 9.
- `crie_le_dtMrl_of_antitoneOn_dtMrl`, `isDCRIEOn_of_antitoneOn_dtMrl`,
  `isDCRIE_of_antitoneOn_dtMrl` (requiring no boundary differentiability), `isDCRIE_expMeasure`,
  `antitoneOn_dtMrl_betaMeasure_one`, `isDCRIE_betaMeasure_one`, `fig51_betaMeasure_one`,
  `fig52_expMeasure`: Corollary 7 and Example 3 / Figures 5.1–5.2.
- `prop10_of_monotoneOn_genFailureRate`, `isDCRIEOn_of_monotoneOn_genFailureRate`,
  `corollary8_dcre_of_isDFR`, `corollary8_dcre_of_isIFR`, `corollary8_cre_of_isDFR`,
  `corollary8_cre_of_isIFR`, `remark9_expMeasure`: Proposition 10, Corollary 8, Remark 9.
- `isDCRIEOn_map_affine`, `isICRIEOn_map_affine`, `isDCRIE_map_affine`,
  `dtMrl_sub_crie_eq_integral`: Corollary 9 (local forms and global `IsDCRIE` closure), Prop 11.
- `crie_le_sub`, `tendsto_crie_nhdsLT_eq_zero`, `tendsto_dtMrl_nhdsLT_eq_zero`: corrected Theorem 11
  left-hand limit.

## Source correspondence

- Section 5 (`arXiv:2603.16037`, Definition 5, Theorems 9 and 11, Propositions 10–11,
  Corollaries 7–9, Example 3, Figures 5.1–5.2, Remark 9, eqs (43)–(49)).

## Mathematical notes

Proposition 10's decreasing-$h_{X,1}$ branch on $[\tau_1, \tau_2)$ and global `IsICRIE` are
vacuous for continuous laws (`Errata.lean`), so Corollary 9's global `IsICRIE` branch is omitted as
vacuously dependent on global `IsICRIE` (with local `isICRIEOn_map_affine` proved); Theorem 10
requires increasing concave rather than convex $\varphi$ (`MonotonicityMaps.lean`,
`ErrataMonotonicity.lean`); and Theorem 11 / Corollary 10 miscompute $\lim_{\tau_1 \to \tau_2} H
= 1 / h_{X,1}$ instead of $0$, falsifying the $1 / h_{X,1}$ bounds (`ErrataMonotonicity.lean`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_16037

/-! ### Definition 5: ICRIE and DCRIE classes -/
section Definition5
/-- Local increasing CRIE on `D ⊆ ℝ` at fixed `τ₂`. -/
def IsICRIEOn (μ : Measure ℝ) (D : Set ℝ) (τ₂ : ℝ) : Prop :=
  MonotoneOn (fun τ₁ ↦ crie μ τ₁ τ₂) D
/-- Definitional expansion of `IsICRIEOn`. -/
theorem isICRIEOn_def (μ : Measure ℝ) (D : Set ℝ) (τ₂ : ℝ) :
    IsICRIEOn μ D τ₂ ↔ MonotoneOn (fun τ₁ ↦ crie μ τ₁ τ₂) D := Iff.rfl
/-- Characterization of `IsICRIEOn`. -/
@[simp, grind =] theorem isICRIEOn_iff {μ : Measure ℝ} {D : Set ℝ} {τ₂ : ℝ} :
    IsICRIEOn μ D τ₂ ↔ MonotoneOn (fun τ₁ ↦ crie μ τ₁ τ₂) D := Iff.rfl
/-- Local decreasing CRIE on `D ⊆ ℝ` at fixed `τ₂`. -/
def IsDCRIEOn (μ : Measure ℝ) (D : Set ℝ) (τ₂ : ℝ) : Prop :=
  AntitoneOn (fun τ₁ ↦ crie μ τ₁ τ₂) D
/-- Definitional expansion of `IsDCRIEOn`. -/
theorem isDCRIEOn_def (μ : Measure ℝ) (D : Set ℝ) (τ₂ : ℝ) :
    IsDCRIEOn μ D τ₂ ↔ AntitoneOn (fun τ₁ ↦ crie μ τ₁ τ₂) D := Iff.rfl
/-- Characterization of `IsDCRIEOn`. -/
@[simp, grind =] theorem isDCRIEOn_iff {μ : Measure ℝ} {D : Set ℝ} {τ₂ : ℝ} :
    IsDCRIEOn μ D τ₂ ↔ AntitoneOn (fun τ₁ ↦ crie μ τ₁ τ₂) D := Iff.rfl
/-- Global increasing CRIE (Definition 5). -/
def IsICRIE (μ : Measure ℝ) : Prop :=
  ∀ τ₂ : ℝ, MonotoneOn (fun τ₁ ↦ crie μ τ₁ τ₂) {τ₁ | (τ₁, τ₂) ∈ intervalDomain μ}
/-- Definitional expansion of `IsICRIE`. -/
theorem isICRIE_def (μ : Measure ℝ) : IsICRIE μ ↔
    ∀ τ₂ : ℝ, MonotoneOn (fun τ₁ ↦ crie μ τ₁ τ₂) {τ₁ | (τ₁, τ₂) ∈ intervalDomain μ} := Iff.rfl
/-- Characterization of `IsICRIE`. -/
@[grind =] theorem isICRIE_iff {μ : Measure ℝ} : IsICRIE μ ↔
    ∀ τ₂ : ℝ, MonotoneOn (fun τ₁ ↦ crie μ τ₁ τ₂) {τ₁ | (τ₁, τ₂) ∈ intervalDomain μ} := Iff.rfl
/-- Global decreasing CRIE (Definition 5). -/
def IsDCRIE (μ : Measure ℝ) : Prop :=
  ∀ τ₂ : ℝ, AntitoneOn (fun τ₁ ↦ crie μ τ₁ τ₂) {τ₁ | (τ₁, τ₂) ∈ intervalDomain μ}
/-- Definitional expansion of `IsDCRIE`. -/
theorem isDCRIE_def (μ : Measure ℝ) : IsDCRIE μ ↔
    ∀ τ₂ : ℝ, AntitoneOn (fun τ₁ ↦ crie μ τ₁ τ₂) {τ₁ | (τ₁, τ₂) ∈ intervalDomain μ} := Iff.rfl
/-- Characterization of `IsDCRIE`. -/
@[grind =] theorem isDCRIE_iff {μ : Measure ℝ} : IsDCRIE μ ↔
    ∀ τ₂ : ℝ, AntitoneOn (fun τ₁ ↦ crie μ τ₁ τ₂) {τ₁ | (τ₁, τ₂) ∈ intervalDomain μ} := Iff.rfl
/-- `IsICRIE μ` restricts to `IsICRIEOn μ D τ₂` on any subset `D` of the domain slice. -/
theorem isICRIEOn_of_isICRIE {μ : Measure ℝ} (h : IsICRIE μ) {D : Set ℝ} {τ₂ : ℝ}
    (hD : D ⊆ {τ₁ | (τ₁, τ₂) ∈ intervalDomain μ}) : IsICRIEOn μ D τ₂ := (h τ₂).mono hD
/-- `IsDCRIE μ` restricts to `IsDCRIEOn μ D τ₂` on any subset `D` of the domain slice. -/
theorem isDCRIEOn_of_isDCRIE {μ : Measure ℝ} (h : IsDCRIE μ) {D : Set ℝ} {τ₂ : ℝ}
    (hD : D ⊆ {τ₁ | (τ₁, τ₂) ∈ intervalDomain μ}) : IsDCRIEOn μ D τ₂ := (h τ₂).mono hD
end Definition5

/-! ### Derivative identity (eq (43)) and Theorem 9 -/
section Theorem9
private lemma nonneg_of_hasDerivAt_mono {g : ℝ → ℝ} (hg : Monotone g) {g' t : ℝ}
    (hd : HasDerivAt g g' t) : 0 ≤ g' := ge_of_tendsto hd.tendsto_slope_zero_right
  (eventually_of_mem self_mem_nhdsWithin fun _ h ↦ mul_nonneg (inv_nonneg.mpr (mem_Ioi.mp h).le)
    (sub_nonneg.mpr (hg (le_add_of_nonneg_right (mem_Ioi.mp h).le))))
private lemma intervalIntegrable_negMulLog_sub (μ : Measure ℝ) (a b τ₂ : ℝ) :
    IntervalIntegrable (fun x ↦ negMulLog (survivalFun μ x - survivalFun μ τ₂)) volume a b := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_negMulLog.continuousOn
  refine ⟨?_, ?_⟩ <;> exact (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C)).mono'
    (continuous_negMulLog.measurable.comp
      ((measurable_survivalFun μ).sub_const _)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ hC _
      ⟨by linarith [survivalFun_nonneg μ x, survivalFun_le_one μ τ₂],
       by linarith [survivalFun_le_one μ x, survivalFun_nonneg μ τ₂]⟩)
private lemma crie_eq_dtMrl_mul_log_add_div {μ : Measure ℝ} [IsProbabilityMeasure μ] {s τ₂ : ℝ}
    (hs : (s, τ₂) ∈ intervalDomain μ) : crie μ s τ₂ = dtMrl μ s τ₂ * log (survivalFun μ s -
      survivalFun μ τ₂) + (∫ x in s..τ₂, negMulLog (survivalFun μ x - survivalFun μ τ₂)) /
      (survivalFun μ s - survivalFun μ τ₂) := by
  rw [crie_eq_dtMrl_mul_log_sub hs, sub_eq_add_neg, add_right_inj, ← integral_neg,
    intervalIntegral.integral_of_le (lt_of_mem_intervalDomain hs).le, ← integral_div]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by simp [negMulLog_def]; ring
/-- Eq (43): $\partial_t H(X; t, \tau_2) =
h_{X,1}(t, \tau_2)\bigl(H(X; t, \tau_2) - m_{X,1}(t, \tau_2)\bigr)$. -/
theorem hasDerivAt_crie_left {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {t τ₂ : ℝ}
    (h : (t, τ₂) ∈ intervalDomain μ) (hderiv : HasDerivAt (cdf μ) (f t) t) : HasDerivAt
      (fun s ↦ crie μ s τ₂) (genFailureRate μ f t τ₂ * (crie μ t τ₂ - dtMrl μ t τ₂)) t := by
  have hDp := survivalFun_sub_pos_of_mem_intervalDomain h
  let D s := survivalFun μ s - survivalFun μ τ₂
  have hev : (fun s ↦ crie μ s τ₂) =ᶠ[𝓝 t] fun s ↦ dtMrl μ s τ₂ * log (D s) +
      (∫ x in s..τ₂, negMulLog (D x)) / D s := (hderiv.continuousAt.eventually (Iio_mem_nhds
    (mem_intervalDomain_iff.mp h))).mono fun _ hs ↦ crie_eq_dtMrl_mul_log_add_div
    (mem_intervalDomain_iff.mpr hs)
  have hDd : HasDerivAt D (-f t) t := (((hasDerivAt_const t (1 - survivalFun μ τ₂)).sub
    hderiv).congr_of_eventuallyEq (Eventually.of_forall (fun _ ↦ by
      dsimp only [Pi.sub_apply, D]; rw [survivalFun_def]; ring))).congr_deriv (by ring)
  have hGd : HasDerivAt (fun s ↦ ∫ x in s..τ₂, negMulLog (D x)) (-negMulLog (D t)) t :=
    intervalIntegral.integral_hasDerivAt_left (intervalIntegrable_negMulLog_sub μ t τ₂ τ₂)
      (continuous_negMulLog.measurable.comp ((measurable_survivalFun μ).sub_const
        _)).stronglyMeasurable.stronglyMeasurableAtFilter
      (continuous_negMulLog.continuousAt.comp hDd.continuousAt)
  refine ((((hasDerivAt_dtMrl_left h hderiv.continuousAt hderiv).mul (hDd.log hDp.ne')).add
    (hGd.div hDd hDp.ne')).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hev.eq_of_nhds, genFailureRate_def]; simp only [negMulLog_def, D]
  field_simp [hDp.ne']; ring
private lemma continuousOn_survivalFun_sub {μ : Measure ℝ} {D : Set ℝ} (τ₂ : ℝ)
    (hc : ContinuousOn (cdf μ) D) : ContinuousOn (fun s ↦ survivalFun μ s - survivalFun μ τ₂) D :=
  ((continuousOn_const (c := 1 - survivalFun μ τ₂)).sub hc).congr fun _ _ ↦ by
    dsimp only [Pi.sub_apply]; rw [survivalFun_def]; ring
private lemma continuousOn_dtMrl_left {μ : Measure ℝ} [IsProbabilityMeasure μ] {D : Set ℝ}
    {τ₂ : ℝ} (hD : ∀ t ∈ D, (t, τ₂) ∈ intervalDomain μ) (hc : ContinuousOn (cdf μ) D) :
    ContinuousOn (fun s ↦ dtMrl μ s τ₂) D := by
  have hi a b : IntervalIntegrable (fun x ↦ survivalFun μ x - survivalFun μ τ₂) volume a b :=
    ⟨(integrableOn_survivalFun_Ioc μ _ _).sub (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
     (integrableOn_survivalFun_Ioc μ _ _).sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))⟩
  refine (((intervalIntegral.continuous_primitive hi τ₂).neg.continuousOn.div
    (continuousOn_survivalFun_sub τ₂ hc) fun s hs ↦ (survivalFun_sub_pos_of_mem_intervalDomain
    (hD s hs)).ne')).congr fun s hs ↦ ?_
  dsimp only [Pi.div_apply, Pi.neg_apply]; rw [dtMrl_eq_integral_ratio (hD s hs), integral_div,
    ← intervalIntegral.integral_of_le (lt_of_mem_intervalDomain (hD s hs)).le,
    intervalIntegral.integral_symm τ₂ s]
private lemma continuousOn_crie_left {μ : Measure ℝ} [IsProbabilityMeasure μ] {D : Set ℝ} {τ₂ : ℝ}
    (hD : ∀ t ∈ D, (t, τ₂) ∈ intervalDomain μ) (hc : ContinuousOn (cdf μ) D) :
    ContinuousOn (fun s ↦ crie μ s τ₂) D :=
  let hne s (hs : s ∈ D) := (survivalFun_sub_pos_of_mem_intervalDomain (hD s hs)).ne'
  (((continuousOn_dtMrl_left hD hc).mul ((continuousOn_survivalFun_sub τ₂ hc).log hne)).add
    ((intervalIntegral.continuous_primitive (fun a b ↦ intervalIntegrable_negMulLog_sub μ a b τ₂)
      τ₂).neg.continuousOn.div (continuousOn_survivalFun_sub τ₂ hc) hne)).congr fun s hs ↦ by
    dsimp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.neg_apply]
    rw [crie_eq_dtMrl_mul_log_add_div (hD s hs), intervalIntegral.integral_symm τ₂ s]
/-- Theorem 9 (sufficient DCRIE direction): on convex `D`, `crie ≤ dtMrl` implies `IsDCRIEOn`. -/
theorem antitoneOn_crie_left_of_crie_le_dtMrl {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {D : Set ℝ} {τ₂ : ℝ} (hD_conv : Convex ℝ D)
    (hD : ∀ t ∈ D, (t, τ₂) ∈ intervalDomain μ) (hcont : ContinuousOn (cdf μ) D)
    (hderiv : ∀ t ∈ interior D, HasDerivAt (cdf μ) (f t) t)
    (hle : ∀ t ∈ interior D, crie μ t τ₂ ≤ dtMrl μ t τ₂) : IsDCRIEOn μ D τ₂ :=
  antitoneOn_of_hasDerivWithinAt_nonpos hD_conv (continuousOn_crie_left hD hcont)
    (fun t ht ↦ (hasDerivAt_crie_left (hD t (interior_subset ht)) (hderiv t ht)).hasDerivWithinAt)
    fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (genFailureRate_nonneg (hD t (interior_subset ht))
      (nonneg_of_hasDerivAt_mono (monotone_cdf μ) (hderiv t ht))) (sub_nonpos.mpr (hle t ht))
/-- Theorem 9 (sufficient ICRIE direction): on convex `D`, `dtMrl ≤ crie` implies `IsICRIEOn`. -/
theorem monotoneOn_crie_left_of_dtMrl_le_crie {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {D : Set ℝ} {τ₂ : ℝ} (hD_conv : Convex ℝ D)
    (hD : ∀ t ∈ D, (t, τ₂) ∈ intervalDomain μ) (hcont : ContinuousOn (cdf μ) D)
    (hderiv : ∀ t ∈ interior D, HasDerivAt (cdf μ) (f t) t)
    (hle : ∀ t ∈ interior D, dtMrl μ t τ₂ ≤ crie μ t τ₂) : IsICRIEOn μ D τ₂ :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD_conv (continuousOn_crie_left hD hcont)
    (fun t ht ↦ (hasDerivAt_crie_left (hD t (interior_subset ht)) (hderiv t ht)).hasDerivWithinAt)
    fun t ht ↦ mul_nonneg (genFailureRate_nonneg (hD t (interior_subset ht))
      (nonneg_of_hasDerivAt_mono (monotone_cdf μ) (hderiv t ht))) (sub_nonneg.mpr (hle t ht))
private lemma crie_nhdsGT_mem {D : Set ℝ} {t b : ℝ} (htb : t < b) (hsub : Ico t b ⊆ D) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ t ∈ D ∧ t + h ∈ D ∧ t ≤ t + h :=
  eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.mpr htb)) fun _ hh ↦
    ⟨hh.1, hsub ⟨le_rfl, htb⟩, hsub ⟨by linarith [hh.1], by linarith [hh.2]⟩, by linarith [hh.1]⟩
/-- Theorem 9 (necessary DCRIE direction): `IsDCRIEOn` and `0 < f t` give `crie ≤ dtMrl`. -/
theorem crie_le_dtMrl_of_antitoneOn_crie_left {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {D : Set ℝ} {t b τ₂ : ℝ} (htb : t < b) (hsub : Ico t b ⊆ D)
    (ht_dom : (t, τ₂) ∈ intervalDomain μ) (hderiv : HasDerivAt (cdf μ) (f t) t)
    (hf_pos : 0 < f t) (hanti : IsDCRIEOn μ D τ₂) : crie μ t τ₂ ≤ dtMrl μ t τ₂ := by
  linarith [nonpos_of_mul_nonpos_right (le_of_tendsto (hasDerivAt_crie_left ht_dom
    hderiv).tendsto_slope_zero_right ((crie_nhdsGT_mem htb hsub).mono fun h hh ↦ smul_eq_mul h⁻¹ _
      ▸ mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh.1.le) (sub_nonpos.mpr (hanti hh.2.1
      hh.2.2.1 hh.2.2.2)))) (genFailureRate_def μ f t τ₂ ▸ div_pos hf_pos
    (survivalFun_sub_pos_of_mem_intervalDomain ht_dom))]
/-- Theorem 9 (necessary ICRIE direction): `IsICRIEOn` and `0 < f t` give `dtMrl ≤ crie`. -/
theorem dtMrl_le_crie_of_monotoneOn_crie_left {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {D : Set ℝ} {t b τ₂ : ℝ} (htb : t < b) (hsub : Ico t b ⊆ D)
    (ht_dom : (t, τ₂) ∈ intervalDomain μ) (hderiv : HasDerivAt (cdf μ) (f t) t)
    (hf_pos : 0 < f t) (hmono : IsICRIEOn μ D τ₂) : dtMrl μ t τ₂ ≤ crie μ t τ₂ := by
  linarith [nonneg_of_mul_nonneg_right (ge_of_tendsto (hasDerivAt_crie_left ht_dom
    hderiv).tendsto_slope_zero_right ((crie_nhdsGT_mem htb hsub).mono fun h hh ↦ smul_eq_mul h⁻¹ _
      ▸ mul_nonneg (inv_nonneg.mpr hh.1.le) (sub_nonneg.mpr (hmono hh.2.1 hh.2.2.1 hh.2.2.2))))
    (genFailureRate_def μ f t τ₂ ▸ div_pos hf_pos (survivalFun_sub_pos_of_mem_intervalDomain
      ht_dom))]
/-- Theorem 9 (local DCRIE equivalence). -/
theorem isDCRIEOn_iff_crie_le_dtMrl {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {D : Set ℝ} {τ₂ : ℝ} (hD_conv : Convex ℝ D)
    (hD_ro : ∀ t ∈ D, ∃ b > t, Ico t b ⊆ D) (hD : ∀ t ∈ D, (t, τ₂) ∈ intervalDomain μ)
    (hcont : ContinuousOn (cdf μ) D) (hderiv : ∀ t ∈ D, HasDerivAt (cdf μ) (f t) t)
    (hf_pos : ∀ t ∈ D, 0 < f t) : IsDCRIEOn μ D τ₂ ↔ ∀ t ∈ D, crie μ t τ₂ ≤ dtMrl μ t τ₂ :=
  ⟨fun h t ht ↦ let ⟨_, htb, hs⟩ := hD_ro t ht
    crie_le_dtMrl_of_antitoneOn_crie_left htb hs (hD t ht) (hderiv t ht) (hf_pos t ht) h,
   fun h ↦ antitoneOn_crie_left_of_crie_le_dtMrl hD_conv hD hcont
    (fun t ht ↦ hderiv t (interior_subset ht)) fun t ht ↦ h t (interior_subset ht)⟩
/-- Theorem 9 (local ICRIE equivalence). -/
theorem isICRIEOn_iff_dtMrl_le_crie {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {D : Set ℝ} {τ₂ : ℝ} (hD_conv : Convex ℝ D)
    (hD_ro : ∀ t ∈ D, ∃ b > t, Ico t b ⊆ D) (hD : ∀ t ∈ D, (t, τ₂) ∈ intervalDomain μ)
    (hcont : ContinuousOn (cdf μ) D) (hderiv : ∀ t ∈ D, HasDerivAt (cdf μ) (f t) t)
    (hf_pos : ∀ t ∈ D, 0 < f t) : IsICRIEOn μ D τ₂ ↔ ∀ t ∈ D, dtMrl μ t τ₂ ≤ crie μ t τ₂ :=
  ⟨fun h t ht ↦ let ⟨_, htb, hs⟩ := hD_ro t ht
    dtMrl_le_crie_of_monotoneOn_crie_left htb hs (hD t ht) (hderiv t ht) (hf_pos t ht) h,
   fun h ↦ monotoneOn_crie_left_of_dtMrl_le_crie hD_conv hD hcont
    (fun t ht ↦ hderiv t (interior_subset ht)) fun t ht ↦ h t (interior_subset ht)⟩
private lemma measure_Iic_eq_zero_of_Iio {μ : Measure ℝ} [NullSingletonClass μ] {c : ℝ}
    (hc : μ (Iio c) = 0) : μ (Iic c) = 0 := by rw [← Iio_union_right, measure_union
  (disjoint_singleton_right.mpr (lt_irrefl c)) (measurableSet_singleton c), hc, measure_singleton,
  add_zero]
private lemma survivalFun_eq_one_of_le_cutoff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {c : ℝ} (hc : μ (Iio c) = 0) {x : ℝ} (hx : x ≤ c) :
    survivalFun μ x = 1 := survivalFun_eq_one_of_measure_Iic_eq_zero
  (measure_mono_null (Iic_subset_Iic.mpr hx) (measure_Iic_eq_zero_of_Iio hc))
private lemma crie_eq_crie_cutoff_of_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {c : ℝ} (hc : μ (Iio c) = 0) {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ≤ c) :
    crie μ τ₁ τ₂ = crie μ c τ₂ := by
  have hS x (hx : x ≤ c) := survivalFun_eq_one_of_le_cutoff hc hx; have hSc := hS c le_rfl
  by_cases hdom : (c, τ₂) ∈ intervalDomain μ
  · have hint := integrableOn_crie_integrand (mem_intervalDomain_iff.mpr
      ((monotone_cdf μ hτ₁).trans_lt (mem_intervalDomain_iff.mp hdom)))
    rw [crie_def, crie_def, ← Ioc_union_Ioc_eq_Ioc hτ₁ (lt_of_mem_intervalDomain hdom).le,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hint.mono_set
        (Ioc_subset_Ioc_right (lt_of_mem_intervalDomain hdom).le)) (hint.mono_set
        (Ioc_subset_Ioc_left hτ₁)), setIntegral_eq_zero_of_forall_eq_zero (fun x hx ↦ by
          rw [hS x hx.2, hS τ₁ hτ₁, div_self (hSc ▸ survivalFun_sub_pos_of_mem_intervalDomain
            hdom).ne', negMulLog_one]), zero_add]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by rw [hS τ₁ hτ₁, hSc]
  · have hSτ : survivalFun μ τ₂ = 1 := by
      rw [mem_intervalDomain_iff, not_lt] at hdom
      rw [survivalFun_def] at hSc ⊢; linarith [cdf_nonneg μ τ₂]
    simp [crie_def, hS τ₁ hτ₁, hSc, hSτ]
private lemma isDCRIE_of_Iio_cutoff_and_Ico {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {c : ℝ} (hc : μ (Iio c) = 0) (hnonneg : ∀ τ₂,
      AntitoneOn (fun τ₁ ↦ crie μ τ₁ τ₂) {τ₁ | c ≤ τ₁ ∧ (τ₁, τ₂) ∈ intervalDomain μ}) :
    IsDCRIE μ := fun τ₂ t₁ ht₁ t₂ ht₂ ht12 ↦ by
  dsimp only; rcases le_or_gt t₂ c with ht2 | ht2
  · rw [crie_eq_crie_cutoff_of_le hc (ht12.trans ht2), crie_eq_crie_cutoff_of_le hc ht2]
  · have hc_dom : (c, τ₂) ∈ intervalDomain μ := mem_intervalDomain_iff.mpr (by
      have hSc := survivalFun_eq_one_of_le_cutoff hc le_rfl; rw [survivalFun_def] at hSc
      linarith [cdf_nonneg μ t₂, mem_intervalDomain_iff.mp ht₂])
    rcases le_or_gt t₁ c with ht1 | ht1
    · rw [crie_eq_crie_cutoff_of_le hc ht1]; exact hnonneg τ₂ ⟨le_rfl, hc_dom⟩ ⟨ht2.le, ht₂⟩ ht2.le
    · exact hnonneg τ₂ ⟨ht1.le, ht₁⟩ ⟨ht2.le, ht₂⟩ ht12
private lemma convex_intervalDomain_slice (μ : Measure ℝ) (τ₂ : ℝ) :
    Convex ℝ {t | (t, τ₂) ∈ intervalDomain μ} := OrdConnected.convex ⟨fun _ _ _ hy _ hz ↦
  mem_intervalDomain_iff.mpr ((monotone_cdf μ hz.2).trans_lt (mem_intervalDomain_iff.mp hy))⟩
/-- Cutoff criterion for `IsDCRIE`: if `μ (Iio c) = 0`, `cdf μ` is differentiable on `(c, ∞)`,
and `crie μ τ₁ τ₂ ≤ dtMrl μ τ₁ τ₂` for `c < τ₁`, then `IsDCRIE μ`. -/
theorem isDCRIE_of_Iio_cutoff_and_crie_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {c : ℝ} (hc : μ (Iio c) = 0) {g : ℝ → ℝ}
    (hderiv : ∀ t > c, (∃ τ₂, (t, τ₂) ∈ intervalDomain μ) → HasDerivAt (cdf μ) (g t) t)
    (hle : ∀ τ₁ τ₂, c < τ₁ → (τ₁, τ₂) ∈ intervalDomain μ → crie μ τ₁ τ₂ ≤ dtMrl μ τ₁ τ₂) :
    IsDCRIE μ := isDCRIE_of_Iio_cutoff_and_Ico hc fun τ₂ ↦ by
  have hint : interior {t | c ≤ t ∧ (t, τ₂) ∈ intervalDomain μ} ⊆
      {t | c < t ∧ (t, τ₂) ∈ intervalDomain μ} := fun t ht ↦ by
    obtain ⟨_, hst, hs⟩ := Filter.Eventually.exists_lt (mem_interior_iff_mem_nhds.mp ht)
    exact ⟨hs.1.trans_lt hst, (interior_subset ht).2⟩
  exact antitoneOn_crie_left_of_crie_le_dtMrl
    ((convex_Ici c).inter (convex_intervalDomain_slice μ τ₂)) (fun _ ht ↦ ht.2)
    (Measure.continuous_cdf_of_noAtoms μ).continuousOn (fun t ht ↦ hderiv t (hint ht).1
      ⟨τ₂, (hint ht).2⟩) fun t ht ↦ hle t τ₂ (hint ht).1 (hint ht).2
/-- Theorem 9 (global DCRIE equivalence on `[0, ∞)`). -/
theorem isDCRIE_iff_crie_le_dtMrl {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h0 : μ (Iio 0) = 0) {f : ℝ → ℝ} (hderiv : ∀ t > 0, (∃ τ₂, (t, τ₂) ∈ intervalDomain μ) →
      HasDerivAt (cdf μ) (f t) t ∧ 0 < f t) :
    IsDCRIE μ ↔ ∀ τ₁ τ₂, (τ₁, τ₂) ∈ intervalDomain μ → crie μ τ₁ τ₂ ≤ dtMrl μ τ₁ τ₂ := by
  have hcont := Measure.continuous_cdf_of_noAtoms μ
  have hopen τ₂ : IsOpen {s : ℝ | (s, τ₂) ∈ intervalDomain μ} := by
    simpa only [mem_intervalDomain_iff] using isOpen_lt hcont continuous_const
  have h_pos {t τ₂ : ℝ} (ht : 0 < t) (hdom : (t, τ₂) ∈ intervalDomain μ) (ha : IsDCRIE μ) :
      crie μ t τ₂ ≤ dtMrl μ t τ₂ := by
    obtain ⟨ε, _, hball⟩ := Metric.isOpen_iff.mp (hopen τ₂) t hdom
    exact crie_le_dtMrl_of_antitoneOn_crie_left (b := t + ε) (by linarith) (fun s hs ↦ hball
      (by rw [Metric.mem_ball, dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]))
      hdom (hderiv t ht ⟨τ₂, hdom⟩).1 (hderiv t ht ⟨τ₂, hdom⟩).2
      (isDCRIEOn_of_isDCRIE ha Subset.rfl)
  refine ⟨fun hanti τ₁ τ₂ hdom ↦ ?_, fun hle ↦ isDCRIE_of_Iio_cutoff_and_crie_le h0
    (fun t ht h ↦ (hderiv t ht h).1) (fun τ₁ τ₂ _ h ↦ hle τ₁ τ₂ h)⟩
  rcases le_or_gt τ₁ 0 with hτ₁ | hτ₁
  · have hS0 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
    have h0_dom : (0, τ₂) ∈ intervalDomain μ := mem_intervalDomain_iff.mpr (by
      rw [survivalFun_def] at hS0; linarith [cdf_nonneg μ τ₁, mem_intervalDomain_iff.mp hdom])
    have h0_le : crie μ 0 τ₂ ≤ dtMrl μ 0 τ₂ := le_of_tendsto_of_tendsto
      (((continuousOn_crie_left (fun _ hs ↦ hs) hcont.continuousOn).continuousAt
        ((hopen τ₂).mem_nhds h0_dom)).tendsto.mono_left nhdsWithin_le_nhds)
      (((continuousOn_dtMrl_left (fun _ hs ↦ hs) hcont.continuousOn).continuousAt
        ((hopen τ₂).mem_nhds h0_dom)).tendsto.mono_left nhdsWithin_le_nhds)
      ((Eventually.and (mem_nhdsWithin_of_mem_nhds ((hopen τ₂).mem_nhds h0_dom))
        (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)).mono fun _ ht ↦ h_pos ht.2 ht.1 hanti)
    rw [crie_eq_crie_cutoff_of_le h0 hτ₁]; refine h0_le.trans ?_
    rw [dtMrl_eq_integral_ratio h0_dom, dtMrl_eq_integral_ratio hdom]
    exact (setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by
        rw [survivalFun_eq_one_of_le_cutoff h0 hτ₁, hS0]).le.trans (setIntegral_mono_set
      (((integrableOn_survivalFun_Ioc μ τ₁ τ₂).sub (integrableOn_const (hs :=
        measure_Ioc_lt_top.ne))).div_const _) (ae_restrict_of_forall_mem measurableSet_Ioc
          fun _ hx ↦ div_nonneg (sub_nonneg.mpr (antitone_survivalFun μ hx.2))
            (survivalFun_sub_pos_of_mem_intervalDomain hdom).le)
      (Eventually.of_forall (Ioc_subset_Ioc_left hτ₁)))
  · exact h_pos hτ₁ hdom hanti
end Theorem9

/-! ### Corollary 7 and Example 3 (Exponential and Beta distributions) -/
section Corollary7AndExample3
private lemma ae_mem_Ioo_trunc {μ : Measure ℝ} [NullSingletonClass μ] {τ₁ τ₂ : ℝ} :
    ∀ᵐ x ∂(truncIntervalMeasure μ τ₁ τ₂), x ∈ Ioo τ₁ τ₂ := by
  rw [ae_iff, truncIntervalMeasure_def, ProbabilityTheory.cond_apply measurableSet_Ioc]
  exact mul_eq_zero_of_right _ (measure_mono_null
    (fun _ ⟨h1, h2⟩ ↦ le_antisymm h1.2 (not_lt.mp fun h ↦ h2 ⟨h1.1, h⟩)) (measure_singleton τ₂))
private lemma dtMrl_eq_zero_of_not_mem {μ : Measure ℝ} [IsProbabilityMeasure μ] {x τ₂ : ℝ}
    (hx : x ≤ τ₂) (hnot : (x, τ₂) ∉ intervalDomain μ) : dtMrl μ x τ₂ = 0 := by
  rw [dtMrl_def, residualIntervalMeasure_def, truncIntervalMeasure_def, ProbabilityTheory.cond,
    Measure.restrict_eq_zero.mpr (by rw [← measureReal_eq_zero_iff (measure_ne_top μ _),
      Measure.measureReal_Ioc_eq_cdf_sub μ hx, le_antisymm (monotone_cdf μ hx)
      (by rwa [mem_intervalDomain_iff, not_lt] at hnot), sub_self]), smul_zero, Measure.map_zero,
    integral_zero_measure]
private lemma dtMrl_le_sub_of_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {x τ₂ : ℝ}
    (hx : x ≤ τ₂) : 0 ≤ dtMrl μ x τ₂ ∧ dtMrl μ x τ₂ ≤ τ₂ - x := by
  by_cases hdom : (x, τ₂) ∈ intervalDomain μ
  · refine ⟨(dtMrl_pos hdom).le, ?_⟩; rw [dtMrl_eq_integral_ratio hdom]
    have hle := setIntegral_mono_on (((integrableOn_survivalFun_Ioc μ x τ₂).sub
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))).div_const _) (integrableOn_const (hs :=
        measure_Ioc_lt_top.ne)) measurableSet_Ioc fun _ hu ↦ (div_le_one
      (survivalFun_sub_pos_of_mem_intervalDomain hdom)).mpr (sub_le_sub_right
      (antitone_survivalFun μ hu.1.le) _)
    rwa [setIntegral_const, smul_eq_mul, volume_real_Ioc_of_le hx, mul_one] at hle
  · rw [dtMrl_eq_zero_of_not_mem hx hdom]; exact ⟨le_rfl, sub_nonneg.mpr hx⟩
private lemma integrable_dtMrl_trunc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    Integrable (fun x ↦ dtMrl μ x τ₂) (truncIntervalMeasure μ τ₁ τ₂) := by
  let _ := isProbabilityMeasure_truncIntervalMeasure h
  let g x := (∫ t in τ₂..x, survivalFun μ τ₂ - survivalFun μ t) /
    (survivalFun μ x - survivalFun μ τ₂)
  have hi a b : IntervalIntegrable (fun t ↦ survivalFun μ τ₂ - survivalFun μ t) volume a b :=
    ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne)).sub (integrableOn_survivalFun_Ioc μ _ _),
     (integrableOn_const (hs := measure_Ioc_lt_top.ne)).sub (integrableOn_survivalFun_Ioc μ _ _)⟩
  have hgm : Measurable g := (intervalIntegral.continuous_primitive hi τ₂).measurable.div
    ((measurable_survivalFun μ).sub_const _)
  have hae : (fun x ↦ dtMrl μ x τ₂) =ᵐ[truncIntervalMeasure μ τ₁ τ₂] g :=
    ae_mem_Ioo_trunc.mono fun x hx ↦ by
      by_cases hxd : (x, τ₂) ∈ intervalDomain μ
      · dsimp only [g]
        rw [dtMrl_eq_integral_ratio hxd, integral_div, ← intervalIntegral.integral_of_le hx.2.le,
          intervalIntegral.integral_symm τ₂ x, ← intervalIntegral.integral_neg]
        congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      · dsimp only [g]
        rw [dtMrl_eq_zero_of_not_mem hx.2.le hxd, survivalFun_def, survivalFun_def, le_antisymm
          (monotone_cdf μ hx.2.le) (by rwa [mem_intervalDomain_iff, not_lt] at hxd),
          sub_self, div_zero]
  refine ((integrable_const (τ₂ - τ₁)).mono' hgm.aestronglyMeasurable ?_).congr hae.symm
  filter_upwards [hae, ae_mem_Ioo_trunc] with x heq hx
  rw [← heq, norm_of_nonneg (dtMrl_le_sub_of_le (μ := μ) hx.2.le).1]
  linarith [(dtMrl_le_sub_of_le (μ := μ) hx.2.le).2, hx.1]
/-- Corollary 7 (pointwise decreasing-`m_{X,1}` bound): `crie μ τ₁ τ₂ ≤ dtMrl μ τ₁ τ₂`. -/
theorem crie_le_dtMrl_of_antitoneOn_dtMrl {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ)
    (hanti : AntitoneOn (fun x ↦ dtMrl μ x τ₂) (Ico τ₁ τ₂)) :
    crie μ τ₁ τ₂ ≤ dtMrl μ τ₁ τ₂ := by
  have _ := nullSingletonClass_of_eq_withDensity hμ
  have _ := isProbabilityMeasure_truncIntervalMeasure h; rw [crie_eq_integral_dtMrl hμ hfm hfnn h]
  exact (integral_mono_ae (integrable_dtMrl_trunc h) (integrable_const _) (ae_mem_Ioo_trunc.mono
    fun _ hx ↦ hanti ⟨le_rfl, lt_of_mem_intervalDomain h⟩ ⟨hx.1.le, hx.2⟩ hx.1.le)).trans
    (by simp)
/-- Corollary 7 (local DCRIE): antitone `dtMrl μ · τ₂` on `[a, τ₂)` implies `IsDCRIEOn`. -/
theorem isDCRIEOn_of_antitoneOn_dtMrl {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) {a τ₂ : ℝ} (hdom : ∀ t ∈ Ico a τ₂, (t, τ₂) ∈ intervalDomain μ)
    (hderiv : ∀ t ∈ Ioo a τ₂, HasDerivAt (cdf μ) (f t) t)
    (hanti : AntitoneOn (fun x ↦ dtMrl μ x τ₂) (Ico a τ₂)) : IsDCRIEOn μ (Ico a τ₂) τ₂ := by
  have _ := nullSingletonClass_of_eq_withDensity hμ
  refine antitoneOn_crie_left_of_crie_le_dtMrl (convex_Ico a τ₂) hdom
    (Measure.continuous_cdf_of_noAtoms μ).continuousOn (by rwa [interior_Ico]) fun t ht ↦ ?_
  rw [interior_Ico] at ht; exact crie_le_dtMrl_of_antitoneOn_dtMrl hμ hfm hfnn
    (hdom t ⟨ht.1.le, ht.2⟩) (hanti.mono (Ico_subset_Ico_left ht.1.le))
/-- Corollary 7 (global DCRIE): for an absolutely continuous law `μ`, antitone `dtMrl μ · τ₂`
on every domain slice implies `IsDCRIE μ` (requiring no boundary differentiability). -/
theorem isDCRIE_of_antitoneOn_dtMrl {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f)
    (hanti : ∀ τ₂, AntitoneOn (fun x ↦ dtMrl μ x τ₂) {t | (t, τ₂) ∈ intervalDomain μ}) :
    IsDCRIE μ := by
  have _ := nullSingletonClass_of_eq_withDensity hμ
  intro τ₂ t₁ ht₁ t₂ ht₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · rfl
  let D s := survivalFun μ s - survivalFun μ τ₂
  let N s := ∫ x in s..τ₂, D x
  let G s := ∫ x in s..τ₂, negMulLog (D x)
  have hdom_uIcc {s : ℝ} (hs : s ∈ uIcc t₁ t₂) : (s, τ₂) ∈ intervalDomain μ :=
    mem_intervalDomain_iff.mpr ((monotone_cdf μ (uIcc_of_le hlt.le ▸ hs).2).trans_lt
      (mem_intervalDomain_iff.mp ht₂))
  have hD_ne s (hs : s ∈ uIcc t₁ t₂) : D s ≠ 0 :=
    (survivalFun_sub_pos_of_mem_intervalDomain (hdom_uIcc hs)).ne'
  have hcont_cdf : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  have hcont_D : Continuous D :=
    ((continuous_const : Continuous fun _ : ℝ ↦ 1 - survivalFun μ τ₂).sub hcont_cdf).congr
      fun s ↦ by dsimp only [D, Pi.sub_apply]; simp only [survivalFun_def]; ring
  have hN_cont : Continuous N :=
    ((intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ hcont_D.intervalIntegrable a b) τ₂).neg).congr fun s ↦ by
      dsimp only [Pi.neg_apply, N]; rw [intervalIntegral.integral_symm τ₂ s]
  have hAC_N : AbsolutelyContinuousOnInterval N t₁ t₂ :=
    hN_cont.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun s _ ↦ intervalIntegral.integral_hasDerivAt_left
        (hcont_D.intervalIntegrable s τ₂) hcont_D.stronglyMeasurable.stronglyMeasurableAtFilter
        hcont_D.continuousAt) (hcont_D.neg.intervalIntegrable t₁ t₂)
  have hcont_nml : Continuous (fun x ↦ negMulLog (D x)) := continuous_negMulLog.comp hcont_D
  have hG_cont : Continuous G :=
    ((intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ hcont_nml.intervalIntegrable a b) τ₂).neg).congr fun s ↦ by
      dsimp only [Pi.neg_apply, G]; rw [intervalIntegral.integral_symm τ₂ s]
  have hAC_G : AbsolutelyContinuousOnInterval G t₁ t₂ :=
    hG_cont.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun s _ ↦ intervalIntegral.integral_hasDerivAt_left
        (hcont_nml.intervalIntegrable s τ₂) hcont_nml.stronglyMeasurable.stronglyMeasurableAtFilter
        hcont_nml.continuousAt) (hcont_nml.neg.intervalIntegrable t₁ t₂)
  have hAC_D : AbsolutelyContinuousOnInterval D t₁ t₂ :=
    ((LipschitzWith.const (1 - survivalFun μ τ₂)).lipschitzOnWith.absolutelyContinuousOnInterval.sub
      (TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity hμ hfm hfnn t₁
        t₂)).congr fun s _ ↦ by dsimp only [D, Pi.sub_apply]; simp only [survivalFun_def]; ring
  have hAC : AbsolutelyContinuousOnInterval (fun s ↦ crie μ s τ₂) t₁ t₂ :=
    (((hAC_N.div hAC_D hD_ne).mul (hAC_D.log hD_ne)).add (hAC_G.div hAC_D hD_ne)).congr
      fun s hs ↦ by
        have hsd := hdom_uIcc hs
        dsimp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, N, G, D]
        rw [crie_eq_dtMrl_mul_log_add_div hsd, dtMrl_eq_integral_ratio hsd, integral_div,
          intervalIntegral.integral_of_le (lt_of_mem_intervalDomain hsd).le]
  have hae : ∀ᵐ s, s ∈ uIoc t₁ t₂ →
      HasDerivAt (fun u ↦ crie μ u τ₂) (genFailureRate μ f s τ₂ * (crie μ s τ₂ - dtMrl μ s τ₂))
        s ∧ genFailureRate μ f s τ₂ * (crie μ s τ₂ - dtMrl μ s τ₂) ≤ 0 := by
    filter_upwards [TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hfnn, hfnn]
      with s hds hfs hmem
    have hsd := hdom_uIcc (uIoc_subset_uIcc hmem)
    refine ⟨hasDerivAt_crie_left hsd hds, mul_nonpos_of_nonneg_of_nonpos
      (genFailureRate_nonneg hsd hfs) (sub_nonpos.mpr ?_)⟩
    refine crie_le_dtMrl_of_antitoneOn_dtMrl hμ hfm hfnn hsd fun x₁ hx₁ x₂ hx₂ hx12 ↦ ?_
    by_cases hx2d : (x₂, τ₂) ∈ intervalDomain μ
    · exact hanti τ₂ (mem_intervalDomain_iff.mpr ((monotone_cdf μ hx12).trans_lt
        (mem_intervalDomain_iff.mp hx2d))) hx2d hx12
    · dsimp only; rw [dtMrl_eq_zero_of_not_mem hx₂.2.le hx2d]
      exact (dtMrl_le_sub_of_le hx₁.2.le).1
  have heq := hAC.integral_eq_sub_of_ae_hasDerivAt (hae.mono fun _ hs h ↦ (hs h).1)
  rw [← sub_nonpos, ← heq, intervalIntegral.integral_of_le hlt.le]
  exact integral_nonpos_of_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
    (hae.mono fun _ hs h ↦ (hs (uIoc_of_le hlt.le ▸ h)).2))
private lemma expMeasure_eq_withDensity_ofReal {r : ℝ} :
    expMeasure r = volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal r x) := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity]; rfl
private lemma expMeasure_Iio_zero {r : ℝ} : expMeasure r (Iio 0) = 0 :=
  measure_eq_zero_iff_ae_notMem.mpr ((ae_pos_expMeasure r).mono fun _ hx hlt ↦ hx.not_gt hlt)
private lemma exponentialPDFReal_eq_of_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    exponentialPDFReal r x = r * exp (-r * x) := by
  have h := exponentialPDF_of_nonneg (r := r) hx
  rw [exponentialPDF, ENNReal.ofReal_eq_ofReal_iff (exponentialPDFReal_nonneg hr x)
    (mul_nonneg hr.le (exp_pos _).le)] at h; simpa only [neg_mul] using h
private lemma mem_intervalDomain_expMeasure_of_mem_Ico {r τ₂ x : ℝ} (hr : 0 < r)
    (hx : x ∈ Ico 0 τ₂) : (x, τ₂) ∈ intervalDomain (expMeasure r) := by
  rw [mem_intervalDomain_iff, cdf_expMeasure_eq hr, cdf_expMeasure_eq hr, ite_eq_left hx.1,
    ite_eq_left (hx.1.trans hx.2.le)]
  linarith [exp_lt_exp.mpr (by nlinarith [hx.2] : -(r * τ₂) < -(r * x))]
/-- Example 3 (Exponential): `genFailureRate (expMeasure r)` is monotone on `[0, τ₂)`. -/
theorem monotoneOn_genFailureRate_expMeasure {r τ₂ : ℝ} (hr : 0 < r) :
    MonotoneOn (fun x ↦ genFailureRate (expMeasure r) (exponentialPDFReal r) x τ₂) (Ico 0 τ₂) :=
  fun x₁ hx₁ x₂ hx₂ _ ↦ by
    dsimp only; rw [genFailureRate_def, genFailureRate_def,
      survivalFun_expMeasure_of_nonneg hr hx₁.1, survivalFun_expMeasure_of_nonneg hr hx₂.1,
      survivalFun_expMeasure_of_nonneg hr (hx₁.1.trans hx₁.2.le),
      exponentialPDFReal_eq_of_nonneg hr hx₁.1, exponentialPDFReal_eq_of_nonneg hr hx₂.1,
      div_le_div_iff₀ (sub_pos.mpr (exp_lt_exp.mpr (by nlinarith [hx₁.2])))
        (sub_pos.mpr (exp_lt_exp.mpr (by nlinarith [hx₂.2])))]
    nlinarith [exp_le_exp.mpr (by nlinarith : -r * x₂ ≤ -r * x₁), mul_pos hr (exp_pos (-r * τ₂))]
/-- Example 3 (Exponential): `dtMrl (expMeasure r) · τ₂` is antitone on `[0, τ₂)`. -/
theorem antitoneOn_dtMrl_expMeasure {r τ₂ : ℝ} (hr : 0 < r) :
    AntitoneOn (fun x ↦ dtMrl (expMeasure r) x τ₂) (Ico 0 τ₂) :=
  let _ := isProbabilityMeasure_expMeasure hr
  antitoneOn_dtMrl_of_monotoneOn_genFailureRate expMeasure_eq_withDensity_ofReal
    (measurable_exponentialPDFReal r).aemeasurable (ae_of_all _ (exponentialPDFReal_nonneg hr))
    (fun _ hx ↦ mem_intervalDomain_expMeasure_of_mem_Ico hr hx)
    (monotoneOn_genFailureRate_expMeasure hr)
/-- Example 3 (Exponential, local): `expMeasure r` is `IsDCRIEOn` on `[0, τ₂)`. -/
theorem isDCRIEOn_expMeasure {r τ₂ : ℝ} (hr : 0 < r) :
    IsDCRIEOn (expMeasure r) (Ico 0 τ₂) τ₂ := by
  let _ := isProbabilityMeasure_expMeasure hr
  have hem : AEMeasurable (exponentialPDFReal r) volume :=
    (measurable_exponentialPDFReal r).aemeasurable
  exact isDCRIEOn_of_antitoneOn_dtMrl expMeasure_eq_withDensity_ofReal hem
    (ae_of_all _ (exponentialPDFReal_nonneg hr))
    (fun _ hx ↦ mem_intervalDomain_expMeasure_of_mem_Ico hr hx) (fun t ht ↦
      hasDerivAt_cdf_of_eq_withDensity expMeasure_eq_withDensity_ofReal hem
        (ae_of_all _ (exponentialPDFReal_nonneg hr)) (ContinuousAt.congr_of_eventuallyEq
          (by fun_prop) (eventually_of_mem (Ioi_mem_nhds ht.1) fun _ hx ↦
            exponentialPDFReal_eq_of_nonneg hr (mem_Ioi.mp hx).le)))
    (antitoneOn_dtMrl_expMeasure hr)
/-- Example 3 (Exponential, global): every positive-rate exponential distribution is `IsDCRIE`. -/
theorem isDCRIE_expMeasure {r : ℝ} (hr : 0 < r) : IsDCRIE (expMeasure r) :=
  let _ := isProbabilityMeasure_expMeasure hr
  isDCRIE_of_Iio_cutoff_and_Ico expMeasure_Iio_zero fun _ _ ht₁ _ ht₂ ht12 ↦
    isDCRIEOn_expMeasure hr ⟨ht₁.1, lt_of_mem_intervalDomain ht₁.2⟩
      ⟨ht₂.1, lt_of_mem_intervalDomain ht₂.2⟩ ht12
/-- Example 3 (Beta): for `1 ≤ c` and `τ₂ ≤ 1`, `genFailureRate (betaMeasure c 1)` is monotone
on `[0, τ₂)`. -/
theorem monotoneOn_genFailureRate_betaMeasure_one {c τ₂ : ℝ} (hc : 1 ≤ c) (hτ₂ : τ₂ ≤ 1) :
    MonotoneOn (fun x ↦ genFailureRate (betaMeasure c 1) (betaPDFReal c 1) x τ₂) (Ico 0 τ₂) :=
  fun x₁ hx₁ x₂ hx₂ hle ↦ by
    have hc_pos : 0 < c := by linarith
    have hpdf x (hx : x ∈ Ioo (0 : ℝ) 1) : betaPDFReal c 1 x = c * x ^ (c - 1) := by
      rw [betaPDFReal, ite_eq_left ⟨hx.1, hx.2⟩, beta_one_right hc_pos]; simp [rpow_zero]
    dsimp only; rw [genFailureRate_def, genFailureRate_def,
      survivalFun_betaMeasure_one hc_pos hx₁.1 (hx₁.2.le.trans hτ₂),
      survivalFun_betaMeasure_one hc_pos hx₂.1 (hx₂.2.le.trans hτ₂),
      survivalFun_betaMeasure_one hc_pos (hx₁.1.trans hx₁.2.le) hτ₂]
    have hden2 : 0 < (1 - x₂ ^ c) - (1 - τ₂ ^ c) := by linarith [rpow_lt_rpow hx₂.1 hx₂.2 hc_pos]
    rcases hx₁.1.eq_or_lt with rfl | hx₁_pos
    · rw [show betaPDFReal c 1 0 = 0 from by rw [betaPDFReal, ite_eq_right (by simp)], zero_div]
      exact div_nonneg (betaPDFReal_nonneg hc_pos zero_lt_one x₂) hden2.le
    · rw [hpdf x₁ ⟨hx₁_pos, hx₁.2.trans_le hτ₂⟩,
        hpdf x₂ ⟨hx₁_pos.trans_le hle, hx₂.2.trans_le hτ₂⟩]
      exact div_le_div₀ (mul_nonneg hc_pos.le (rpow_nonneg hx₂.1 _)) (mul_le_mul_of_nonneg_left
        (rpow_le_rpow hx₁.1 hle (sub_nonneg.mpr hc)) hc_pos.le) hden2
        (by linarith [rpow_le_rpow hx₁.1 hle hc_pos.le])
private lemma mem_intervalDomain_betaMeasure_one {c τ₂ : ℝ} (hc : 0 < c) (hτ₂ : τ₂ ≤ 1)
    {x : ℝ} (hx : x ∈ Ico 0 τ₂) : (x, τ₂) ∈ intervalDomain (betaMeasure c 1) := by
  rw [mem_intervalDomain_iff, cdf_betaMeasure_one_right hc ⟨hx.1, hx.2.le.trans hτ₂⟩,
    cdf_betaMeasure_one_right hc ⟨hx.1.trans hx.2.le, hτ₂⟩]
  exact rpow_lt_rpow hx.1 hx.2 hc
/-- Example 3 (Beta): for `1 ≤ c` and `τ₂ ≤ 1`, `dtMrl (betaMeasure c 1) · τ₂` is antitone on
`[0, τ₂)`. -/
theorem antitoneOn_dtMrl_betaMeasure_one {c τ₂ : ℝ} (hc : 1 ≤ c) (hτ₂ : τ₂ ≤ 1) :
    AntitoneOn (fun x ↦ dtMrl (betaMeasure c 1) x τ₂) (Ico 0 τ₂) :=
  have hc_pos : 0 < c := by linarith
  let _ := isProbabilityMeasureBeta hc_pos zero_lt_one
  antitoneOn_dtMrl_of_monotoneOn_genFailureRate (betaMeasure_eq_withDensity_ofReal c 1)
    (measurable_betaPDFReal c 1).aemeasurable
    (ae_of_all volume (betaPDFReal_nonneg hc_pos zero_lt_one))
    (fun _ hx ↦ mem_intervalDomain_betaMeasure_one hc_pos hτ₂ hx)
    (monotoneOn_genFailureRate_betaMeasure_one hc hτ₂)
/-- Example 3 (Beta, local): for `1 ≤ c` and `τ₂ ≤ 1`, `betaMeasure c 1` is `IsDCRIEOn`. -/
theorem isDCRIEOn_betaMeasure_one {c τ₂ : ℝ} (hc : 1 ≤ c) (hτ₂ : τ₂ ≤ 1) :
    IsDCRIEOn (betaMeasure c 1) (Ico 0 τ₂) τ₂ := by
  have hc_pos : 0 < c := by linarith
  let _ := isProbabilityMeasureBeta hc_pos zero_lt_one
  have hβ := betaMeasure_eq_withDensity_ofReal c 1
  have hbm : AEMeasurable (betaPDFReal c 1) volume := (measurable_betaPDFReal c 1).aemeasurable
  have hbnn := ae_of_all volume (betaPDFReal_nonneg hc_pos zero_lt_one)
  refine isDCRIEOn_of_antitoneOn_dtMrl hβ hbm hbnn
    (fun _ hx ↦ mem_intervalDomain_betaMeasure_one hc_pos hτ₂ hx) (fun t ht ↦ ?_)
    (antitoneOn_dtMrl_betaMeasure_one hc hτ₂)
  have ht1 : t < 1 := ht.2.trans_le hτ₂
  have hc0 : ContinuousAt (fun x : ℝ ↦ 1 / beta c 1 * x ^ (c - 1) * (1 - x) ^ ((1 : ℝ) - 1)) t :=
    (continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl ht.1.ne'))).mul
      ((continuousAt_const.sub continuousAt_id).rpow continuousAt_const
        (Or.inl (sub_pos.mpr ht1).ne'))
  exact hasDerivAt_cdf_of_eq_withDensity hβ hbm hbnn (hc0.congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds ht.1 ht1) fun _ hx ↦ by
      rw [betaPDFReal, ite_eq_left ⟨hx.1, hx.2⟩]))
/-- Cutoff reduction of `crie`: if `b ≤ τ₂`, `survivalFun μ b = 0`, and `x ≤ b`, then
`crie μ x τ₂ = crie μ x b`. -/
theorem crie_eq_crie_of_survivalFun_eq_zero {μ : Measure ℝ} {b τ₂ : ℝ} (hb : b ≤ τ₂)
    (hSb : survivalFun μ b = 0) {x : ℝ} (hx : x ≤ b) : crie μ x τ₂ = crie μ x b := by
  have hSτ₂ : survivalFun μ τ₂ = 0 :=
    le_antisymm (hSb ▸ antitone_survivalFun μ hb) (survivalFun_nonneg μ τ₂)
  rcases (survivalFun_nonneg μ x).eq_or_lt with hx0 | hx_pos
  · simp [crie_def, ← hx0, hSτ₂, hSb]
  · have hdom : (x, τ₂) ∈ intervalDomain μ :=
      mem_intervalDomain_iff.mpr (by rw [survivalFun_def] at hx_pos hSτ₂; linarith)
    have hz : ∫ y in Ioc b τ₂, negMulLog ((survivalFun μ y - survivalFun μ τ₂) /
        (survivalFun μ x - survivalFun μ τ₂)) = 0 := setIntegral_eq_zero_of_forall_eq_zero
      fun y hy ↦ by rw [le_antisymm (hSb ▸ antitone_survivalFun μ hy.1.le)
        (survivalFun_nonneg μ y), hSτ₂, sub_self, zero_div, negMulLog_zero]
    rw [crie_def, crie_def, ← Ioc_union_Ioc_eq_Ioc hx hb, setIntegral_union
      (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc ((integrableOn_crie_integrand
      hdom).mono_set (Ioc_subset_Ioc_right hb)) ((integrableOn_crie_integrand hdom).mono_set
      (Ioc_subset_Ioc_left hx)), hz, add_zero]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by rw [hSτ₂, hSb]
/-- Example 3 (Beta, global): for `1 ≤ c`, `betaMeasure c 1` is `IsDCRIE`. -/
theorem isDCRIE_betaMeasure_one {c : ℝ} (hc : 1 ≤ c) : IsDCRIE (betaMeasure c 1) := by
  have hc_pos : 0 < c := by linarith
  let _ := isProbabilityMeasureBeta hc_pos zero_lt_one
  have _ := nullSingletonClass_of_eq_withDensity (betaMeasure_eq_withDensity_ofReal c 1)
  have hcdf1 : cdf (betaMeasure c 1) 1 = 1 :=
    (cdf_betaMeasure_one_right hc_pos ⟨zero_le_one, le_rfl⟩).trans (by simp)
  have h0 : betaMeasure c 1 (Iio 0) = 0 := by
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _)]
    have hle := measureReal_mono (μ := betaMeasure c 1) (Iio_subset_Iic_self (a := (0 : ℝ)))
    rw [← cdf_eq_real, cdf_betaMeasure_one_right hc_pos ⟨le_rfl, zero_le_one⟩,
      zero_rpow hc_pos.ne'] at hle; exact le_antisymm hle measureReal_nonneg
  refine isDCRIE_of_Iio_cutoff_and_Ico h0 fun τ₂ t₁ ht₁ t₂ ht₂ ht12 ↦ ?_
  dsimp only; rcases le_or_gt τ₂ 1 with hτ₂ | hτ₂
  · exact isDCRIEOn_betaMeasure_one hc hτ₂
      ⟨ht₁.1, lt_of_mem_intervalDomain ht₁.2⟩ ⟨ht₂.1, lt_of_mem_intervalDomain ht₂.2⟩ ht12
  · have hlt1 {x} (hdom : (x, τ₂) ∈ intervalDomain (betaMeasure c 1)) : x < 1 := by
      by_contra hle1; have hc1 : cdf (betaMeasure c 1) _ = 1 :=
        le_antisymm (cdf_le_one _ _) (hcdf1 ▸ monotone_cdf (betaMeasure c 1) (not_lt.mp hle1))
      rw [mem_intervalDomain_iff, hc1] at hdom; linarith [cdf_le_one (betaMeasure c 1) τ₂]
    have hS1 : survivalFun (betaMeasure c 1) 1 = 0 := by rw [survivalFun_def, hcdf1, sub_self]
    rw [crie_eq_crie_of_survivalFun_eq_zero hτ₂.le hS1 (hlt1 ht₁.2).le,
      crie_eq_crie_of_survivalFun_eq_zero hτ₂.le hS1 (hlt1 ht₂.2).le]
    exact isDCRIEOn_betaMeasure_one hc le_rfl ⟨ht₁.1, hlt1 ht₁.2⟩ ⟨ht₂.1, hlt1 ht₂.2⟩ ht12
/-- Example 3, Figure 5.1 (`ArXiv.tex` L1152–1156): explicit parameter instantiation for
`betaMeasure c 1` at `τ₂ = 0.9` (`9 / 10`) and `c ∈ {1, 2, 5}`. -/
theorem fig51_betaMeasure_one :
    ∀ c ∈ ({1, 2, 5} : Set ℝ),
      AntitoneOn (fun x ↦ dtMrl (betaMeasure c 1) x (9 / 10)) (Ico 0 (9 / 10)) ∧
        IsDCRIEOn (betaMeasure c 1) (Ico 0 (9 / 10)) (9 / 10) ∧
        IsDCRIE (betaMeasure c 1) := fun c hc ↦ by
  have hc1 : 1 ≤ c := by rcases hc with rfl | rfl | rfl <;> norm_num
  exact ⟨antitoneOn_dtMrl_betaMeasure_one hc1 (by norm_num),
    isDCRIEOn_betaMeasure_one hc1 (by norm_num), isDCRIE_betaMeasure_one hc1⟩
/-- Example 3, Figure 5.2 (`ArXiv.tex` L1159–1163): explicit parameter instantiation for
`expMeasure λ` at `τ₂ = 10` and `λ ∈ {0.2, 0.5, 1}` (`{1 / 5, 1 / 2, 1}`). -/
theorem fig52_expMeasure :
    ∀ r ∈ ({1 / 5, 1 / 2, 1} : Set ℝ),
      AntitoneOn (fun x ↦ dtMrl (expMeasure r) x 10) (Ico 0 10) ∧
        IsDCRIEOn (expMeasure r) (Ico 0 10) 10 ∧ IsDCRIE (expMeasure r) := fun r hr ↦ by
  have hr0 : 0 < r := by rcases hr with rfl | rfl | rfl <;> norm_num
  exact ⟨antitoneOn_dtMrl_expMeasure hr0, isDCRIEOn_expMeasure hr0, isDCRIE_expMeasure hr0⟩
end Corollary7AndExample3

/-! ### Proposition 10: Two-sided bounds from monotone generalized failure rate -/
section Proposition10
/-- Second moment formula for `(X - τ₁)^2` under `truncIntervalMeasure μ τ₁ τ₂`. -/
theorem integral_sub_sq_truncIntervalMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ) :
    ∫ x, (x - τ₁) ^ 2 ∂(truncIntervalMeasure μ τ₁ τ₂) =
      2 * ∫ x in Ioc τ₁ τ₂, survivalFun (truncIntervalMeasure μ τ₁ τ₂) x * (x - τ₁) := by
  have hφ' x : HasDerivAt (fun x ↦ (x - τ₁) ^ 2) (2 * (x - τ₁)) x :=
    (((hasDerivAt_id x).sub_const τ₁).pow 2).congr_deriv (by simp)
  rw [dtExpectation_eq_add_integral_deriv_ratio hμ hfm hfnn h ((by fun_prop : ContinuousOn
      (fun x ↦ (x - τ₁) ^ 2) _).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun x _ ↦ hφ' x) (Continuous.intervalIntegrable (by fun_prop) τ₁ τ₂))
      (ae_of_all _ fun x _ ↦ hφ' x), sub_self, zero_pow two_ne_zero, zero_add,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
    rw [survivalFun_truncIntervalMeasure_of_mem_Icc h ⟨hx.1.le, hx.2⟩]; ring
/-- Proposition 10 (increasing-`h_{X,1}` branch):
`1/2 * h_{X,1}(τ₁, τ₂) * E[(X - τ₁)^2 | τ₁ ≤ X ≤ τ₂] ≤ crie μ τ₁ τ₂ ≤ dtMrl μ τ₁ τ₂`. -/
theorem prop10_of_monotoneOn_genFailureRate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain μ)
    (hdom : ∀ x ∈ Ioo τ₁ τ₂, (x, τ₂) ∈ intervalDomain μ)
    (hmono : MonotoneOn (fun x ↦ genFailureRate μ f x τ₂) (Ico τ₁ τ₂)) :
    (1 / 2) * genFailureRate μ f τ₁ τ₂ *
        (∫ x, (x - τ₁) ^ 2 ∂(truncIntervalMeasure μ τ₁ τ₂)) ≤ crie μ τ₁ τ₂ ∧
      crie μ τ₁ τ₂ ≤ dtMrl μ τ₁ τ₂ := by
  have hif := integrable_of_eq_withDensity hμ hfm hfnn
  have hden := survivalFun_sub_pos_of_mem_intervalDomain h
  let D := survivalFun μ τ₁ - survivalFun μ τ₂
  let F := survivalFun (truncIntervalMeasure μ τ₁ τ₂)
  have hF_int : IntegrableOn F (Ioc τ₁ τ₂) := IntegrableOn.congr_fun
    (((integrableOn_survivalFun_Ioc μ τ₁ τ₂).sub
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))).div_const _)
    (fun _ hx ↦ (survivalFun_truncIntervalMeasure_of_mem_Icc h ⟨hx.1.le, hx.2⟩).symm)
    measurableSet_Ioc
  obtain ⟨hrel_int, hcrie_eq⟩ := crie_eq_integral_relevationSurvival_sub hμ hfm hfnn h hdom
  have hcm : EqOn (fun x ↦ relevationSurvival μ f τ₁ τ₂ x - F x)
      (fun x ↦ F x * dtCumHazard μ f τ₁ τ₂ x) (Ioo τ₁ τ₂) := fun x hx ↦ by
    dsimp only [F]; rw [relevationSurvival_eq_add_integral_gfr f h ⟨hx.1.le, hx.2⟩]; ring
  have hhe : EqOn (fun x ↦ (x - τ₁) * f x / D) (fun x ↦ F x * (x - τ₁) * genFailureRate μ f x τ₂)
      (Ioo τ₁ τ₂) := fun x hx ↦ by
    dsimp only [F, D]
    rw [survivalFun_truncIntervalMeasure_of_mem_Icc h ⟨hx.1.le, hx.2.le⟩, genFailureRate_def]
    field_simp [hden.ne', (survivalFun_sub_pos_of_mem_intervalDomain (hdom x hx)).ne']
  have hdt x (hx : x ∈ Ioo τ₁ τ₂) : (x - τ₁) * genFailureRate μ f τ₁ τ₂ ≤
      dtCumHazard μ f τ₁ τ₂ x ∧ dtCumHazard μ f τ₁ τ₂ x ≤ (x - τ₁) * genFailureRate μ f x τ₂ := by
    have hi := (genFailureRate_inversion_ratio hμ hfm hfnn hx.1.le (hdom x hx)).1
    rw [dtCumHazard_def]
    exact ⟨(intervalIntegral.integral_mono_on hx.1.le intervalIntegrable_const hi fun u hu ↦
        hmono ⟨le_rfl, lt_of_mem_intervalDomain h⟩ ⟨hu.1, hu.2.trans_lt hx.2⟩ hu.1).trans_eq'
        (by simp), (intervalIntegral.integral_mono_on hx.1.le hi intervalIntegrable_const
        fun u hu ↦ hmono ⟨hu.1, hu.2.trans_lt hx.2⟩ ⟨hx.1.le, hx.2⟩ hu.2).trans_eq (by simp)⟩
  have hF_nn x (hx : x ∈ Ioo τ₁ τ₂) : 0 ≤ F x := by
    dsimp only [F]; rw [survivalFun_truncIntervalMeasure_of_mem_Icc h ⟨hx.1.le, hx.2.le⟩]
    exact div_nonneg (sub_nonneg.mpr (antitone_survivalFun μ hx.2.le)) hden.le
  have hcb : ∀ᵐ x ∂(volume.restrict (Ioc τ₁ τ₂)), ‖x - τ₁‖ ≤ τ₂ - τ₁ := ae_restrict_of_forall_mem
    measurableSet_Ioc fun _ hx ↦
      norm_eq_abs _ ▸ abs_le.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  have hca : AEStronglyMeasurable (fun x : ℝ ↦ x - τ₁) (volume.restrict (Ioc τ₁ τ₂)) :=
    (by fun_prop : Continuous fun x : ℝ ↦ x - τ₁).aestronglyMeasurable
  have hmid := ((hrel_int.sub hF_int).mono_set Ioo_subset_Ioc_self).congr_fun hcm measurableSet_Ioo
  rw [show (1 / 2) * genFailureRate μ f τ₁ τ₂ * ∫ x, (x - τ₁) ^ 2 ∂(truncIntervalMeasure μ τ₁ τ₂) =
      ∫ x in Ioo τ₁ τ₂, F x * (x - τ₁) * genFailureRate μ f τ₁ τ₂ from by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, integral_mul_const,
          integral_sub_sq_truncIntervalMeasure hμ hfm hfnn h]; ring,
    show dtMrl μ τ₁ τ₂ = ∫ x in Ioo τ₁ τ₂, F x * (x - τ₁) * genFailureRate μ f x τ₂ from by
      rw [dtMrl_eq_density_integral hμ hfm hfnn h, ← integral_div, ← setIntegral_congr_set
        (f := fun x ↦ (x - τ₁) * f x / D) Ioo_ae_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioo hhe,
    hcrie_eq, ← show ∫ x in Ioc τ₁ τ₂, F x = dtMrl μ τ₁ τ₂ from by
      rw [dtMrl_eq_integral_ratio h]; exact setIntegral_congr_fun measurableSet_Ioc fun _ hx ↦
        survivalFun_truncIntervalMeasure_of_mem_Icc h ⟨hx.1.le, hx.2⟩,
    ← integral_sub hrel_int hF_int, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_fun measurableSet_Ioo hcm]
  exact ⟨setIntegral_mono_on (IntegrableOn.mono_set (IntegrableOn.congr_fun ((hF_int.bdd_mul hca
      hcb).mul_const (genFailureRate μ f τ₁ τ₂)) (fun _ _ ↦ by ring) measurableSet_Ioc)
      Ioo_subset_Ioc_self) hmid measurableSet_Ioo fun x hx ↦
      (mul_le_mul_of_nonneg_left (hdt x hx).1 (hF_nn x hx)).trans_eq' (by ring),
    setIntegral_mono_on hmid (IntegrableOn.congr_fun (IntegrableOn.mono_set
      ((hif.integrableOn.bdd_mul hca hcb).div_const D) Ioo_subset_Ioc_self) hhe measurableSet_Ioo)
      measurableSet_Ioo fun x hx ↦
      (mul_le_mul_of_nonneg_left (hdt x hx).2 (hF_nn x hx)).trans_eq (by ring)⟩
/-- Proposition 10 (`IsDCRIEOn` consequence). -/
theorem isDCRIEOn_of_monotoneOn_genFailureRate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) {a τ₂ : ℝ} (hdom : ∀ t ∈ Ico a τ₂, (t, τ₂) ∈ intervalDomain μ)
    (hderiv : ∀ t ∈ Ioo a τ₂, HasDerivAt (cdf μ) (f t) t)
    (hmono : MonotoneOn (fun x ↦ genFailureRate μ f x τ₂) (Ico a τ₂)) :
    IsDCRIEOn μ (Ico a τ₂) τ₂ := by
  have _ := nullSingletonClass_of_eq_withDensity hμ
  refine antitoneOn_crie_left_of_crie_le_dtMrl (convex_Ico a τ₂) hdom
    (Measure.continuous_cdf_of_noAtoms μ).continuousOn (by rwa [interior_Ico]) fun t ht ↦ ?_
  rw [interior_Ico] at ht; exact (prop10_of_monotoneOn_genFailureRate hμ hfm hfnn
    (hdom t ⟨ht.1.le, ht.2⟩) (fun x hx ↦ hdom x ⟨ht.1.le.trans hx.1.le, hx.2⟩)
    (hmono.mono (Ico_subset_Ico_left ht.1.le))).2
end Proposition10

/-! ### Corollary 8 and Remark 9 (`dcre` / `cre` bounds for DFR / IFR and Exp equality) -/
section Corollary8AndRemark9
private lemma tendsto_slope_right_of_hasDerivWithinAt_Ici {g : ℝ → ℝ} {d t : ℝ}
    (hd : HasDerivWithinAt g d (Ici t) t) :
    Tendsto (fun δ : ℝ ↦ δ⁻¹ * (g (t + δ) - g t)) (𝓝[>] 0) (𝓝 d) := by
  rw [hasDerivWithinAt_iff_tendsto_slope, show Ici t \ {t} = Ioi t from by
    ext; simp [lt_iff_le_and_ne]] at hd
  exact (hd.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
    simpa only [add_zero] using
      ((continuous_const_add t).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_of_mem self_mem_nhdsWithin fun _ hδ ↦ lt_add_of_pos_right t hδ))).congr'
    (eventually_of_mem self_mem_nhdsWithin fun _ _ ↦ by simp [slope, vsub_eq_sub, smul_eq_mul])
private lemma integrable_id_of_integrable_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) : Integrable id μ := memLp_one_iff_integrable.mp
  (MemLp.mono_exponent ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr h2)
    one_le_two)
/-- Second-moment survival integral formula on `(t, ∞)`. -/
theorem integral_sub_sq_cond_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (t : ℝ) :
    IntegrableOn (fun s ↦ (s - t) * survivalFun μ s) (Ioi t) ∧
      ∫ x, (x - t) ^ 2 ∂(ProbabilityTheory.cond μ (Ioi t)) =
        2 * (∫ s in Ioi t, (s - t) * survivalFun μ s) / survivalFun μ t := by
  have hsq : Integrable (fun x : ℝ ↦ (x - t) ^ 2) μ := ((h2.sub ((integrable_id_of_integrable_sq
    h2).const_mul (2 * t))).add (integrable_const (t ^ 2))).congr (ae_of_all _ fun _ ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply, id_eq]; ring)
  let ν := volume.restrict (Ioi t); let μI := μ.restrict (Ioi t)
  let F (p : ℝ × ℝ) := if p.1 < p.2 then ENNReal.ofReal (2 * (p.1 - t)) else 0
  let hfun s := 2 * (s - t) * survivalFun μ s
  have hF_m : Measurable F := .ite (measurableSet_lt measurable_fst measurable_snd)
    (ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul (measurable_fst.sub_const t)))
    measurable_const
  have hton : ∫⁻ s in Ioi t, ENNReal.ofReal (hfun s) =
      ∫⁻ x in Ioi t, ENNReal.ofReal ((x - t) ^ 2) ∂μ := calc
    _ = ∫⁻ s, (∫⁻ x, F (s, x) ∂μI) ∂ν := setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      rw [show (fun x ↦ F (s, x)) = (Ioi s).indicator (fun _ ↦ ENNReal.ofReal (2 * (s - t))) from
          by ext; simp [F, indicator_apply], lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi
          (mem_Ioi.mp hs).le), setLIntegral_const, show hfun s = 2 * (s - t) * survivalFun μ s from
          rfl, survivalFun_eq_measureReal_Ioi, measureReal_def, ← ENNReal.ofReal_toReal
          (measure_ne_top μ _), ← ENNReal.ofReal_mul (by linarith [mem_Ioi.mp hs]),
        ENNReal.ofReal_toReal (measure_ne_top μ _)]
    _ = ∫⁻ x, (∫⁻ s, F (s, x) ∂ν) ∂μI :=
      (lintegral_prod _ hF_m.aemeasurable).symm.trans (lintegral_prod_symm _ hF_m.aemeasurable)
    _ = _ := setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      have hv : ∫ s in Ioc t x, 2 * (s - t) = (x - t) ^ 2 := by
        rw [← intervalIntegral.integral_of_le (mem_Ioi.mp hx).le,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (((hasDerivAt_id'
          s).sub_const t).pow 2).congr_deriv (by simp)) (Continuous.intervalIntegrable
          (by fun_prop) t x)]; dsimp only [Pi.pow_apply]; ring
      rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : t < s) ↦ by
          dsimp only [F]; by_cases h : s < x <;> simp [hs, h] : (fun s ↦ F (s, x)) =ᵐ[ν]
          (Ioo t x).indicator fun s ↦ ENNReal.ofReal (2 * (s - t))), lintegral_indicator
          measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr
          Ioo_subset_Ioi_self, setLIntegral_congr Ioo_ae_eq_Ioc,
          (ofReal_integral_eq_lintegral_ofReal
          (Continuous.integrableOn_Ioc (by fun_prop)) (ae_restrict_of_forall_mem measurableSet_Ioc
          fun _ hs ↦ mul_nonneg zero_le_two (sub_nonneg.mpr hs.1.le))).symm, hv]
  have hnn : 0 ≤ᵐ[ν] hfun := ae_restrict_of_forall_mem measurableSet_Ioi fun _ hs ↦
    mul_nonneg (by linarith [mem_Ioi.mp hs]) (survivalFun_nonneg μ _)
  have h2_int : IntegrableOn hfun (Ioi t) := (lintegral_ofReal_ne_top_iff_integrable
    ((measurable_const.mul (measurable_id.sub_const t)).mul
      (measurable_survivalFun μ)).aestronglyMeasurable hnn).mp (hton ▸
      (lintegral_ofReal_ne_top_iff_integrable hsq.restrict.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr hsq.restrict)
  have hI : 2 * ∫ s in Ioi t, (s - t) * survivalFun μ s = ∫ x in Ioi t, (x - t) ^ 2 ∂μ := by
    rw [← integral_const_mul, show (fun s ↦ 2 * ((s - t) * survivalFun μ s)) = hfun from funext
        fun _ ↦ by dsimp only [hfun]; ring, integral_eq_lintegral_of_nonneg_ae (μ := ν) hnn
        h2_int.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae (μ := μI) (ae_of_all _
        fun _ ↦ sq_nonneg _) hsq.restrict.aestronglyMeasurable, hton]
  refine ⟨IntegrableOn.congr_fun (h2_int.const_mul (2⁻¹ : ℝ))
    (fun _ _ ↦ by dsimp only [hfun]; ring) measurableSet_Ioi, ?_⟩
  rw [ProbabilityTheory.cond, integral_smul_measure, show ((μ (Ioi t))⁻¹).toReal =
      (μ.real (Ioi t))⁻¹ by simp [measureReal_def], ← survivalFun_eq_measureReal_Ioi, smul_eq_mul,
    ← hI, mul_comm, div_eq_mul_inv]
private lemma neg_log_survivalFun_div_eq_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) {t x : ℝ} (htx : t < x) (hx_pos : 0 < survivalFun μ x) :
    IntervalIntegrable (fun u ↦ f u / survivalFun μ u) volume t x ∧
      -log (survivalFun μ x / survivalFun μ t) = ∫ u in t..x, f u / survivalFun μ u := by
  have hS u (hu : u ∈ uIcc t x) := hx_pos.trans_le (antitone_survivalFun μ ((uIcc_of_le htx.le ▸
    hu).2))
  have hd : ∀ᵐ u, u ∈ uIoc t x → HasDerivAt (cdf μ) (f u) u :=
    (ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hfnn).mono fun _ h _ ↦ h
  refine ⟨intervalIntegrable_div_survivalFun hS hd, ?_⟩
  rw [survivalFun_eq_mul_exp_neg_integral (absolutelyContinuousOnInterval_cdf_of_eq_withDensity
      hμ hfm hfnn t x) hS hd, mul_div_cancel_left₀ _
    (hx_pos.trans_le (antitone_survivalFun μ htx.le)).ne', log_exp, neg_neg]
private lemma dcre_eq_lintegral_mrl {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) {t : ℝ} (hSt : 0 < survivalFun μ t) (hint : Integrable id μ) :
    ∫⁻ x in Ioi t, ENNReal.ofReal (negMulLog (survivalFun μ x / survivalFun μ t)) =
      ∫⁻ u in Ioi t, ENNReal.ofReal ((f u / survivalFun μ t) * meanResidualLife μ u) := by
  let S := survivalFun μ; let g u := max (hfm.mk f u) 0
  have hg_m : Measurable g := hfm.measurable_mk.max measurable_const
  have hg_nn u : 0 ≤ g u := le_max_right _ _
  have hfg : f =ᵐ[volume] g := hfm.ae_eq_mk.mp (hfnn.mono fun u (hu : 0 ≤ f u) hmk ↦ by
    dsimp only [g]; rw [← hmk, max_eq_left hu])
  have hμg : μ = volume.withDensity fun u ↦ ENNReal.ofReal (g u) :=
    hμ.trans (withDensity_congr_ae (hfg.mono fun _ hu ↦ by dsimp only; rw [hu]))
  let ν := volume.restrict (Ioi t)
  let F (p : ℝ × ℝ) := if p.1 < p.2 then ENNReal.ofReal ((S p.2 / S t) * (g p.1 / S p.1)) else 0
  have hF_m : Measurable F := .ite (measurableSet_lt measurable_fst measurable_snd)
    (ENNReal.continuous_ofReal.measurable.comp ((((measurable_survivalFun μ).comp
      measurable_snd).div_const _).mul ((hg_m.comp measurable_fst).div
      ((measurable_survivalFun μ).comp measurable_fst)))) measurable_const
  have hlhs : ∫⁻ x in Ioi t, ENNReal.ofReal (negMulLog (S x / S t)) =
      ∫⁻ x, (∫⁻ u, F (u, x) ∂ν) ∂ν := setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
    rcases (survivalFun_nonneg μ x).eq_or_lt with hx0 | hx_pos
    · simp [S, ← hx0, show (fun u ↦ F (u, x)) = fun _ ↦ 0 from funext fun _ ↦ by
        dsimp only [F, S]; split_ifs <;> simp [← hx0]]
    · obtain ⟨hi, hlog⟩ := neg_log_survivalFun_div_eq_integral hμg hg_m.aemeasurable
        (ae_of_all _ hg_nn) (mem_Ioi.mp hx) hx_pos
      rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : t < u) ↦ by
          dsimp only [F]; by_cases hux : u < x <;> simp [hux, hu] : (fun u ↦ F (u, x)) =ᵐ[ν]
          (Ioo t x).indicator fun u ↦ ENNReal.ofReal (S x / S t * (g u / S u))),
        lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr Ioo_subset_Ioi_self, setLIntegral_congr Ioo_ae_eq_Ioc,
        (ofReal_integral_eq_lintegral_ofReal (hi.1.const_mul _) (ae_of_all _ fun u ↦ mul_nonneg
          (div_nonneg hx_pos.le hSt.le) (div_nonneg (hg_nn u) (survivalFun_nonneg μ u)))).symm,
        integral_const_mul, ← intervalIntegral.integral_of_le (mem_Ioi.mp hx).le, ← hlog,
        negMulLog_def]; congr 1; ring
  have hrhs : ∫⁻ u, (∫⁻ x, F (u, x) ∂ν) ∂ν =
      ∫⁻ u in Ioi t, ENNReal.ofReal ((g u / S t) * meanResidualLife μ u) :=
    setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
      rcases (survivalFun_nonneg μ u).eq_or_lt with hu0 | hu_pos
      · have hF0 : (fun x ↦ F (u, x)) = fun _ ↦ 0 := funext fun x ↦ by
          dsimp only [F, S]; split_ifs with hux
          · simp [le_antisymm (hu0 ▸ antitone_survivalFun μ hux.le) (survivalFun_nonneg μ x)]
          · rfl
        simp [meanResidualLife_of_survivalFun_eq_zero hu0.symm, hF0]
      · have hmrl : ∫⁻ x in Ioi u, ENNReal.ofReal (S x / S u) =
            ENNReal.ofReal (meanResidualLife μ u) := by
          rw [(ofReal_integral_eq_lintegral_ofReal ((integrableOn_survivalFun_Ioi hint u).div_const
            _) (ae_of_all _ fun _ ↦ div_nonneg (survivalFun_nonneg μ _) hu_pos.le)).symm,
            meanResidualLife_def, ← integral_div]
        rw [show (fun x ↦ F (u, x)) = (Ioi u).indicator (fun x ↦ ENNReal.ofReal (g u / S t) *
            ENNReal.ofReal (S x / S u)) from funext fun x ↦ by
          dsimp only [F]; by_cases hux : u < x
          · rw [ite_eq_left hux, indicator_of_mem (s := Ioi u) hux, ← ENNReal.ofReal_mul
              (div_nonneg (hg_nn u) hSt.le)]; congr 1; dsimp only [S]
            field_simp [hSt.ne', hu_pos.ne']
          · rw [ite_eq_right hux, indicator_of_notMem (s := Ioi u) hux],
          lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          inter_eq_left.mpr (Ioi_subset_Ioi (mem_Ioi.mp hu).le), lintegral_const_mul _
          (Measurable.ennreal_ofReal ((measurable_survivalFun μ).div_const _)), hmrl,
          ← ENNReal.ofReal_mul (div_nonneg (hg_nn u) hSt.le)]
  rw [hlhs, (lintegral_prod_symm _ hF_m.aemeasurable).symm.trans (lintegral_prod _
    hF_m.aemeasurable), hrhs]
  exact lintegral_congr_ae (ae_restrict_of_ae (hfg.mono fun _ hu ↦ by dsimp only; rw [hu]))
private lemma lintegral_dens_mul_const_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) {t c : ℝ} (hSt : 0 < survivalFun μ t) (hc : 0 ≤ c) :
    ∫⁻ u in Ioi t, ENNReal.ofReal (f u / survivalFun μ t * c) = ENNReal.ofReal c := by
  have hif := integrable_of_eq_withDensity hμ hfm hfnn
  rw [(ofReal_integral_eq_lintegral_ofReal ((hif.integrableOn.div_const _).mul_const _)
      (ae_restrict_of_ae (hfnn.mono fun _ hfu ↦ mul_nonneg (div_nonneg hfu hSt.le) hc))).symm,
    integral_mul_const, integral_div, ← measureReal_withDensity_ofReal (ae_restrict_of_ae hfnn)
      measurableSet_Ioi hfm.restrict, ← hμ, ← survivalFun_eq_measureReal_Ioi,
    div_self hSt.ne', one_mul]
private lemma meanResidualLife_nonneg' (μ : Measure ℝ) (t : ℝ) : 0 ≤ meanResidualLife μ t :=
  meanResidualLife_def μ t ▸ div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
    survivalFun_nonneg μ _) (survivalFun_nonneg μ t)
private lemma ae_negMulLog_nonneg_Ioi (μ : Measure ℝ) {t : ℝ} (hSt : 0 < survivalFun μ t) :
    0 ≤ᵐ[volume.restrict (Ioi t)] fun x ↦ negMulLog (survivalFun μ x / survivalFun μ t) :=
  ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx ↦ negMulLog_nonneg (div_nonneg
    (survivalFun_nonneg μ _) hSt.le) ((div_le_one hSt).mpr (antitone_survivalFun μ
    (mem_Ioi.mp hx).le))
private lemma integrableOn_dcre_of_isDMRL {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsDMRL μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) {t : ℝ} (ht : 0 ≤ t) (hSt : 0 < survivalFun μ t)
    (hint : Integrable id μ) :
    ∫⁻ x in Ioi t, ENNReal.ofReal (negMulLog (survivalFun μ x / survivalFun μ t)) ≤
        ENNReal.ofReal (meanResidualLife μ t) ∧
      IntegrableOn (fun x ↦ negMulLog (survivalFun μ x / survivalFun μ t)) (Ioi t) := by
  have hlint := dcre_eq_lintegral_mrl hμ hfm hfnn hSt hint
  have hm_le : ∫⁻ u in Ioi t, ENNReal.ofReal (f u / survivalFun μ t * meanResidualLife μ u) ≤
      ENNReal.ofReal (meanResidualLife μ t) := by
    rw [← lintegral_dens_mul_const_eq hμ hfm hfnn hSt (meanResidualLife_nonneg' μ t)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae hfnn, ae_restrict_mem measurableSet_Ioi] with u hfu hu
    rcases (survivalFun_nonneg μ u).eq_or_lt with hu0 | hu_pos
    · simp [meanResidualLife_of_survivalFun_eq_zero hu0.symm]
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (meanResidualLife_le_of_isDMRL μ ht (mem_Ioi.mp hu).le hu_pos) (div_nonneg hfu hSt.le))
  have hm_neg : AEStronglyMeasurable (fun x ↦ negMulLog (survivalFun μ x / survivalFun μ t))
      (volume.restrict (Ioi t)) := (continuous_negMulLog.measurable.comp
    ((measurable_survivalFun μ).div_const _)).aestronglyMeasurable
  refine ⟨hlint.symm ▸ hm_le, ?_⟩
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable hm_neg (ae_negMulLog_nonneg_Ioi μ hSt),
    hlint]; exact (hm_le.trans_lt ENNReal.ofReal_lt_top).ne
/-- Remark 9(i) / Corollary 8 DMRL bound: `dcre μ t ≤ meanResidualLife μ t`. -/
theorem dcre_le_meanResidualLife_of_isDMRL {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    [IsProbabilityMeasure μ] [IsDMRL μ] (hfm : AEMeasurable f) (hfnn : 0 ≤ᵐ[volume] f)
    {t : ℝ} (ht : 0 ≤ t) (hSt : 0 < survivalFun μ t) (hint : Integrable id μ) :
    dcre μ t ≤ meanResidualLife μ t := by
  obtain ⟨hm_le, hfin⟩ := integrableOn_dcre_of_isDMRL hμ hfm hfnn ht hSt hint
  rw [← ENNReal.ofReal_le_ofReal_iff (meanResidualLife_nonneg' μ t), dcre_def,
    integral_eq_lintegral_of_nonneg_ae (ae_negMulLog_nonneg_Ioi μ hSt) hfin.aestronglyMeasurable,
    ENNReal.ofReal_toReal (hm_le.trans_lt ENNReal.ofReal_lt_top).ne]; exact hm_le
private lemma hazardRate_le_of_survival_ineq {μ : Measure ℝ} {f : ℝ → ℝ} {s₁ s₂ : ℝ}
    (hS₁ : 0 < survivalFun μ s₁) (hS₂ : 0 < survivalFun μ s₂)
    (hd₁ : HasDerivWithinAt (cdf μ) (f s₁) (Ici s₁) s₁)
    (hd₂ : HasDerivWithinAt (cdf μ) (f s₂) (Ici s₂) s₂) (hineq : ∀ δ > 0, survivalFun μ (s₂ + δ) *
      survivalFun μ s₁ ≤ survivalFun μ (s₁ + δ) * survivalFun μ s₂) :
    hazardRate μ f s₁ ≤ hazardRate μ f s₂ := by
  rw [hazardRate_def, hazardRate_def, div_le_div_iff₀ hS₁ hS₂]
  exact le_of_tendsto_of_tendsto ((tendsto_slope_right_of_hasDerivWithinAt_Ici hd₁).mul_const _)
    ((tendsto_slope_right_of_hasDerivWithinAt_Ici hd₂).mul_const _)
    (eventually_of_mem self_mem_nhdsWithin fun δ (hδ : 0 < δ) ↦ by
      have hi := hineq δ hδ; simp only [survivalFun_def] at hi ⊢
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (by linarith : (cdf μ (s₁ + δ) -
        cdf μ s₁) * (1 - cdf μ s₂) ≤ (cdf μ (s₂ + δ) - cdf μ s₂) * (1 - cdf μ s₁))
        (inv_nonneg.mpr hδ.le))
private lemma negMulLog_survivalFun_div_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) {t x : ℝ} (htx : t < x) (hx_pos : 0 < survivalFun μ x) :
    negMulLog (survivalFun μ x / survivalFun μ t) =
      (survivalFun μ x / survivalFun μ t) * ∫ u in t..x, f u / survivalFun μ u := by
  rw [negMulLog_def]; dsimp only
  rw [show -(survivalFun μ x / survivalFun μ t) * log (survivalFun μ x / survivalFun μ t) =
      (survivalFun μ x / survivalFun μ t) * (-log (survivalFun μ x / survivalFun μ t)) from by
    ring, (neg_log_survivalFun_div_eq_integral hμ hfm hfnn htx hx_pos).2]
private lemma dcre_half_sq_rhs {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (f : ℝ → ℝ) (t : ℝ) :
    IntegrableOn (fun x ↦ hazardRate μ f t * ((x - t) * survivalFun μ x / survivalFun μ t))
        (Ioi t) ∧ ∫ x in Ioi t, hazardRate μ f t * ((x - t) * survivalFun μ x / survivalFun μ t) =
      (1 / 2) * hazardRate μ f t * ∫ x, (x - t) ^ 2 ∂(ProbabilityTheory.cond μ (Ioi t)) :=
  ⟨((integral_sub_sq_cond_Ioi h2 t).1.div_const _).const_mul _, by
    rw [integral_const_mul, integral_div, (integral_sub_sq_cond_Ioi h2 t).2]; ring⟩
private lemma hazard_int_Ioc_setup {t x : ℝ} (htx : t < x) (c : ℝ) :
    (x - t) * c = ∫ _ in Ioc t x, c := by
  rw [setIntegral_const, smul_eq_mul, volume_real_Ioc_of_le htx.le]
/-- Corollary 8 (DFR two-sided dynamic CRE bound, eq (44)). -/
theorem corollary8_dcre_of_isDFR {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsDFR μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) {t : ℝ} (ht : 0 ≤ t)
    (hSt : 0 < survivalFun μ t) (hderiv_t : HasDerivWithinAt (cdf μ) (f t) (Ici t) t) :
    meanResidualLife μ t ≤ dcre μ t ∧ dcre μ t ≤ (1 / 2) * hazardRate μ f t *
      ∫ x, (x - t) ^ 2 ∂(ProbabilityTheory.cond μ (Ioi t)) := by
  have _ := nullSingletonClass_of_eq_withDensity hμ
  have hint := integrable_id_of_integrable_sq h2
  let _ := isIMRL_of_isDFR hint (hSt.trans_le (antitone_survivalFun μ ht))
  have hsupp := survivalFun_pos_of_isDFR (hSt.trans_le (antitone_survivalFun μ ht))
  have hpt x (hx : x ∈ Ioi t) : negMulLog (survivalFun μ x / survivalFun μ t) ≤
      hazardRate μ f t * ((x - t) * survivalFun μ x / survivalFun μ t) := by
    have hle_int : ∫ u in t..x, f u / survivalFun μ u ≤ (x - t) * hazardRate μ f t := by
      rw [intervalIntegral.integral_of_le (mem_Ioi.mp hx).le, hazard_int_Ioc_setup (mem_Ioi.mp hx)]
      refine setIntegral_mono_ae_restrict (neg_log_survivalFun_div_eq_integral hμ hfm hfnn
        (mem_Ioi.mp hx) (hsupp x)).1.1 (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      filter_upwards [ae_restrict_of_ae (ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hfnn),
        ae_restrict_mem measurableSet_Ioc] with u hu_d hu
      exact hazardRate_def μ f u ▸ hazardRate_le_of_survival_ineq (hsupp u) hSt
        hu_d.hasDerivWithinAt hderiv_t fun _ hδ ↦ survivalFun_mul_le_add_mul μ ht hu.1.le hδ.le
    rw [negMulLog_survivalFun_div_eq hμ hfm hfnn (mem_Ioi.mp hx) (hsupp x)]
    linarith [mul_le_mul_of_nonneg_left hle_int (div_nonneg (hsupp x).le hSt.le),
      show hazardRate μ f t * ((x - t) * survivalFun μ x / survivalFun μ t) =
        (survivalFun μ x / survivalFun μ t) * ((x - t) * hazardRate μ f t) by ring]
  obtain ⟨hrhs, heq⟩ := dcre_half_sq_rhs h2 f t
  have hdcre : IntegrableOn (fun x ↦ negMulLog (survivalFun μ x / survivalFun μ t)) (Ioi t) :=
    hrhs.mono' (continuous_negMulLog.measurable.comp
      ((measurable_survivalFun μ).div_const _)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono (fun x hx ↦ by
        rw [Real.norm_of_nonneg (negMulLog_nonneg (div_nonneg (survivalFun_nonneg μ x) hSt.le)
          ((div_le_one hSt).mpr (antitone_survivalFun μ (mem_Ioi.mp hx).le)))]; exact hpt x hx))
  exact ⟨dcre_ge_meanResidualLife_of_isIMRL ht (fun x _ ↦ hsupp x) hint hdcre,
    by rw [dcre_def, ← heq]; exact setIntegral_mono_on hdcre hrhs measurableSet_Ioi hpt⟩
/-- Corollary 8 (IFR two-sided dynamic CRE bound, eq (44)). -/
theorem corollary8_dcre_of_isIFR {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsIFR μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) {t : ℝ} (ht : 0 ≤ t)
    (hSt : 0 < survivalFun μ t) (hderiv_t : HasDerivWithinAt (cdf μ) (f t) (Ici t) t) :
    (1 / 2) * hazardRate μ f t * (∫ x, (x - t) ^ 2 ∂(ProbabilityTheory.cond μ (Ioi t))) ≤
      dcre μ t ∧ dcre μ t ≤ meanResidualLife μ t := by
  have hint := integrable_id_of_integrable_sq h2; let _ := isDMRL_of_isIFR hint
  obtain ⟨_, hdcre_int⟩ := integrableOn_dcre_of_isDMRL hμ hfm hfnn ht hSt hint
  obtain ⟨hrhs, heq⟩ := dcre_half_sq_rhs h2 f t
  refine ⟨?_, dcre_le_meanResidualLife_of_isDMRL hμ hfm hfnn ht hSt hint⟩
  rw [← heq, dcre_def]; refine setIntegral_mono_on hrhs hdcre_int measurableSet_Ioi fun x hx ↦ ?_
  rcases (survivalFun_nonneg μ x).eq_or_lt with hx0 | hx_pos; · simp [← hx0]
  have hle_int : (x - t) * hazardRate μ f t ≤ ∫ u in t..x, f u / survivalFun μ u := by
    rw [intervalIntegral.integral_of_le (mem_Ioi.mp hx).le, hazard_int_Ioc_setup (mem_Ioi.mp hx)]
    refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (neg_log_survivalFun_div_eq_integral hμ hfm hfnn (mem_Ioi.mp hx) hx_pos).1.1 ?_
    filter_upwards [ae_restrict_of_ae (ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hfnn),
      ae_restrict_mem measurableSet_Ioc] with u hu_d hu
    exact hazardRate_def μ f u ▸ hazardRate_le_of_survival_ineq hSt (hx_pos.trans_le
      (antitone_survivalFun μ hu.2)) hderiv_t hu_d.hasDerivWithinAt
      fun _ hδ ↦ survivalFun_add_mul_le μ ht hu.1.le hδ.le
  rw [negMulLog_survivalFun_div_eq hμ hfm hfnn (mem_Ioi.mp hx) hx_pos]
  linarith [mul_le_mul_of_nonneg_left hle_int (div_nonneg hx_pos.le hSt.le),
    show hazardRate μ f t * ((x - t) * survivalFun μ x / survivalFun μ t) =
      (survivalFun μ x / survivalFun μ t) * ((x - t) * hazardRate μ f t) by ring]
private lemma cre_of_dcre_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (h0 : μ (Iio 0) = 0) {f : ℝ → ℝ} (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    {P : ℝ → ℝ → ℝ → Prop} (hd : P (meanResidualLife μ 0) (dcre μ 0) ((1 / 2) * hazardRate μ f 0 *
      ∫ x, (x - 0) ^ 2 ∂(ProbabilityTheory.cond μ (Ioi 0)))) :
    P (∫ x, x ∂μ) (cre μ) ((1 / 2) * f 0 * ∫ x, x ^ 2 ∂μ) := by
  have hS0 := survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0
  have hIic := measure_Iic_eq_zero_of_Iio h0
  have hcond : ProbabilityTheory.cond μ (Ioi 0) = μ := by
    rw [ProbabilityTheory.cond, show μ (Ioi 0) = 1 by simp [← compl_Iic,
      measure_compl measurableSet_Iic (measure_ne_top μ _), hIic], inv_one, one_smul,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by convert hIic using 2; ext; simp))]
  rwa [dcre_zero_eq_cre hS0, meanResidualLife_zero_eq_integral_of_measure_Iio_eq_zero h0
    (integrable_id_of_integrable_sq h2), hazardRate_def, hS0, div_one, hcond,
    show (fun x : ℝ ↦ (x - 0) ^ 2) = fun x ↦ x ^ 2 by simp] at hd
/-- Corollary 8 (DFR cumulative residual entropy bound, eq (45)). -/
theorem corollary8_cre_of_isDFR {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsDFR μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) (h0 : μ (Iio 0) = 0) (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    (hderiv0 : HasDerivWithinAt (cdf μ) (f 0) (Ici 0) 0) :
    (∫ x, x ∂μ) ≤ cre μ ∧ cre μ ≤ (1 / 2) * f 0 * ∫ x, x ^ 2 ∂μ :=
  have _ := nullSingletonClass_of_eq_withDensity hμ
  cre_of_dcre_bounds h0 h2 (P := fun m e b ↦ m ≤ e ∧ e ≤ b) (corollary8_dcre_of_isDFR hμ hfm hfnn
    h2 le_rfl (by linarith [survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0]) hderiv0)
/-- Corollary 8 (IFR cumulative residual entropy bound, eq (45)). -/
theorem corollary8_cre_of_isIFR {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsIFR μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hfnn : 0 ≤ᵐ[volume] f) (h0 : μ (Iio 0) = 0) (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    (hderiv0 : HasDerivWithinAt (cdf μ) (f 0) (Ici 0) 0) :
    (1 / 2) * f 0 * (∫ x, x ^ 2 ∂μ) ≤ cre μ ∧ cre μ ≤ ∫ x, x ∂μ :=
  have _ := nullSingletonClass_of_eq_withDensity hμ
  cre_of_dcre_bounds h0 h2 (P := fun m e b ↦ b ≤ e ∧ e ≤ m) (corollary8_dcre_of_isIFR hμ hfm hfnn
    h2 le_rfl (by linarith [survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0]) hderiv0)
/-- Remark 9(ii): hazard rate of `expMeasure r` at `t ≥ 0` is `r`. -/
theorem hazardRate_expMeasure {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    hazardRate (expMeasure r) (exponentialPDFReal r) t = r := by
  rw [hazardRate_def, exponentialPDFReal_eq_of_nonneg hr ht, survivalFun_expMeasure_of_nonneg hr ht,
    mul_div_cancel_right₀ _ (exp_pos _).ne']
/-- Remark 9(ii): conditional second moment `E[(X - t)^2 | X > t]` of `expMeasure r` is
`2 / r^2`. -/
theorem integral_sub_sq_cond_expMeasure {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    ∫ x, (x - t) ^ 2 ∂(ProbabilityTheory.cond (expMeasure r) (Ioi t)) = 2 / r ^ 2 := by
  let _ := isProbabilityMeasure_expMeasure hr; rw [← integral_sq_expMeasure hr]
  conv_rhs => rw [← map_sub_cond_expMeasure hr ht, integral_map
    (measurable_id'.sub_const t).aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable]
private lemma hasDerivWithinAt_cdf_expMeasure {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    HasDerivWithinAt (cdf (expMeasure r)) (exponentialPDFReal r t) (Ici t) t := by
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-(r * x))) (r * Real.exp (-(r * t))) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id' t).const_mul r).neg.exp)).congr_deriv
      (by simp; ring)
  exact (hd.hasDerivWithinAt.congr (fun _ hx ↦ by rw [cdf_expMeasure_eq hr, ite_eq_left
    (ht.trans hx)]) (by rw [cdf_expMeasure_eq hr, ite_eq_left ht])).congr_deriv (by
      rw [exponentialPDFReal_eq_of_nonneg hr ht, neg_mul])
/-- Remark 9(ii): for `expMeasure r` (`r > 0`) and `t ≥ 0`, equality holds in Corollary 8
(eqs (46)–(47)), verifying sharpness of both inequalities. -/
theorem remark9_expMeasure {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    dcre (expMeasure r) t = r⁻¹ ∧ cre (expMeasure r) = r⁻¹ ∧
      dcre (expMeasure r) t = meanResidualLife (expMeasure r) t ∧
      dcre (expMeasure r) t = (1 / 2) * hazardRate (expMeasure r) (exponentialPDFReal r) t *
        ∫ x, (x - t) ^ 2 ∂(ProbabilityTheory.cond (expMeasure r) (Ioi t)) ∧
      cre (expMeasure r) = ∫ x, x ∂(expMeasure r) ∧
      cre (expMeasure r) = (1 / 2) * exponentialPDFReal r 0 * ∫ x, x ^ 2 ∂(expMeasure r) := by
  let _ := isProbabilityMeasure_expMeasure hr; let _ := isDFR_expMeasure hr
  have h2 := integrable_pow_expMeasure hr 2
  have hem : AEMeasurable (exponentialPDFReal r) volume :=
    (measurable_exponentialPDFReal r).aemeasurable
  have hnn := ae_of_all volume (exponentialPDFReal_nonneg hr)
  have hdf := corollary8_dcre_of_isDFR expMeasure_eq_withDensity_ofReal hem hnn h2 ht
    (survivalFun_expMeasure_pos hr t) (hasDerivWithinAt_cdf_expMeasure hr ht)
  have hrhs : (1 / 2) * hazardRate (expMeasure r) (exponentialPDFReal r) t *
      ∫ x, (x - t) ^ 2 ∂(ProbabilityTheory.cond (expMeasure r) (Ioi t)) = r⁻¹ := by
    rw [hazardRate_expMeasure hr ht, integral_sub_sq_cond_expMeasure hr ht]; field_simp [hr.ne']
  have hd_eq : dcre (expMeasure r) t = r⁻¹ :=
    le_antisymm (hdf.2.trans_eq hrhs) (meanResidualLife_expMeasure hr ht ▸ hdf.1)
  have hcd := corollary8_cre_of_isDFR expMeasure_eq_withDensity_ofReal hem hnn expMeasure_Iio_zero
    h2 (hasDerivWithinAt_cdf_expMeasure hr le_rfl)
  have hcrhs : (1 / 2) * exponentialPDFReal r 0 * ∫ x, x ^ 2 ∂(expMeasure r) = r⁻¹ := by
    rw [exponentialPDFReal_eq_of_nonneg hr le_rfl, mul_zero, exp_zero, mul_one,
      integral_sq_expMeasure hr]; field_simp [hr.ne']
  have hc_eq : cre (expMeasure r) = r⁻¹ :=
    le_antisymm (hcd.2.trans_eq hcrhs) (integral_id_expMeasure hr ▸ hcd.1)
  exact ⟨hd_eq, hc_eq, hd_eq.trans (meanResidualLife_expMeasure hr ht).symm, hd_eq.trans hrhs.symm,
    hc_eq.trans (integral_id_expMeasure hr).symm, hc_eq.trans hcrhs.symm⟩
end Corollary8AndRemark9

/-! ### Corollary 9 and Proposition 11 (Affine invariance and integral characterization) -/
section Corollary9AndProp11
private lemma probMap (μ : Measure ℝ) [IsProbabilityMeasure μ] {φ : ℝ → ℝ} (hm : Measurable φ) :
    IsProbabilityMeasure (μ.map φ) :=
  (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
private lemma cdf_map_strictMono {μ : Measure ℝ} [IsProbabilityMeasure μ] {φ φ_inv : ℝ → ℝ}
    (hφ : StrictMono φ) (hm : Measurable φ) (hr : RightInverse φ_inv φ) (y : ℝ) :
    cdf (μ.map φ) y = cdf μ (φ_inv y) := by
  have _ := probMap μ hm; rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply hm measurableSet_Iic, show φ ⁻¹' Iic y = Iic (φ_inv y) from by
      ext; simp only [mem_preimage, mem_Iic]; (conv_lhs => rw [← hr y]); exact hφ.le_iff_le]
private lemma mem_intervalDomain_map_strictMono {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {φ φ_inv : ℝ → ℝ} (hφ : StrictMono φ) (hm : Measurable φ) (hr : RightInverse φ_inv φ)
    {τ₁ τ₂ : ℝ} (h : (τ₁, τ₂) ∈ intervalDomain (μ.map φ)) :
    (φ_inv τ₁, φ_inv τ₂) ∈ intervalDomain μ := by
  simpa only [mem_intervalDomain_iff, cdf_map_strictMono hφ hm hr] using h
private lemma cdf_map_affine {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b y : ℝ} (ha : 0 < a) :
    cdf (μ.map fun x ↦ a * x + b) y = cdf μ ((y - b) / a) := cdf_map_strictMono
  (φ := fun x ↦ a * x + b) (φ_inv := fun z ↦ (z - b) / a) (fun _ _ _ ↦ by nlinarith)
  (by fun_prop) (fun x ↦ by dsimp; field_simp [ha.ne']; ring) y
/-- Corollary 9: interval-domain membership under `x ↦ a * x + b`. -/
theorem mem_intervalDomain_map_affine_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b τ₁ τ₂ : ℝ}
    (ha : 0 < a) : (τ₁, τ₂) ∈ intervalDomain (μ.map fun x ↦ a * x + b) ↔
      ((τ₁ - b) / a, (τ₂ - b) / a) ∈ intervalDomain μ := by
  simp only [mem_intervalDomain_iff, cdf_map_affine ha]
/-- Eq (48): $m_{aX+b, 1}(\tau_1, \tau_2) = a\,m_{X,1}((\tau_1 - b)/a, (\tau_2 - b)/a)$. -/
theorem dtMrl_map_affine {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b τ₁ τ₂ : ℝ} (ha : 0 < a)
    (h : ((τ₁ - b) / a, (τ₂ - b) / a) ∈ intervalDomain μ) :
    dtMrl (μ.map fun x ↦ a * x + b) τ₁ τ₂ = a * dtMrl μ ((τ₁ - b) / a) ((τ₂ - b) / a) := by
  have _ := probMap μ (by fun_prop : Measurable fun x ↦ a * x + b)
  have hm := (mem_intervalDomain_map_affine_iff ha).mpr h
  have haff y : a⁻¹ * y + -b / a = (y - b) / a := by field_simp [ha.ne']; ring
  let G u := (survivalFun μ u - survivalFun μ ((τ₂ - b) / a)) /
    (survivalFun μ ((τ₁ - b) / a) - survivalFun μ ((τ₂ - b) / a))
  rw [dtMrl_eq_integral_ratio hm, dtMrl_eq_integral_ratio h, ← intervalIntegral.integral_of_le
    (lt_of_mem_intervalDomain hm).le, ← intervalIntegral.integral_of_le
    (lt_of_mem_intervalDomain h).le, show (fun y ↦ (survivalFun (μ.map fun x ↦ a * x + b) y -
      survivalFun (μ.map fun x ↦ a * x + b) τ₂) / (survivalFun (μ.map fun x ↦ a * x + b) τ₁ -
      survivalFun (μ.map fun x ↦ a * x + b) τ₂)) = fun y ↦ G (a⁻¹ * y + -b / a) from funext
      fun y ↦ by simp only [G, survivalFun_def, cdf_map_affine ha, haff],
    intervalIntegral.integral_comp_mul_add G (inv_ne_zero ha.ne') (-b / a), smul_eq_mul, inv_inv,
    haff τ₁, haff τ₂]
private lemma crie_map_affine_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b τ₂ s₁ s₂ : ℝ}
    (ha : 0 < a) (h : crie μ ((s₁ - b) / a) ((τ₂ - b) / a) ≤ crie μ ((s₂ - b) / a) ((τ₂ - b) / a)) :
    crie (μ.map fun x ↦ a * x + b) s₁ τ₂ ≤ crie (μ.map fun x ↦ a * x + b) s₂ τ₂ := by
  rw [crie_map_affine ha, crie_map_affine ha]; exact mul_le_mul_of_nonneg_left h ha.le
/-- Corollary 9 (local DCRIE affine closure). -/
theorem isDCRIEOn_map_affine {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ} (ha : 0 < a)
    {D : Set ℝ} {τ₂ : ℝ} (h : IsDCRIEOn μ ((fun y ↦ (y - b) / a) '' D) ((τ₂ - b) / a)) :
    IsDCRIEOn (μ.map fun x ↦ a * x + b) D τ₂ := fun t₁ ht₁ t₂ ht₂ hle ↦ crie_map_affine_le ha
  (h ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩ (div_le_div_of_nonneg_right (sub_le_sub_right hle b) ha.le))
/-- Corollary 9 (local ICRIE affine closure). -/
theorem isICRIEOn_map_affine {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ} (ha : 0 < a)
    {D : Set ℝ} {τ₂ : ℝ} (h : IsICRIEOn μ ((fun y ↦ (y - b) / a) '' D) ((τ₂ - b) / a)) :
    IsICRIEOn (μ.map fun x ↦ a * x + b) D τ₂ := fun t₁ ht₁ t₂ ht₂ hle ↦ crie_map_affine_le ha
  (h ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩ (div_le_div_of_nonneg_right (sub_le_sub_right hle b) ha.le))
/-- Corollary 9 (global DCRIE closure under positive affine transformations). -/
theorem isDCRIE_map_affine {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ} (ha : 0 < a)
    (h : IsDCRIE μ) : IsDCRIE (μ.map fun x ↦ a * x + b) := fun _ _ ht₁ _ ht₂ hle ↦
  crie_map_affine_le ha (h _ ((mem_intervalDomain_map_affine_iff ha).mp ht₁)
    ((mem_intervalDomain_map_affine_iff ha).mp ht₂)
    (div_le_div_of_nonneg_right (sub_le_sub_right hle b) ha.le))
/-- Proposition 11 identity (eq (49)). -/
theorem dtMrl_sub_crie_eq_integral {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) : dtMrl μ τ₁ τ₂ - crie μ τ₁ τ₂ = ∫ x in Ioc τ₁ τ₂,
      ((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) *
        (Real.log ((survivalFun μ x - survivalFun μ τ₂) /
          (survivalFun μ τ₁ - survivalFun μ τ₂)) + 1) := by
  have hU : IntegrableOn (fun x ↦ (survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ -
      survivalFun μ τ₂)) (Ioc τ₁ τ₂) := ((integrableOn_survivalFun_Ioc μ τ₁ τ₂).sub
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))).div_const _
  rw [dtMrl_eq_integral_ratio h, crie_def, ← integral_sub hU (integrableOn_crie_integrand h)]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by simp only [negMulLog_def]; ring
/-- Proposition 11 (eq (49), DCRIE inequality characterization). -/
theorem crie_le_dtMrl_iff_integral_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) : crie μ τ₁ τ₂ ≤ dtMrl μ τ₁ τ₂ ↔ 0 ≤ ∫ x in Ioc τ₁ τ₂,
      ((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) *
        (Real.log ((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ -
          survivalFun μ τ₂)) + 1) := by rw [← sub_nonneg, dtMrl_sub_crie_eq_integral h]
/-- Proposition 11 (eq (49), ICRIE inequality characterization). -/
theorem dtMrl_le_crie_iff_integral_nonpos {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ₁ τ₂ : ℝ}
    (h : (τ₁, τ₂) ∈ intervalDomain μ) : dtMrl μ τ₁ τ₂ ≤ crie μ τ₁ τ₂ ↔ ∫ x in Ioc τ₁ τ₂,
      ((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ - survivalFun μ τ₂)) *
        (Real.log ((survivalFun μ x - survivalFun μ τ₂) / (survivalFun μ τ₁ -
          survivalFun μ τ₂)) + 1) ≤ 0 := by rw [← sub_nonpos, dtMrl_sub_crie_eq_integral h]
end Corollary9AndProp11

/-! ### Corrected Theorem 11 limit (`crie μ τ₁ τ₂ → 0` and `dtMrl μ τ₁ τ₂ → 0` as `τ₁ ↑ τ₂`) -/
section Theorem11Limit
private lemma crie_eq_zero_of_not_mem {μ : Measure ℝ} {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂)
    (hnot : (τ₁, τ₂) ∉ intervalDomain μ) : crie μ τ₁ τ₂ = 0 := by
  rw [mem_intervalDomain_iff, not_lt] at hnot; rw [crie_def]; simp [show survivalFun μ τ₁ -
    survivalFun μ τ₂ = 0 from by rw [survivalFun_def, survivalFun_def, le_antisymm
      (monotone_cdf μ h) hnot, sub_self]]
private lemma tendsto_zero_of_nonneg_le_sub {g : ℝ → ℝ} {τ₂ : ℝ} (h0 : ∀ τ₁ < τ₂, 0 ≤ g τ₁)
    (hle : ∀ τ₁ < τ₂, g τ₁ ≤ τ₂ - τ₁) : Tendsto g (𝓝[<] τ₂) (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [sub_self] using
    ((continuous_sub_left τ₂).continuousAt (x := τ₂)).tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_of_mem self_mem_nhdsWithin fun _ h ↦ h0 _ h)
    (eventually_of_mem self_mem_nhdsWithin fun _ h ↦ hle _ h)
/-- Upper bound `crie μ τ₁ τ₂ ≤ τ₂ - τ₁` for any `τ₁ ≤ τ₂` (correcting Theorem 11's claim). -/
theorem crie_le_sub {μ : Measure ℝ} {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂) : crie μ τ₁ τ₂ ≤ τ₂ - τ₁ := by
  by_cases hdom : (τ₁, τ₂) ∈ intervalDomain μ
  · rw [crie_def]; have hle := setIntegral_mono_on (integrableOn_crie_integrand hdom)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))) measurableSet_Ioc
      fun _ hx ↦ by
        have hu : 0 ≤ (survivalFun μ _ - survivalFun μ τ₂) / (survivalFun μ τ₁ -
          survivalFun μ τ₂) := div_nonneg (sub_nonneg.mpr (antitone_survivalFun μ hx.2))
          (survivalFun_sub_pos_of_mem_intervalDomain hdom).le
        exact (negMulLog_le_one_sub_self hu).trans (sub_le_self _ hu)
    rwa [setIntegral_const, smul_eq_mul, volume_real_Ioc_of_le h, mul_one] at hle
  · rw [crie_eq_zero_of_not_mem h hdom]; exact sub_nonneg.mpr h
/-- Corrected Theorem 11 limit: $\lim_{\tau_1 \uparrow \tau_2} H(X; \tau_1, \tau_2) = 0$. -/
theorem tendsto_crie_nhdsLT_eq_zero (μ : Measure ℝ) (τ₂ : ℝ) :
    Tendsto (fun τ₁ ↦ crie μ τ₁ τ₂) (𝓝[<] τ₂) (𝓝 0) :=
  tendsto_zero_of_nonneg_le_sub (fun τ₁ hτ₁ ↦ by
    by_cases h : (τ₁, τ₂) ∈ intervalDomain μ
    · exact crie_nonneg h
    · exact (crie_eq_zero_of_not_mem hτ₁.le h).ge) fun _ h ↦ crie_le_sub h.le
/-- Upper bound `dtMrl μ τ₁ τ₂ ≤ τ₂ - τ₁` for any `τ₁ ≤ τ₂`. -/
theorem dtMrl_le_sub {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂) :
    dtMrl μ τ₁ τ₂ ≤ τ₂ - τ₁ := (dtMrl_le_sub_of_le h).2
/-- Left-hand limit $\lim_{\tau_1 \uparrow \tau_2} m_{X,1}(\tau_1, \tau_2) = 0$. -/
theorem tendsto_dtMrl_nhdsLT_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ₂ : ℝ) :
    Tendsto (fun τ₁ ↦ dtMrl μ τ₁ τ₂) (𝓝[<] τ₂) (𝓝 0) := tendsto_zero_of_nonneg_le_sub
  (fun _ h ↦ (dtMrl_le_sub_of_le h.le).1) fun _ h ↦ (dtMrl_le_sub_of_le h.le).2
end Theorem11Limit

end Papers.arxiv_2603_16037
