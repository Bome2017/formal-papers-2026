module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Płociniczak, Hubert Woszczek,
   "Error of discretization of Caputo fractional derivative in weighted spaces",
   arXiv:2604.22470, https://arxiv.org/abs/2604.22470. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Weighted Lebesgue and Sobolev Spaces, Muckenhoupt Weights, and the L1 Scheme

This module defines the functional-analytic and numerical structures used to analyze the L1
discretization of the Caputo fractional derivative in weighted Sobolev spaces on $(0, T)$:

* Weighted Lebesgue spaces $L^p_\omega(0, T)$ with measure $\omega(t)\,\mathrm{d}t$ on $(0, T)$
  and integral representations of the weighted $L^p_\omega$ norm.
* Interval Muckenhoupt $A_p(0, T)$ weights and integrability of the dual weight
  $\omega^{-1/(p-1)}$.
* Weighted Sobolev spaces $W^{s,p}_\omega(0, T)$, their norms and $W^{2,p}_\omega$-seminorms,
  $L^1$ integrability of derivatives under Muckenhoupt $A_p$ weights via Hölder's inequality,
  fundamental theorem of calculus identities on subintervals, and Riemann–Liouville integrability
  of the first derivative.
* Uniform grid points $t_n = n(T/N)$, L1 quadrature weights $b_i = (i+1)^{1-\alpha} - i^{1-\alpha}$,
  the L1 discretization operator $\delta_\tau^\alpha$, and its equivalence with the piecewise-linear
  integral form.
* Cell dual-weight norms $W_j$, the weight modulus $\Lambda(\omega, \tau)$, and the pointwise
  truncation error $R_n(y) = |D^\alpha y(t_n) - \delta_\tau^\alpha y(t_n)|$.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2604_22470

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### 1. Weighted Lebesgue Space $L^p_\omega(0, T)$ -/

section WeightedLp

/-- The weighted Lebesgue measure $\omega(t)\,\mathrm{d}t$ restricted to $(0, T)$. -/
noncomputable def weightedIntervalMeasure (T : ℝ) (ω : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 T)).withDensity (fun t ↦ ENNReal.ofReal (ω t))

/-- Definitional unfolding of `weightedIntervalMeasure`. -/
theorem weightedIntervalMeasure_def (T : ℝ) (ω : ℝ → ℝ) :
    weightedIntervalMeasure T ω =
      (volume.restrict (Ioo 0 T)).withDensity (fun t ↦ ENNReal.ofReal (ω t)) := by
  unfold weightedIntervalMeasure; rfl

/-- Membership in the weighted Lebesgue space $L^p_\omega(0, T)$. -/
def MemWeightedLp (T p : ℝ) (ω : ℝ → ℝ) (y : ℝ → ℝ) : Prop :=
  MemLp y (ENNReal.ofReal p) (weightedIntervalMeasure T ω)

/-- Definitional unfolding of `MemWeightedLp`. -/
theorem memWeightedLp_def (T p : ℝ) (ω : ℝ → ℝ) (y : ℝ → ℝ) :
    MemWeightedLp T p ω y = MemLp y (ENNReal.ofReal p) (weightedIntervalMeasure T ω) := by
  unfold MemWeightedLp; rfl

/-- Unfolding equivalence for `MemWeightedLp`. -/
@[simp, grind =]
theorem memWeightedLp_iff {T p : ℝ} {ω : ℝ → ℝ} {y : ℝ → ℝ} :
    MemWeightedLp T p ω y ↔ MemLp y (ENNReal.ofReal p) (weightedIntervalMeasure T ω) := by
  unfold MemWeightedLp; exact Iff.rfl

/-- The weighted Lebesgue norm $\|y\|_{L^p_\omega(0, T)}$. -/
noncomputable def weightedLpNorm (T p : ℝ) (ω : ℝ → ℝ) (y : ℝ → ℝ) : ℝ :=
  (eLpNorm y (ENNReal.ofReal p) (weightedIntervalMeasure T ω)).toReal

/-- Definitional unfolding of `weightedLpNorm`. -/
theorem weightedLpNorm_def (T p : ℝ) (ω : ℝ → ℝ) (y : ℝ → ℝ) :
    weightedLpNorm T p ω y =
      (eLpNorm y (ENNReal.ofReal p) (weightedIntervalMeasure T ω)).toReal := by
  unfold weightedLpNorm; rfl

/-- `weightedLpNorm` is always nonnegative. -/
theorem weightedLpNorm_nonneg (T p : ℝ) (ω : ℝ → ℝ) (y : ℝ → ℝ) :
    0 ≤ weightedLpNorm T p ω y := by
  rw [weightedLpNorm_def]; exact ENNReal.toReal_nonneg

/-- `weightedLpNorm` vanishes on the zero function. -/
@[simp]
theorem weightedLpNorm_zero (T p : ℝ) (ω : ℝ → ℝ) : weightedLpNorm T p ω 0 = 0 := by
  simp [weightedLpNorm_def]

/-- `weightedLpNorm` is positively homogeneous under scalar multiplication. -/
theorem weightedLpNorm_const_smul (T p c : ℝ) (ω : ℝ → ℝ) (y : ℝ → ℝ) :
    weightedLpNorm T p ω (c • y) = |c| * weightedLpNorm T p ω y := by
  rw [weightedLpNorm_def, weightedLpNorm_def, eLpNorm_const_smul, ENNReal.toReal_mul,
    toReal_eNorm, Real.norm_eq_abs]

/-- Monotonicity of `weightedLpNorm` under almost-everywhere pointwise modulus domination. -/
theorem weightedLpNorm_mono_of_ae_le {T p : ℝ} {ω : ℝ → ℝ} {y z : ℝ → ℝ}
    (hy : AEStronglyMeasurable y (weightedIntervalMeasure T ω))
    (hz : MemWeightedLp T p ω z)
    (h : ∀ᵐ t ∂weightedIntervalMeasure T ω, |y t| ≤ |z t|) :
    weightedLpNorm T p ω y ≤ weightedLpNorm T p ω z := by
  rw [memWeightedLp_iff] at hz
  rw [weightedLpNorm_def, weightedLpNorm_def]
  refine ENNReal.toReal_mono hz.eLpNorm_lt_top.ne (eLpNorm_mono_ae hy ?_)
  filter_upwards [h] with t ht
  simpa only [Real.norm_eq_abs] using ht

private lemma lintegral_enorm_rpow_weighted_eq {T p : ℝ} (hp : 0 < p) {ω : ℝ → ℝ}
    (hω_meas : AEMeasurable (fun t ↦ ENNReal.ofReal (ω t)) (volume.restrict (Ioo 0 T)))
    {y : ℝ → ℝ} (hy : MemWeightedLp T p ω y) :
    (∫⁻ t, ‖y t‖ₑ ^ p ∂weightedIntervalMeasure T ω) =
      ∫⁻ t in Ioo 0 T, ENNReal.ofReal (|y t| ^ p * ω t) := by
  rw [memWeightedLp_iff] at hy
  rw [weightedIntervalMeasure_def, lintegral_withDensity_eq_lintegral_mul₀' hω_meas
    (hy.aestronglyMeasurable.eNorm.pow_const p)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
  dsimp only [Pi.mul_apply]
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
    mul_comm (ENNReal.ofReal (ω t)), ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) p)]

private lemma integrableOn_rpow_mul_of_memWeightedLp {T p : ℝ} (hp : 1 ≤ p) {ω : ℝ → ℝ}
    (hω : ∀ t ∈ Ioo 0 T, 0 ≤ ω t)
    (hω_meas : AEMeasurable (fun t ↦ ENNReal.ofReal (ω t)) (volume.restrict (Ioo 0 T)))
    {y : ℝ → ℝ} (hy : MemWeightedLp T p ω y) :
    IntegrableOn (fun t ↦ |y t| ^ p * ω t) (Ioo 0 T) := by
  have hy' := memWeightedLp_iff.mp hy
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let μ₀ : Measure ℝ := volume.restrict (Ioo 0 T)
  let w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (ω t)
  have hω_ae_meas : AEMeasurable ω μ₀ := by
    have heq : ω =ᵐ[μ₀] fun t ↦ (w t).toReal := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp only [w]; rw [ENNReal.toReal_ofReal (hω t ht)]
    exact (ENNReal.measurable_toReal.comp_aemeasurable hω_meas).congr heq.symm
  obtain ⟨y_m, hy_sm, hy_ae⟩ := hy'.aestronglyMeasurable
  have hae_eq : (fun t ↦ |y t| ^ p * ω t) =ᵐ[μ₀] (fun t ↦ |y_m t| ^ p * ω t) := by
    let w' : ℝ → ℝ≥0∞ := hω_meas.mk w
    have hy_ae' : y =ᵐ[μ₀.withDensity w'] y_m :=
      (withDensity_congr_ae hω_meas.ae_eq_mk) ▸ hy_ae
    rw [EventuallyEq, ae_withDensity_iff_ae_restrict hω_meas.measurable_mk] at hy_ae'
    have hsupp_meas : MeasurableSet {x : ℝ | w' x ≠ 0} :=
      (hω_meas.measurable_mk (measurableSet_singleton 0)).compl
    rw [ae_restrict_iff' hsupp_meas] at hy_ae'
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hω_meas.ae_eq_mk, hy_ae']
      with t ht hwt hyt
    by_cases hw0 : w t = 0
    · have hω0 : ω t = 0 := by
        have h1 : (w t).toReal = (0 : ℝ≥0∞).toReal := congrArg ENNReal.toReal hw0
        dsimp only [w] at h1; rwa [ENNReal.toReal_ofReal (hω t ht), ENNReal.toReal_zero] at h1
      simp [hω0]
    · dsimp only [w] at hw0; rw [hwt] at hw0; rw [hyt hw0]
  have hmeas : AEStronglyMeasurable (fun t ↦ |y t| ^ p * ω t) μ₀ :=
    (((hy_sm.measurable.norm.pow_const p).aemeasurable.mul hω_ae_meas).aestronglyMeasurable).congr
      hae_eq.symm
  have hfin_lint : (∫⁻ t in Ioo 0 T, ENNReal.ofReal (|y t| ^ p * ω t)) < ∞ := by
    rw [← lintegral_enorm_rpow_weighted_eq hp0 hω_meas hy]
    have he := hy'.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      hy'.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp0.le] at he
    have hpow := ENNReal.rpow_lt_top_of_nonneg hp0.le he.ne
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hen : (fun t ↦ ‖|y t| ^ p * ω t‖ₑ) =ᵐ[μ₀] fun t ↦ ENNReal.ofReal (|y t| ^ p * ω t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hω t ht))]
  rwa [lintegral_congr_ae hen]

/-- Raising the weighted $L^p_\omega(0, T)$ norm to the $p$-th power yields the weighted integral
$\int_0^T |y(t)|^p \omega(t)\,\mathrm{d}t$. -/
theorem weightedLpNorm_rpow_eq_integral {T p : ℝ} (hp : 1 ≤ p) {ω : ℝ → ℝ}
    (hω : ∀ t ∈ Ioo 0 T, 0 ≤ ω t)
    (hω_meas : AEMeasurable (fun t ↦ ENNReal.ofReal (ω t)) (volume.restrict (Ioo 0 T)))
    {y : ℝ → ℝ} (hy : MemWeightedLp T p ω y) :
    (weightedLpNorm T p ω y) ^ p = ∫ t in Ioo 0 T, |y t| ^ p * ω t := by
  have hy' := memWeightedLp_iff.mp hy
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hint := integrableOn_rpow_mul_of_memWeightedLp hp hω hω_meas hy
  have hnn : 0 ≤ᶠ[ae (volume.restrict (Ioo 0 T))] fun t ↦ |y t| ^ p * ω t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hω t ht)
  have hrpow_toReal :
      (eLpNorm y (ENNReal.ofReal p) (weightedIntervalMeasure T ω)).toReal ^ p =
        ((eLpNorm y (ENNReal.ofReal p) (weightedIntervalMeasure T ω)) ^ p).toReal :=
    ENNReal.toReal_rpow _ _
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.1, weightedLpNorm_def, hrpow_toReal,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      hy'.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    lintegral_enorm_rpow_weighted_eq hp0 hω_meas hy]

/-- Integral representation $\|y\|_{L^p_\omega(0, T)} =
\left(\int_0^T |y(t)|^p \omega(t)\,\mathrm{d}t\right)^{1/p}$. -/
theorem weightedLpNorm_eq_rpow_integral {T p : ℝ} (hp : 1 ≤ p) {ω : ℝ → ℝ}
    (hω : ∀ t ∈ Ioo 0 T, 0 ≤ ω t)
    (hω_meas : AEMeasurable (fun t ↦ ENNReal.ofReal (ω t)) (volume.restrict (Ioo 0 T)))
    {y : ℝ → ℝ} (hy : MemWeightedLp T p ω y) :
    weightedLpNorm T p ω y = (∫ t in Ioo 0 T, |y t| ^ p * ω t) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [← weightedLpNorm_rpow_eq_integral hp hω hω_meas hy,
    ← Real.rpow_mul (weightedLpNorm_nonneg T p ω y), mul_one_div_cancel hp0.ne', Real.rpow_one]

end WeightedLp

/-! ### 2. Interval Muckenhoupt $A_p(0, T)$ Weights -/

section IntervalMuckenhoupt

/-- The Muckenhoupt $A_p(0, T)$ characteristic $[\omega]_{A_p(0, T)}$ on $(0, T)$. -/
noncomputable def intervalMuckenhouptConst (T p : ℝ) (ω : ℝ → ℝ) : ℝ≥0∞ :=
  MeasureTheory.muckenhouptConst (volume.restrict (Ioo 0 T)) p (fun t ↦ ENNReal.ofReal (ω t))

/-- Definitional unfolding of `intervalMuckenhouptConst`. -/
theorem intervalMuckenhouptConst_def (T p : ℝ) (ω : ℝ → ℝ) :
    intervalMuckenhouptConst T p ω =
      MeasureTheory.muckenhouptConst (volume.restrict (Ioo 0 T)) p
        (fun t ↦ ENNReal.ofReal (ω t)) := by
  unfold intervalMuckenhouptConst; rfl

/-- Predicate asserting that $\omega : \mathbb{R} \to \mathbb{R}$ is nonnegative on $(0, T)$ and
belongs to the Muckenhoupt class $A_p(0, T)$. -/
def IsIntervalMuckenhouptWeight (T p : ℝ) (ω : ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 T, 0 ≤ ω t) ∧
    MeasureTheory.IsMuckenhouptWeight (volume.restrict (Ioo 0 T)) p (fun t ↦ ENNReal.ofReal (ω t))

/-- Definitional unfolding of `IsIntervalMuckenhouptWeight`. -/
theorem isIntervalMuckenhouptWeight_def (T p : ℝ) (ω : ℝ → ℝ) :
    IsIntervalMuckenhouptWeight T p ω =
      ((∀ t ∈ Ioo 0 T, 0 ≤ ω t) ∧
        MeasureTheory.IsMuckenhouptWeight (volume.restrict (Ioo 0 T)) p
          (fun t ↦ ENNReal.ofReal (ω t))) := by
  unfold IsIntervalMuckenhouptWeight; rfl

/-- Unfolding equivalence for `IsIntervalMuckenhouptWeight`. -/
@[simp, grind =]
theorem isIntervalMuckenhouptWeight_iff {T p : ℝ} {ω : ℝ → ℝ} :
    IsIntervalMuckenhouptWeight T p ω ↔
      (∀ t ∈ Ioo 0 T, 0 ≤ ω t) ∧
        MeasureTheory.IsMuckenhouptWeight (volume.restrict (Ioo 0 T)) p
          (fun t ↦ ENNReal.ofReal (ω t)) := by
  unfold IsIntervalMuckenhouptWeight; exact Iff.rfl

/-- Extract the restricted `MeasureTheory.IsMuckenhouptWeight` predicate from
`IsIntervalMuckenhouptWeight`. -/
theorem IsIntervalMuckenhouptWeight.isMuckenhouptWeight_restrict {T p : ℝ} {ω : ℝ → ℝ}
    (hω : IsIntervalMuckenhouptWeight T p ω) :
    MeasureTheory.IsMuckenhouptWeight (volume.restrict (Ioo 0 T)) p
      (fun t ↦ ENNReal.ofReal (ω t)) :=
  (isIntervalMuckenhouptWeight_iff.mp hω).2

/-- Nonnegativity of an interval Muckenhoupt weight on $(0, T)$. -/
theorem IsIntervalMuckenhouptWeight.nonneg_on {T p : ℝ} {ω : ℝ → ℝ}
    (hω : IsIntervalMuckenhouptWeight T p ω) : ∀ t ∈ Ioo 0 T, 0 ≤ ω t :=
  (isIntervalMuckenhouptWeight_iff.mp hω).1

/-- Almost-everywhere measurability of $t \mapsto \mathrm{ofReal}(\omega(t))$ on $(0, T)$. -/
theorem IsIntervalMuckenhouptWeight.aemeasurable_ofReal {T p : ℝ} {ω : ℝ → ℝ}
    (hω : IsIntervalMuckenhouptWeight T p ω) :
    AEMeasurable (fun t ↦ ENNReal.ofReal (ω t)) (volume.restrict (Ioo 0 T)) :=
  (isIntervalMuckenhouptWeight_iff.mp hω).2.1

/-- An interval Muckenhoupt weight is strictly positive almost everywhere on $(0, T)$. -/
theorem IsIntervalMuckenhouptWeight.ae_pos {T p : ℝ} {ω : ℝ → ℝ}
    (hω : IsIntervalMuckenhouptWeight T p ω) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), 0 < ω t := by
  filter_upwards [(isIntervalMuckenhouptWeight_iff.mp hω).2.2.1] with t ht
  exact ENNReal.ofReal_pos.mp ht.1

private lemma aestronglyMeasurable_of_weighted {T p : ℝ} {ω : ℝ → ℝ}
    (hω : IsIntervalMuckenhouptWeight T p ω) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (weightedIntervalMeasure T ω)) :
    AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioo 0 T)
  let w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (ω t)
  let w' : ℝ → ℝ≥0∞ := hω.aemeasurable_ofReal.mk w
  obtain ⟨f', hf'_sm, hf'_ae⟩ := hf
  have hf'_ae' : f =ᵐ[μ₀.withDensity w'] f' :=
    (withDensity_congr_ae hω.aemeasurable_ofReal.ae_eq_mk) ▸ hf'_ae
  rw [EventuallyEq, ae_withDensity_iff_ae_restrict hω.aemeasurable_ofReal.measurable_mk] at hf'_ae'
  have hsupp_meas : MeasurableSet {x : ℝ | w' x ≠ 0} :=
    (hω.aemeasurable_ofReal.measurable_mk (measurableSet_singleton 0)).compl
  rw [ae_restrict_iff' hsupp_meas] at hf'_ae'
  refine ⟨f', hf'_sm, ?_⟩
  filter_upwards [(isIntervalMuckenhouptWeight_iff.mp hω).2.2.1,
    hω.aemeasurable_ofReal.ae_eq_mk, hf'_ae'] with t ht hwt hft
  have hne : w t ≠ 0 := ht.1.ne'
  dsimp only [w] at hne; rw [hwt] at hne; exact hft hne

private lemma lintegral_rpow_neg_lt_top_of_muckenhoupt {T p : ℝ} (hT : 0 < T) (hp : 1 < p)
    {ω : ℝ → ℝ} (hω : IsIntervalMuckenhouptWeight T p ω) :
    (∫⁻ s in Ioo 0 T, (ENNReal.ofReal (ω s)) ^ (-(1 / (p - 1)))) < ∞ := by
  have hω_m := (isIntervalMuckenhouptWeight_iff.mp hω).2
  let μ₀ : Measure ℝ := volume.restrict (Ioo 0 T)
  let w : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (ω s)
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hsub : Ioo 0 T ⊆ ball (T / 2) T := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
  have hinter : ball (T / 2) T ∩ Ioo 0 T = Ioo 0 T := inter_eq_right.mpr hsub
  have hμB : μ₀ (ball (T / 2) T) = ENNReal.ofReal T := by
    dsimp only [μ₀]
    rw [Measure.restrict_apply measurableSet_ball, hinter, Real.volume_Ioo, sub_zero]
  have hμB0 : 0 < μ₀ (ball (T / 2) T) := hμB ▸ ENNReal.ofReal_pos.mpr hT
  have hμBtop : μ₀ (ball (T / 2) T) < ∞ := hμB ▸ ENNReal.ofReal_lt_top
  have hprod : (⨍⁻ s in ball (T / 2) T, w s ∂μ₀) *
      (⨍⁻ s in ball (T / 2) T, w s ^ (-(1 / (p - 1))) ∂μ₀) ^ (p - 1) < ∞ :=
    (mul_rpow_setLAverage_le_muckenhouptConst μ₀ p w (T / 2) hT).trans_lt hω_m.2.2
  have hlint_pos : 0 < ∫⁻ s in ball (T / 2) T, w s ∂μ₀ := by
    rw [pos_iff_ne_zero]; intro h0
    rw [lintegral_eq_zero_iff' hω.aemeasurable_ofReal.restrict] at h0
    have hnull : μ₀.restrict (ball (T / 2) T) univ = 0 := by
      have hae0 : ∀ᵐ s ∂μ₀.restrict (ball (T / 2) T), False := by
        filter_upwards [ae_restrict_of_ae hω_m.2.1, h0] with s hs hws; exact hs.1.ne' hws
      simpa using ae_iff.mp hae0
    rw [Measure.restrict_apply_univ] at hnull; exact hμB0.ne' hnull
  have havg1_pos : 0 < ⨍⁻ s in ball (T / 2) T, w s ∂μ₀ := by
    rw [setLAverage_eq]; exact ENNReal.div_pos hlint_pos.ne' hμBtop.ne
  have havg2_pow_top : (⨍⁻ s in ball (T / 2) T, w s ^ (-(1 / (p - 1))) ∂μ₀) ^ (p - 1) < ∞ := by
    by_contra hge; rw [not_lt, top_le_iff] at hge
    rw [hge, ENNReal.mul_top havg1_pos.ne'] at hprod; exact lt_irrefl ∞ hprod
  have havg2_top : (⨍⁻ s in ball (T / 2) T, w s ^ (-(1 / (p - 1))) ∂μ₀) < ∞ := by
    by_contra hge; rw [not_lt, top_le_iff] at hge
    rw [hge, ENNReal.top_rpow_of_pos hp1] at havg2_pow_top; exact lt_irrefl ∞ havg2_pow_top
  rw [setLAverage_eq, ENNReal.div_lt_iff (.inl hμB0.ne') (.inl hμBtop.ne),
    ENNReal.top_mul hμB0.ne'] at havg2_top
  have hrest : μ₀.restrict (ball (T / 2) T) = μ₀ := by
    dsimp only [μ₀]; rw [Measure.restrict_restrict measurableSet_ball, hinter]
  rwa [hrest] at havg2_top

/-- The conjugate weight $\omega(s)^{-1/(p-1)}$ is integrable on $(0, T)$ for every interval
Muckenhoupt $A_p(0, T)$ weight $\omega$. -/
theorem IsIntervalMuckenhouptWeight.integrableOn_rpow_neg {T p : ℝ} (hT : 0 < T) (hp : 1 < p)
    {ω : ℝ → ℝ} (hω : IsIntervalMuckenhouptWeight T p ω) :
    IntegrableOn (fun s ↦ (ω s) ^ (-(1 / (p - 1)))) (Ioo 0 T) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hω_meas : AEMeasurable ω μ₀ := by
    have heq : ω =ᵐ[μ₀] fun s ↦ (ENNReal.ofReal (ω s)).toReal := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [ENNReal.toReal_ofReal (hω.nonneg_on s hs)]
    exact (ENNReal.measurable_toReal.comp_aemeasurable hω.aemeasurable_ofReal).congr heq.symm
  refine ⟨(hω_meas.pow_const (-(1 / (p - 1)))).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hae : (fun s ↦ ‖(ω s) ^ (-(1 / (p - 1)))‖ₑ) =ᵐ[μ₀]
      fun s ↦ (ENNReal.ofReal (ω s)) ^ (-(1 / (p - 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hω.ae_pos] with s hs hs_pos
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (hω.nonneg_on s hs) _),
      ENNReal.ofReal_rpow_of_pos hs_pos]
  rw [lintegral_congr_ae hae]
  exact lintegral_rpow_neg_lt_top_of_muckenhoupt hT hp hω

end IntervalMuckenhoupt

/-! ### 3. Weighted Sobolev Space $W^{s,p}_\omega(0, T)$ -/

section WeightedSobolev

/-- Membership in the weighted Sobolev space $W^{s,p}_\omega(0, T)$ of order $s \in \mathbb{N}$:
derivatives up to order $s$ lie in $L^p_\omega(0, T)$, and for every $k < s$, the $k$-th derivative
is continuous on $[0, T]$ with weak derivative $y^{(k+1)}$ on $(0, T)$. -/
def MemWeightedSobolev (T : ℝ) (s : ℕ) (p : ℝ) (ω : ℝ → ℝ) (y : ℝ → ℝ) : Prop :=
  (∀ k ≤ s, MemWeightedLp T p ω (iteratedDeriv k y)) ∧
    (∀ k < s, ContinuousOn (iteratedDeriv k y) (Icc 0 T) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (iteratedDeriv k y) (iteratedDeriv (k + 1) y) 1)

/-- Definitional unfolding of `MemWeightedSobolev`. -/
theorem memWeightedSobolev_def (T : ℝ) (s : ℕ) (p : ℝ) (ω : ℝ → ℝ) (y : ℝ → ℝ) :
    MemWeightedSobolev T s p ω y =
      ((∀ k ≤ s, MemWeightedLp T p ω (iteratedDeriv k y)) ∧
        (∀ k < s, ContinuousOn (iteratedDeriv k y) (Icc 0 T) ∧
          TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
            (iteratedDeriv k y) (iteratedDeriv (k + 1) y) 1)) := by
  unfold MemWeightedSobolev; rfl

/-- Unfolding equivalence for `MemWeightedSobolev`. -/
@[simp, grind =]
theorem memWeightedSobolev_iff {T : ℝ} {s : ℕ} {p : ℝ} {ω : ℝ → ℝ} {y : ℝ → ℝ} :
    MemWeightedSobolev T s p ω y ↔
      (∀ k ≤ s, MemWeightedLp T p ω (iteratedDeriv k y)) ∧
        (∀ k < s, ContinuousOn (iteratedDeriv k y) (Icc 0 T) ∧
          TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
            (iteratedDeriv k y) (iteratedDeriv (k + 1) y) 1) := by
  unfold MemWeightedSobolev; exact Iff.rfl

/-- Constructor for `MemWeightedSobolev` when each derivative of order $k < s$ is continuous on
$[0, T]$ and classically differentiable on $(0, T)$ with integrable $(k+1)$-th derivative. -/
theorem memWeightedSobolev_of_hasDerivAt {T : ℝ} {s : ℕ} {p : ℝ} {ω : ℝ → ℝ}
    {y : ℝ → ℝ}
    (hlp : ∀ k ≤ s, MemWeightedLp T p ω (iteratedDeriv k y))
    (hcont : ∀ k < s, ContinuousOn (iteratedDeriv k y) (Icc 0 T))
    (hderiv : ∀ k < s, ∀ t ∈ Ioo 0 T, HasDerivAt (iteratedDeriv k y) (iteratedDeriv (k + 1) y t) t)
    (hint : ∀ k < s, IntegrableOn (iteratedDeriv (k + 1) y) (Ioo 0 T)) :
    MemWeightedSobolev T s p ω y := by
  rw [memWeightedSobolev_iff]
  refine ⟨hlp, fun k hk ↦ ⟨hcont k hk, ?_⟩⟩
  have hprim :=
    (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo 0 T, isOpen_Ioo⟩) (v := 1)
      (iteratedDeriv k y 0)).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left (hint k hk))
  have hae : (fun t : ℝ ↦ iteratedDeriv k y 0 + ∫ r in (0 : ℝ)..t, iteratedDeriv (k + 1) y r) =ᵐ[
      volume.restrict (Ioo 0 T)] iteratedDeriv k y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
      ((hcont k hk).mono (Icc_subset_Icc_right ht.2.le))
      (fun r hr ↦ hderiv k hk r ⟨hr.1, hr.2.trans ht.2⟩)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
        ((hint k hk).mono_set (Ioo_subset_Ioo_right ht.2.le)))
    linarith
  exact (hprim.congr_ae hae).congr_ae_deriv (EventuallyEq.of_eq (zero_add _))

/-- The weighted Sobolev norm $\|y\|_{W^{s,p}_\omega(0, T)} =
\left(\int_0^T \left(\sum_{k=0}^s |y^{(k)}(t)|^p\right) \omega(t)\,\mathrm{d}t\right)^{1/p}$. -/
noncomputable def weightedSobolevNorm (T : ℝ) (s : ℕ) (p : ℝ) (ω : ℝ → ℝ) (y : ℝ → ℝ) : ℝ :=
  (∫ t in Ioo 0 T, (∑ k ∈ Finset.range (s + 1), |iteratedDeriv k y t| ^ p) * ω t) ^ (1 / p)

/-- Definitional unfolding of `weightedSobolevNorm`. -/
theorem weightedSobolevNorm_def (T : ℝ) (s : ℕ) (p : ℝ) (ω : ℝ → ℝ) (y : ℝ → ℝ) :
    weightedSobolevNorm T s p ω y =
      (∫ t in Ioo 0 T,
        (∑ k ∈ Finset.range (s + 1), |iteratedDeriv k y t| ^ p) * ω t) ^ (1 / p) := by
  unfold weightedSobolevNorm; rfl

/-- The weighted Sobolev seminorm $[y]_{W^{2,p}_\omega(0, T)} = \|y''\|_{L^p_\omega(0, T)}$. -/
noncomputable def weightedSobolevSeminorm2 (T p : ℝ) (ω : ℝ → ℝ) (y : ℝ → ℝ) : ℝ :=
  weightedLpNorm T p ω (iteratedDeriv 2 y)

/-- Definitional unfolding of `weightedSobolevSeminorm2`. -/
theorem weightedSobolevSeminorm2_def (T p : ℝ) (ω : ℝ → ℝ) (y : ℝ → ℝ) :
    weightedSobolevSeminorm2 T p ω y = weightedLpNorm T p ω (iteratedDeriv 2 y) := by
  unfold weightedSobolevSeminorm2; rfl

/-- Membership of the $k$-th derivative ($k \le s$) in $L^p_\omega(0, T)$. -/
theorem MemWeightedSobolev.memWeightedLp_iteratedDeriv {T : ℝ} {s : ℕ} {p : ℝ} {ω : ℝ → ℝ}
    {y : ℝ → ℝ} (hy : MemWeightedSobolev T s p ω y) {k : ℕ} (hk : k ≤ s) :
    MemWeightedLp T p ω (iteratedDeriv k y) :=
  (memWeightedSobolev_iff.mp hy).1 k hk

/-- Membership of the first derivative $y'$ in $L^p_\omega(0, T)$ when $1 \le s$. -/
theorem MemWeightedSobolev.memWeightedLp_deriv {T : ℝ} {s : ℕ} {p : ℝ} {ω : ℝ → ℝ}
    {y : ℝ → ℝ} (hy : MemWeightedSobolev T s p ω y) (hs : 1 ≤ s) :
    MemWeightedLp T p ω (deriv y) := by
  rw [← iteratedDeriv_one]; exact hy.memWeightedLp_iteratedDeriv hs

/-- Membership of the second derivative $y''$ in $L^p_\omega(0, T)$ when $2 \le s$. -/
theorem MemWeightedSobolev.memWeightedLp_secondDeriv {T : ℝ} {s : ℕ} {p : ℝ} {ω : ℝ → ℝ}
    {y : ℝ → ℝ} (hy : MemWeightedSobolev T s p ω y) (hs : 2 ≤ s) :
    MemWeightedLp T p ω (iteratedDeriv 2 y) :=
  hy.memWeightedLp_iteratedDeriv hs

/-- Monotonicity of `MemWeightedSobolev` with respect to the regularity order $s_1 \le s_2$. -/
theorem MemWeightedSobolev.mono_order {T : ℝ} {s₁ s₂ : ℕ} {p : ℝ} {ω : ℝ → ℝ} {y : ℝ → ℝ}
    (hy : MemWeightedSobolev T s₂ p ω y) (hs : s₁ ≤ s₂) :
    MemWeightedSobolev T s₁ p ω y := by
  rw [memWeightedSobolev_iff] at hy ⊢
  exact ⟨fun k hk ↦ hy.1 k (hk.trans hs), fun k hk ↦ hy.2 k (hk.trans_le hs)⟩

/-- Nonnegativity of `weightedSobolevNorm` when $\omega \ge 0$ on $(0, T)$. -/
theorem weightedSobolevNorm_nonneg {T : ℝ} (s : ℕ) (p : ℝ) {ω : ℝ → ℝ}
    (hω : ∀ t ∈ Ioo 0 T, 0 ≤ ω t) (y : ℝ → ℝ) :
    0 ≤ weightedSobolevNorm T s p ω y := by
  rw [weightedSobolevNorm_def]
  refine Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_) _
  exact mul_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (hω t ht)

private lemma integrableOn_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {E : Set ℝ} (h : ∀ i ∈ s, IntegrableOn (f i) E) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun t ↦ ∑ i ∈ insert a s, f i t) = f a + fun t ↦ ∑ i ∈ s, f i t := by
      ext t; simp [Finset.sum_insert ha]
    rw [heq]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma weightedLpNorm_iteratedDeriv_le_weightedSobolevNorm {T p : ℝ} (hp : 1 ≤ p)
    {ω : ℝ → ℝ} (hω : ∀ t ∈ Ioo 0 T, 0 ≤ ω t)
    (hω_meas : AEMeasurable (fun t ↦ ENNReal.ofReal (ω t)) (volume.restrict (Ioo 0 T)))
    {s k : ℕ} (hk : k ≤ s) {y : ℝ → ℝ} (hy : MemWeightedSobolev T s p ω y) :
    weightedLpNorm T p ω (iteratedDeriv k y) ≤ weightedSobolevNorm T s p ω y := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [weightedLpNorm_eq_rpow_integral hp hω hω_meas (hy.memWeightedLp_iteratedDeriv hk),
    weightedSobolevNorm_def]
  refine Real.rpow_le_rpow
    (setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hω t ht)) ?_ (by positivity)
  have hintk := integrableOn_rpow_mul_of_memWeightedLp hp hω hω_meas
    (hy.memWeightedLp_iteratedDeriv hk)
  have hint_sum : IntegrableOn
      (fun t ↦ (∑ j ∈ Finset.range (s + 1), |iteratedDeriv j y t| ^ p) * ω t) (Ioo 0 T) := by
    have heq : (fun t ↦ (∑ j ∈ Finset.range (s + 1), |iteratedDeriv j y t| ^ p) * ω t) =
        fun t ↦ ∑ j ∈ Finset.range (s + 1), |iteratedDeriv j y t| ^ p * ω t := by
      ext t; rw [Finset.sum_mul]
    rw [heq]
    exact integrableOn_finset_sum' (Finset.range (s + 1)) fun j hj ↦
      integrableOn_rpow_mul_of_memWeightedLp hp hω hω_meas
        (hy.memWeightedLp_iteratedDeriv (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  refine setIntegral_mono_on hintk hint_sum measurableSet_Ioo fun t ht ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (hω t ht)
  exact Finset.single_le_sum (f := fun j ↦ |iteratedDeriv j y t| ^ p)
    (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Domination $\|y'\|_{L^p_\omega(0, T)} \le \|y\|_{W^{1,p}_\omega(0, T)}$ for $1 \le p$. -/
theorem weightedLpNorm_deriv_le_weightedSobolevNorm_one {T p : ℝ} (hp : 1 ≤ p) {ω : ℝ → ℝ}
    (hω : ∀ t ∈ Ioo 0 T, 0 ≤ ω t)
    (hω_meas : AEMeasurable (fun t ↦ ENNReal.ofReal (ω t)) (volume.restrict (Ioo 0 T)))
    {y : ℝ → ℝ} (hy : MemWeightedSobolev T 1 p ω y) :
    weightedLpNorm T p ω (deriv y) ≤ weightedSobolevNorm T 1 p ω y := by
  rw [← iteratedDeriv_one]
  exact weightedLpNorm_iteratedDeriv_le_weightedSobolevNorm hp hω hω_meas le_rfl hy

/-- Domination $[y]_{W^{2,p}_\omega(0, T)} \le \|y\|_{W^{2,p}_\omega(0, T)}$ for $1 \le p$. -/
theorem weightedSobolevSeminorm2_le_weightedSobolevNorm_two {T p : ℝ} (hp : 1 ≤ p) {ω : ℝ → ℝ}
    (hω : ∀ t ∈ Ioo 0 T, 0 ≤ ω t)
    (hω_meas : AEMeasurable (fun t ↦ ENNReal.ofReal (ω t)) (volume.restrict (Ioo 0 T)))
    {y : ℝ → ℝ} (hy : MemWeightedSobolev T 2 p ω y) :
    weightedSobolevSeminorm2 T p ω y ≤ weightedSobolevNorm T 2 p ω y := by
  rw [weightedSobolevSeminorm2_def]
  exact weightedLpNorm_iteratedDeriv_le_weightedSobolevNorm hp hω hω_meas le_rfl hy

/-- For $y \in W^{s,p}_\omega(0, T)$ with $\omega \in A_p(0, T)$ ($0 < T$, $1 < p$) and $k < s$,
the $(k+1)$-th derivative $y^{(k+1)}$ is Lebesgue integrable on $(0, T)$ by Hölder's inequality. -/
theorem MemWeightedSobolev.integrableOn_iteratedDeriv_succ {T p : ℝ} (hT : 0 < T) (hp : 1 < p)
    {ω : ℝ → ℝ} (hω : IsIntervalMuckenhouptWeight T p ω) {s : ℕ} {y : ℝ → ℝ}
    (hy : MemWeightedSobolev T s p ω y) {k : ℕ} (hk : k < s) :
    IntegrableOn (iteratedDeriv (k + 1) y) (Ioo 0 T) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioo 0 T)
  let w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (ω t)
  let f : ℝ → ℝ := iteratedDeriv (k + 1) y
  have hf_lp := memWeightedLp_iff.mp (hy.memWeightedLp_iteratedDeriv hk)
  have hω_m := (isIntervalMuckenhouptWeight_iff.mp hω).2
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hmeas : AEStronglyMeasurable f μ₀ :=
    aestronglyMeasurable_of_weighted hω hf_lp.aestronglyMeasurable
  have hfin : HasFiniteIntegral f μ₀ := by
    rw [HasFiniteIntegral]
    have hae : (fun t ↦ ‖f t‖ₑ) =ᵐ[μ₀]
        fun t ↦ (‖f t‖ₑ * w t ^ (1 / p)) * w t ^ (-(1 / p)) := by
      filter_upwards [hω_m.2.1] with t ⟨ht0, httop⟩
      dsimp only [w]
      rw [mul_assoc, ← ENNReal.rpow_add _ _ ht0.ne' httop.ne, add_neg_cancel, ENNReal.rpow_zero,
        mul_one]
    rw [lintegral_congr_ae hae]
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ₀ hpq
      (hmeas.eNorm.mul (hω.aemeasurable_ofReal.pow_const (1 / p)))
      (hω.aemeasurable_ofReal.pow_const (-(1 / p)))
    have h1_lt : (∫⁻ t, (‖f t‖ₑ * w t ^ (1 / p)) ^ p ∂μ₀) < ∞ := by
      have hcongr : (fun t ↦ (‖f t‖ₑ * w t ^ (1 / p)) ^ p) =
          ((fun t ↦ ENNReal.ofReal (ω t)) * fun t ↦ ‖f t‖ₑ ^ p) := by
        ext t; dsimp only [w, Pi.mul_apply]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one, mul_comm]
      rw [hcongr, ← lintegral_withDensity_eq_lintegral_mul₀' hω.aemeasurable_ofReal
        (hf_lp.aestronglyMeasurable.eNorm.pow_const p)]
      have he := hf_lp.eLpNorm_lt_top
      rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        hf_lp.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp0.le]
        at he
      have hpow := ENNReal.rpow_lt_top_of_nonneg hp0.le he.ne
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
    have h2_lt : (∫⁻ t, (w t ^ (-(1 / p))) ^ q ∂μ₀) < ∞ := by
      have hcongr : (fun t ↦ (w t ^ (-(1 / p))) ^ q) = fun t ↦ w t ^ (-(1 / (p - 1))) := by
        ext t; rw [← ENNReal.rpow_mul]; congr 1; dsimp only [q]; field_simp [hp0.ne', hp1.ne']
      rw [hcongr]; exact lintegral_rpow_neg_lt_top_of_muckenhoupt hT hp hω
    exact hholder.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) h1_lt.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) h2_lt.ne))
  exact ⟨hmeas, hfin⟩

/-- For $y \in W^{s,p}_\omega(0, T)$ ($0 < T$) and $k < s$, the $k$-th derivative $y^{(k)}$ is
classically differentiable almost everywhere on $(0, T)$ with derivative $y^{(k+1)}$. -/
theorem MemWeightedSobolev.ae_hasDerivAt_iteratedDeriv {T : ℝ} (hT : 0 < T) {s : ℕ} {p : ℝ}
    {ω : ℝ → ℝ} {y : ℝ → ℝ} (hy : MemWeightedSobolev T s p ω y) {k : ℕ} (hk : k < s) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      HasDerivAt (iteratedDeriv k y) (iteratedDeriv (k + 1) y t) t := by
  have hy' := (memWeightedSobolev_iff.mp hy).2 k hk
  have hae := hy'.2.ae_hasDerivAt (hy'.1.mono Ioo_subset_Icc_self) EventuallyEq.rfl hT.le
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae] with t ht ht_mem
  exact ht (by rw [uIoc_of_le hT.le]; exact Ioo_subset_Ioc_self ht_mem)

private lemma intervalIntegral_iteratedDeriv_eq_sub {T p : ℝ} (hT : 0 < T) (hp : 1 < p)
    {ω : ℝ → ℝ} (hω : IsIntervalMuckenhouptWeight T p ω) {s k : ℕ} (hk : k < s) {y : ℝ → ℝ}
    (hy : MemWeightedSobolev T s p ω y) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∫ t in a..b, iteratedDeriv (k + 1) y t = iteratedDeriv k y b - iteratedDeriv k y a := by
  have hy' := (memWeightedSobolev_iff.mp hy).2 k hk
  exact hy'.2.integral_eq_sub (hy.integrableOn_iteratedDeriv_succ hT hp hω hk) hy'.1
    EventuallyEq.rfl ⟨ha, by linarith⟩ ⟨by linarith, hb⟩

/-- Fundamental theorem of calculus for $y'$ on $[a, b] \subseteq [0, T]$ when
$y \in W^{s,p}_\omega(0, T)$ ($1 \le s$) and $\omega \in A_p(0, T)$. -/
theorem MemWeightedSobolev.intervalIntegral_deriv_eq_sub {T p : ℝ} (hT : 0 < T) (hp : 1 < p)
    {ω : ℝ → ℝ} (hω : IsIntervalMuckenhouptWeight T p ω) {s : ℕ} (hs : 1 ≤ s) {y : ℝ → ℝ}
    (hy : MemWeightedSobolev T s p ω y) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∫ t in a..b, deriv y t = y b - y a := by
  simpa only [zero_add, iteratedDeriv_zero, iteratedDeriv_one] using
    intervalIntegral_iteratedDeriv_eq_sub hT hp hω (k := 0) hs hy ha hab hb

/-- Fundamental theorem of calculus for $y''$ on $[a, b] \subseteq [0, T]$ when
$y \in W^{s,p}_\omega(0, T)$ ($2 \le s$) and $\omega \in A_p(0, T)$. -/
theorem MemWeightedSobolev.intervalIntegral_secondDeriv_eq_sub {T p : ℝ} (hT : 0 < T) (hp : 1 < p)
    {ω : ℝ → ℝ} (hω : IsIntervalMuckenhouptWeight T p ω) {s : ℕ} (hs : 2 ≤ s) {y : ℝ → ℝ}
    (hy : MemWeightedSobolev T s p ω y) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ∫ t in a..b, iteratedDeriv 2 y t = deriv y b - deriv y a := by
  simpa only [iteratedDeriv_one] using
    intervalIntegral_iteratedDeriv_eq_sub hT hp hω (k := 1) hs hy ha hab hb

/-- For $y \in W^{s,p}_\omega(0, T)$ ($1 \le s$) and $\omega \in A_p(0, T)$, the Riemann–Liouville
fractional integral $I_{0^+}^{1-\alpha} y'(t)$ exists for almost every $t \in (0, T)$. -/
theorem MemWeightedSobolev.ae_riemannLiouvilleIntegrable_deriv {α T p : ℝ} (hα1 : α < 1)
    (hT : 0 < T) (hp : 1 < p) {ω : ℝ → ℝ} (hω : IsIntervalMuckenhouptWeight T p ω)
    {s : ℕ} (hs : 1 ≤ s) {y : ℝ → ℝ} (hy : MemWeightedSobolev T s p ω y) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), RiemannLiouvilleIntegrable (1 - α) 0 (deriv y) t := by
  let β : ℝ := 1 - α
  have hβ : 0 < β := sub_pos.mpr hα1
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  let μ₀ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hdy_int : Integrable (deriv y) μ₀ := by
    have h0 := hy.integrableOn_iteratedDeriv_succ hT hp hω (k := 0) hs
    rwa [iteratedDeriv_one] at h0
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < q.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let F : ℝ × ℝ → ℝ≥0∞ := S.indicator fun q ↦
    ENNReal.ofReal ((q.1 - q.2) ^ (β - 1) / Real.Gamma β) * ‖deriv y q.2‖ₑ
  have hF_meas : AEMeasurable F (μ₀.prod μ₀) := by
    refine AEMeasurable.indicator ?_ hS
    exact ((ENNReal.measurable_ofReal.comp
      (((measurable_fst.sub measurable_snd).pow_const (β - 1)).div_const _)).aemeasurable).mul
      (hdy_int.1.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hrhs_lt : (∫⁻ u, ∫⁻ t, F (t, u) ∂μ₀ ∂μ₀) < ∞ := by
    have hbound : ∀ u ∈ Ioo 0 T,
        (∫⁻ t, F (t, u) ∂μ₀) ≤ ENNReal.ofReal (T ^ β / (β * Real.Gamma β)) * ‖deriv y u‖ₑ := by
      intro u hu
      obtain ⟨hu0, huT⟩ := mem_Ioo.mp hu
      have hcongr : (fun t ↦ F (t, u)) =ᵐ[μ₀]
          (Ioo u T).indicator fun t ↦
            ENNReal.ofReal ((t - u) ^ (β - 1) / Real.Gamma β) * ‖deriv y u‖ₑ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        by_cases hut : u < t
        · have hmem : t ∈ Ioo u T := ⟨hut, ht.2⟩
          simp [F, S, hut, indicator_of_mem hmem]
        · simp [F, S, hut]
      have hsub : Ioo u T ⊆ Ioo 0 T := Ioo_subset_Ioo_left hu0.le
      rw [lintegral_congr_ae hcongr]; dsimp only [μ₀]
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
      have hm_u : AEMeasurable
          (fun t : ℝ ↦ ENNReal.ofReal ((t - u) ^ (β - 1) / Real.Gamma β))
          (volume.restrict (Ioo u T)) :=
        (ENNReal.measurable_ofReal.comp
          (((measurable_id.sub_const u).pow_const (β - 1)).div_const _)).aemeasurable
      rw [lintegral_mul_const'' _ hm_u]
      refine mul_le_mul_left ?_ _
      have hint_pow : IntervalIntegrable (fun v : ℝ ↦ v ^ (β - 1)) volume 0 (T - u) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hint_sub : IntegrableOn (fun t : ℝ ↦ (t - u) ^ (β - 1) / Real.Gamma β) (Ioo u T) := by
        have h1 : IntervalIntegrable (fun t : ℝ ↦ (t - u) ^ (β - 1)) volume u T := by
          simpa [sub_self] using hint_pow.comp_sub_right u
        exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le huT.le).mp h1).div_const _
      have hnn : 0 ≤ᶠ[ae (volume.restrict (Ioo u T))]
          fun t : ℝ ↦ (t - u) ^ (β - 1) / Real.Gamma β := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.1).le _) hG.le
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sub hnn]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_div, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le huT.le,
        intervalIntegral.integral_comp_sub_right (fun v : ℝ ↦ v ^ (β - 1)) u,
        sub_self, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
        Real.zero_rpow hβ.ne', sub_zero, div_div, mul_comm β]
      gcongr; linarith [hu0]
    refine (lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; exact hbound u hu)).trans_lt ?_
    rw [lintegral_const_mul'' _ hdy_int.1.eNorm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdy_int.2
  rw [← lintegral_lintegral_swap (f := fun t u ↦ F (t, u)) hF_meas] at hrhs_lt
  have hae_fin : ∀ᵐ t ∂μ₀, (∫⁻ u, F (t, u) ∂μ₀) < ∞ :=
    ae_lt_top' (hF_meas.lintegral_prod_right') hrhs_lt.ne
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_fin] with t ht ht_fin
  rw [riemannLiouvilleIntegrable_iff]
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  refine ⟨(((measurable_const.sub measurable_id).pow_const (β - 1)).div_const
    _).aestronglyMeasurable.smul (hdy_int.1.mono_measure (Measure.restrict_mono hsub le_rfl)), ?_⟩
  rw [HasFiniteIntegral]
  have hcongr_t : (∫⁻ u, F (t, u) ∂μ₀) =
      ∫⁻ u in Ioo 0 t, ‖((t - u) ^ (β - 1) / Real.Gamma β) • deriv y u‖ₑ := by
    have hfn : (fun u ↦ F (t, u)) =ᵐ[μ₀]
        (Ioo 0 t).indicator fun u ↦
          ENNReal.ofReal ((t - u) ^ (β - 1) / Real.Gamma β) * ‖deriv y u‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      by_cases hut : u < t
      · have hmem : u ∈ Ioo 0 t := ⟨hu.1, hut⟩
        simp [F, S, hut, indicator_of_mem hmem]
      · simp [F, S, hut]
    rw [lintegral_congr_ae hfn]; dsimp only [μ₀]
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [smul_eq_mul, eNorm_mul,
      Real.eNorm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _) hG.le)]
  rwa [← hcongr_t]

/-- For $y \in W^{s,p}_\omega(0, T)$ ($2 \le s$) and every $t \in [0, T]$, the Riemann–Liouville
fractional integral $I_{0^+}^{1-\alpha} y'(t)$ exists everywhere because $y'$ is continuous on
$[0, T]$. -/
theorem MemWeightedSobolev.riemannLiouvilleIntegrable_deriv_of_two {α T p : ℝ} (hα1 : α < 1)
    {ω : ℝ → ℝ} {s : ℕ} (hs : 2 ≤ s) {y : ℝ → ℝ} (hy : MemWeightedSobolev T s p ω y)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    RiemannLiouvilleIntegrable (1 - α) 0 (deriv y) t := by
  have hcont : ContinuousOn (deriv y) (Icc 0 T) := by
    simpa only [iteratedDeriv_one] using ((memWeightedSobolev_iff.mp hy).2 1 hs).1
  exact ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα1)
    (hcont.mono (Icc_subset_Icc_right ht.2))

end WeightedSobolev

/-! ### 4. Uniform Grid and the L1 Discretization Scheme -/

section L1Scheme

/-- Uniform grid point $t_n = n(T/N)$ on $[0, T]$. -/
noncomputable def gridPoint (T : ℝ) (N n : ℕ) : ℝ :=
  (n : ℝ) * (T / (N : ℝ))

/-- Definitional unfolding of `gridPoint`. -/
theorem gridPoint_def (T : ℝ) (N n : ℕ) :
    gridPoint T N n = (n : ℝ) * (T / (N : ℝ)) := by
  unfold gridPoint; rfl

/-- The initial grid point $t_0 = 0$. -/
@[simp]
theorem gridPoint_zero (T : ℝ) (N : ℕ) : gridPoint T N 0 = 0 := by
  simp [gridPoint_def]

/-- Recurrence $t_{n+1} = t_n + T/N$ for uniform grid points. -/
theorem gridPoint_succ (T : ℝ) (N n : ℕ) :
    gridPoint T N (n + 1) = gridPoint T N n + T / (N : ℝ) := by
  simp [gridPoint_def, add_mul]

/-- Step size identity $t_{n+1} - t_n = T/N$. -/
theorem gridPoint_sub_self_succ (T : ℝ) (N n : ℕ) :
    gridPoint T N (n + 1) - gridPoint T N n = T / (N : ℝ) := by
  rw [gridPoint_succ, add_sub_cancel_left]

/-- Every grid point $t_n$ with $n \le N$ lies in $[0, T]$ when $0 \le T$. -/
theorem gridPoint_mem_Icc {T : ℝ} (hT : 0 ≤ T) {N n : ℕ} (hn : n ≤ N) :
    gridPoint T N n ∈ Icc 0 T := by
  rw [gridPoint_def, mem_Icc]
  refine ⟨by positivity, ?_⟩
  rcases eq_or_ne N 0 with rfl | hN
  · simp [Nat.le_zero.mp hn, hT]
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [mul_div_assoc', div_le_iff₀ hN_pos]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hT).trans_eq (mul_comm _ _)

/-- Strict monotonicity of $n \mapsto t_n$ when $0 < T$ and $0 < N$. -/
theorem gridPoint_strictMono {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    StrictMono (gridPoint T N) := by
  intro m n hmn
  rw [gridPoint_def, gridPoint_def]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) (div_pos hT (Nat.cast_pos.mpr hN))

/-- L1 quadrature weight $b_i = (i + 1)^{1-\alpha} - i^{1-\alpha}$. -/
noncomputable def l1Weight (α : ℝ) (i : ℕ) : ℝ :=
  ((i + 1 : ℕ) : ℝ) ^ (1 - α) - (i : ℝ) ^ (1 - α)

/-- Definitional unfolding of `l1Weight`. -/
theorem l1Weight_def (α : ℝ) (i : ℕ) :
    l1Weight α i = ((i + 1 : ℕ) : ℝ) ^ (1 - α) - (i : ℝ) ^ (1 - α) := by
  unfold l1Weight; rfl

/-- Base L1 weight $b_0 = 1$ for $\alpha < 1$. -/
@[simp]
theorem l1Weight_zero {α : ℝ} (hα : α < 1) : l1Weight α 0 = 1 := by
  simp [l1Weight_def, Real.zero_rpow (sub_ne_zero.mpr hα.ne')]

/-- Positivity $b_i > 0$ for all $i \in \mathbb{N}$ when $\alpha < 1$. -/
theorem l1Weight_pos {α : ℝ} (hα : α < 1) (i : ℕ) : 0 < l1Weight α i := by
  rw [l1Weight_def, sub_pos]
  exact Real.rpow_lt_rpow (Nat.cast_nonneg i) (Nat.cast_lt.mpr (Nat.lt_succ_self i))
    (sub_pos.mpr hα)

/-- Strict antitonicity $b_{i+1} < b_i$ of the L1 weights for $0 < \alpha < 1$. -/
theorem l1Weight_strictAnti {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAnti (l1Weight α) := by
  refine strictAnti_nat_of_succ_lt fun i ↦ ?_
  let β : ℝ := 1 - α
  have hβ0 : 0 < β := sub_pos.mpr hα1
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt (fun t : ℝ ↦ t ^ β) (β * x ^ (β - 1)) x := fun x hx ↦ by
    simpa [mul_comm] using ((hasDerivAt_id' x).rpow_const (p := β) (Or.inl hx.ne'))
  obtain ⟨c₁, hc₁, hslope1⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ β)
    (fun t : ℝ ↦ β * t ^ (β - 1)) (Nat.cast_lt.mpr (Nat.lt_succ_self i))
    (Real.continuous_rpow_const hβ0.le).continuousOn
    (fun t ht ↦ hderiv t ((Nat.cast_nonneg i).trans_lt ht.1))
  obtain ⟨c₂, hc₂, hslope2⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ β)
    (fun t : ℝ ↦ β * t ^ (β - 1)) (Nat.cast_lt.mpr (Nat.lt_succ_self (i + 1)))
    (Real.continuous_rpow_const hβ0.le).continuousOn
    (fun t ht ↦ hderiv t ((Nat.cast_nonneg (i + 1)).trans_lt ht.1))
  have hdiff1 : ((i + 1 : ℕ) : ℝ) - (i : ℝ) = 1 := by push_cast; ring
  have hdiff2 : ((i + 1 + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
  rw [hdiff1, div_one] at hslope1
  rw [hdiff2, div_one] at hslope2
  rw [l1Weight_def, l1Weight_def]
  change ((i + 1 + 1 : ℕ) : ℝ) ^ β - ((i + 1 : ℕ) : ℝ) ^ β <
    ((i + 1 : ℕ) : ℝ) ^ β - (i : ℝ) ^ β
  rw [← hslope2, ← hslope1]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg
    ((Nat.cast_nonneg i).trans_lt hc₁.1) (hc₁.2.trans hc₂.1) (by linarith)) hβ0

/-- Telescoping sum of L1 weight differences
$\sum_{i=1}^{n-1} (b_{n-i-1} - b_{n-i}) = b_0 - b_{n-1}$ for $1 \le n$. -/
theorem sum_l1Weight_diff (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.Ico 1 n, (l1Weight α (n - i - 1) - l1Weight α (n - i))) =
      l1Weight α 0 - l1Weight α (n - 1) := by
  have _ := hn
  rw [Finset.sum_Ico_eq_sum_range]
  have hrew : (∑ k ∈ Finset.range (n - 1),
      (l1Weight α (n - (1 + k) - 1) - l1Weight α (n - (1 + k)))) =
      ∑ k ∈ Finset.range (n - 1),
        (l1Weight α (n - 1 - 1 - k) - l1Weight α (n - 1 - 1 - k + 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; congr 2 <;> omega
  rw [hrew, Finset.sum_range_reflect (fun j ↦ l1Weight α j - l1Weight α (j + 1)) (n - 1),
    Finset.sum_range_sub' (l1Weight α) (n - 1)]

/-- The L1 discretization $\delta_\tau^\alpha y(t_n)$ of the Caputo derivative on the uniform grid
$t_n = n(T/N)$, set to $0$ at $n = 0$. -/
noncomputable def l1Scheme (α T : ℝ) (N : ℕ) (y : ℝ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else ((T / (N : ℝ)) ^ (-α) / Real.Gamma (2 - α)) *
    (y (gridPoint T N n) - l1Weight α (n - 1) * y 0 -
      ∑ i ∈ Finset.Ico 1 n, (l1Weight α (n - i - 1) - l1Weight α (n - i)) * y (gridPoint T N i))

/-- Definitional unfolding of `l1Scheme`. -/
theorem l1Scheme_def (α T : ℝ) (N : ℕ) (y : ℝ → ℝ) (n : ℕ) :
    l1Scheme α T N y n =
      if n = 0 then 0
      else ((T / (N : ℝ)) ^ (-α) / Real.Gamma (2 - α)) *
        (y (gridPoint T N n) - l1Weight α (n - 1) * y 0 -
          ∑ i ∈ Finset.Ico 1 n,
            (l1Weight α (n - i - 1) - l1Weight α (n - i)) * y (gridPoint T N i)) := by
  unfold l1Scheme; rfl

/-- At $n = 0$, the L1 scheme evaluates to $0$. -/
@[simp]
theorem l1Scheme_zero (α T : ℝ) (N : ℕ) (y : ℝ → ℝ) : l1Scheme α T N y 0 = 0 := by
  simp [l1Scheme_def]

/-- At $n = 1$ (with $\alpha < 1$), $\delta_\tau^\alpha y(t_1) =
\frac{\tau^{-\alpha}}{\Gamma(2 - \alpha)}(y(t_1) - y(0))$. -/
theorem l1Scheme_one {α : ℝ} (hα : α < 1) (T : ℝ) (N : ℕ) (y : ℝ → ℝ) :
    l1Scheme α T N y 1 =
      ((T / (N : ℝ)) ^ (-α) / Real.Gamma (2 - α)) * (y (gridPoint T N 1) - y 0) := by
  simp [l1Scheme_def, l1Weight_zero hα]

/-- Additivity of `l1Scheme` in the function argument. -/
theorem l1Scheme_add (α T : ℝ) (N : ℕ) (y z : ℝ → ℝ) (n : ℕ) :
    l1Scheme α T N (y + z) n = l1Scheme α T N y n + l1Scheme α T N z n := by
  rw [l1Scheme_def, l1Scheme_def, l1Scheme_def]
  split_ifs with hn
  · simp
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

/-- Subtractivity of `l1Scheme` in the function argument. -/
theorem l1Scheme_sub (α T : ℝ) (N : ℕ) (y z : ℝ → ℝ) (n : ℕ) :
    l1Scheme α T N (y - z) n = l1Scheme α T N y n - l1Scheme α T N z n := by
  rw [l1Scheme_def, l1Scheme_def, l1Scheme_def]
  split_ifs with hn
  · simp
  · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring

/-- Homogeneity of `l1Scheme` under real scalar multiplication. -/
theorem l1Scheme_const_smul (α T c : ℝ) (N : ℕ) (y : ℝ → ℝ) (n : ℕ) :
    l1Scheme α T N (c • y) n = c * l1Scheme α T N y n := by
  rw [l1Scheme_def, l1Scheme_def]
  split_ifs with hn
  · simp
  · simp only [Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ i ∈ Finset.Ico 1 n,
        (l1Weight α (n - i - 1) - l1Weight α (n - i)) * (c * y (gridPoint T N i))) =
        c * ∑ i ∈ Finset.Ico 1 n,
          (l1Weight α (n - i - 1) - l1Weight α (n - i)) * y (gridPoint T N i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; ring

private lemma intervalIntegral_gridPoint_rpow {α T : ℝ} (hα : α < 1) (hT : 0 < T)
    {N : ℕ} (hN : 0 < N) {n j : ℕ} (hj : j < n) :
    (∫ s in gridPoint T N j..gridPoint T N (j + 1), (gridPoint T N n - s) ^ (-α)) =
      (T / (N : ℝ)) ^ (1 - α) / (1 - α) * l1Weight α (n - j - 1) := by
  let τ : ℝ := T / (N : ℝ)
  have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hN)
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-α)) (gridPoint T N n),
    integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring]
  have ha : gridPoint T N n - gridPoint T N (j + 1) = ((n - j - 1 : ℕ) : ℝ) * τ := by
    rw [gridPoint_def, gridPoint_def, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; dsimp only [τ]; ring
  have hb : gridPoint T N n - gridPoint T N j = ((n - j - 1 + 1 : ℕ) : ℝ) * τ := by
    rw [gridPoint_def, gridPoint_def, show n - j - 1 + 1 = n - j by omega,
      Nat.cast_sub (by omega)]
    dsimp only [τ]; ring
  rw [ha, hb, Real.mul_rpow (Nat.cast_nonneg _) hτ.le, Real.mul_rpow (Nat.cast_nonneg _) hτ.le,
    l1Weight_def]
  dsimp only [τ]; ring

private lemma abel_sum_l1Weight {α : ℝ} (hα : α < 1) (f : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ j ∈ Finset.range n, l1Weight α (n - j - 1) * (f (j + 1) - f j)) =
      f n - l1Weight α (n - 1) * f 0 -
        ∑ i ∈ Finset.Ico 1 n, (l1Weight α (n - i - 1) - l1Weight α (n - i)) * f i := by
  have hsplit : (∑ j ∈ Finset.range n, l1Weight α (n - j - 1) * (f (j + 1) - f j)) =
      (∑ j ∈ Finset.range n, l1Weight α (n - j - 1) * f (j + 1)) -
        ∑ j ∈ Finset.range n, l1Weight α (n - j - 1) * f j := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_eq_add_one] at hsplit ⊢
  have hsum1 : (∑ j ∈ Finset.range (m + 1), l1Weight α (m + 1 - j - 1) * f (j + 1)) =
      f (m + 1) + ∑ i ∈ Finset.Ico 1 (m + 1), l1Weight α (m + 1 - i) * f i := by
    rw [Finset.sum_range_succ, show m + 1 - m - 1 = 0 by omega, l1Weight_zero hα, one_mul,
      add_comm, Finset.sum_Ico_eq_sum_range, show m + 1 - 1 = m by omega]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2 <;> omega
  have hsum2 : (∑ j ∈ Finset.range (m + 1), l1Weight α (m + 1 - j - 1) * f j) =
      l1Weight α m * f 0 + ∑ i ∈ Finset.Ico 1 (m + 1), l1Weight α (m + 1 - i - 1) * f i := by
    rw [Finset.sum_range_eq_add_Ico _ (by omega), show m + 1 - 0 - 1 = m by omega]
  have hdiff_sum :
      (∑ i ∈ Finset.Ico 1 (m + 1), l1Weight α (m + 1 - i) * f i) -
        (∑ i ∈ Finset.Ico 1 (m + 1), l1Weight α (m + 1 - i - 1) * f i) =
      -(∑ i ∈ Finset.Ico 1 (m + 1),
        (l1Weight α (m + 1 - i - 1) - l1Weight α (m + 1 - i)) * f i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, hsum1, hsum2, show m + 1 - 1 = m by omega]; linarith

/-- Equivalence of `l1Scheme` with the piecewise-linear integral representation on uniform grid
cells $[t_j, t_{j+1}]$. -/
theorem l1Scheme_eq_piecewise_integral {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) {N : ℕ} (hN : 0 < N) (y : ℝ → ℝ) (n : ℕ) :
    l1Scheme α T N y n =
      (1 / Real.Gamma (1 - α)) * ∑ j ∈ Finset.range n,
        ((y (gridPoint T N (j + 1)) - y (gridPoint T N j)) / (T / (N : ℝ))) *
          ∫ s in gridPoint T N j..gridPoint T N (j + 1), (gridPoint T N n - s) ^ (-α) := by
  have _ := hα0
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
    let τ : ℝ := T / (N : ℝ)
    have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hN)
    have hsum : (∑ j ∈ Finset.range n,
        ((y (gridPoint T N (j + 1)) - y (gridPoint T N j)) / τ) *
          ∫ s in gridPoint T N j..gridPoint T N (j + 1), (gridPoint T N n - s) ^ (-α)) =
        (τ ^ (-α) / (1 - α)) * ∑ j ∈ Finset.range n,
          l1Weight α (n - j - 1) * (y (gridPoint T N (j + 1)) - y (gridPoint T N j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [intervalIntegral_gridPoint_rpow hα1 hT hN (Finset.mem_range.mp hj)]
      have hτ_pow : τ ^ (1 - α) / τ = τ ^ (-α) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hτ, show 1 - α + -1 = -α by ring]
      dsimp only [τ] at hτ_pow ⊢
      calc ((y (gridPoint T N (j + 1)) - y (gridPoint T N j)) / (T / (N : ℝ))) *
            ((T / (N : ℝ)) ^ (1 - α) / (1 - α) * l1Weight α (n - j - 1))
          = ((T / (N : ℝ)) ^ (1 - α) / (T / (N : ℝ)) / (1 - α)) *
              (l1Weight α (n - j - 1) * (y (gridPoint T N (j + 1)) - y (gridPoint T N j))) := by
            ring
        _ = ((T / (N : ℝ)) ^ (-α) / (1 - α)) *
              (l1Weight α (n - j - 1) * (y (gridPoint T N (j + 1)) - y (gridPoint T N j))) := by
            rw [hτ_pow]
    have hgamma : (1 / Real.Gamma (1 - α)) * ((T / (N : ℝ)) ^ (-α) / (1 - α)) =
        (T / (N : ℝ)) ^ (-α) / Real.Gamma (2 - α) := by
      rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α.ne']
      field_simp [h1α.ne', hG.ne']
    rw [hsum, abel_sum_l1Weight hα1 (fun k ↦ y (gridPoint T N k)) (Nat.one_le_iff_ne_zero.mpr hn),
      ← mul_assoc, hgamma, l1Scheme_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn),
      gridPoint_zero]

end L1Scheme

/-! ### 5. Dual-Weight Cell Norms, Weight Modulus, and Truncation Error -/

section TruncationError

/-- The cell dual-weight norm $W_j = \|\omega^{-1/p}\|_{L^q(t_j, t_{j+1})} =
\left(\int_{t_j}^{t_{j+1}} \omega(s)^{-1/(p-1)}\,\mathrm{d}s\right)^{(p-1)/p}$. -/
noncomputable def cellDualWeightNorm (T p : ℝ) (N : ℕ) (ω : ℝ → ℝ) (j : ℕ) : ℝ :=
  (∫ s in gridPoint T N j..gridPoint T N (j + 1), (ω s) ^ (-(1 / (p - 1)))) ^ ((p - 1) / p)

/-- Definitional unfolding of `cellDualWeightNorm`. -/
theorem cellDualWeightNorm_def (T p : ℝ) (N : ℕ) (ω : ℝ → ℝ) (j : ℕ) :
    cellDualWeightNorm T p N ω j =
      (∫ s in gridPoint T N j..gridPoint T N (j + 1),
        (ω s) ^ (-(1 / (p - 1)))) ^ ((p - 1) / p) := by
  unfold cellDualWeightNorm; rfl

private lemma integral_cell_rpow_neg_nonneg {T : ℝ} (hT : 0 ≤ T) (p : ℝ) (N : ℕ) {ω : ℝ → ℝ}
    (hω : ∀ s ∈ Ioo 0 T, 0 ≤ ω s) {j : ℕ} (hj : j < N) :
    0 ≤ ∫ s in gridPoint T N j..gridPoint T N (j + 1), (ω s) ^ (-(1 / (p - 1))) := by
  have hle : gridPoint T N j ≤ gridPoint T N (j + 1) := by
    rw [gridPoint_succ]; linarith [show (0 : ℝ) ≤ T / (N : ℝ) by positivity]
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
  exact Real.rpow_nonneg (hω s ⟨(gridPoint_mem_Icc hT (by omega : j ≤ N)).1.trans_lt hs.1,
    hs.2.trans_le (gridPoint_mem_Icc hT (by omega : j + 1 ≤ N)).2⟩) _

/-- Nonnegativity of `cellDualWeightNorm` for $0 \le T$, $\omega \ge 0$ on $(0, T)$, and $j < N$. -/
theorem cellDualWeightNorm_nonneg {T : ℝ} (hT : 0 ≤ T) (p : ℝ) (N : ℕ) {ω : ℝ → ℝ}
    (hω : ∀ s ∈ Ioo 0 T, 0 ≤ ω s) {j : ℕ} (hj : j < N) :
    0 ≤ cellDualWeightNorm T p N ω j := by
  rw [cellDualWeightNorm_def]
  exact Real.rpow_nonneg (integral_cell_rpow_neg_nonneg hT p N hω hj) _

/-- The weight modulus $\Lambda(\omega, \tau) = \sup_{0 \le j \le N-1}
\left(\frac{1}{\tau} \int_{t_j}^{t_{j+1}} \omega(s)^{-1/(p-1)}\,\mathrm{d}s\right)^{(p-1)/p}$
with $\tau = T/N$. -/
noncomputable def weightModulus (T p : ℝ) (N : ℕ) (ω : ℝ → ℝ) : ℝ :=
  sSup ((fun j : ℕ ↦ ((1 / (T / (N : ℝ))) *
    ∫ s in gridPoint T N j..gridPoint T N (j + 1),
      (ω s) ^ (-(1 / (p - 1)))) ^ ((p - 1) / p)) '' (Finset.range N : Set ℕ))

/-- Definitional unfolding of `weightModulus`. -/
theorem weightModulus_def (T p : ℝ) (N : ℕ) (ω : ℝ → ℝ) :
    weightModulus T p N ω =
      sSup ((fun j : ℕ ↦ ((1 / (T / (N : ℝ))) *
        ∫ s in gridPoint T N j..gridPoint T N (j + 1),
          (ω s) ^ (-(1 / (p - 1)))) ^ ((p - 1) / p)) '' (Finset.range N : Set ℕ)) := by
  unfold weightModulus; rfl

/-- Nonnegativity of `weightModulus` for $0 \le T$ and $\omega \ge 0$ on $(0, T)$. -/
theorem weightModulus_nonneg {T : ℝ} (hT : 0 ≤ T) (p : ℝ) (N : ℕ) {ω : ℝ → ℝ}
    (hω : ∀ s ∈ Ioo 0 T, 0 ≤ ω s) :
    0 ≤ weightModulus T p N ω := by
  rw [weightModulus_def]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    have hbdd : BddAbove ((fun j : ℕ ↦ ((1 / (T / (N : ℝ))) *
        ∫ s in gridPoint T N j..gridPoint T N (j + 1),
          (ω s) ^ (-(1 / (p - 1)))) ^ ((p - 1) / p)) '' (Finset.range N : Set ℕ)) :=
      ((Finset.finite_toSet (Finset.range N)).image _).bddAbove
    have h0_nn : 0 ≤ ((1 / (T / (N : ℝ))) *
        ∫ s in gridPoint T N 0..gridPoint T N 1,
          (ω s) ^ (-(1 / (p - 1)))) ^ ((p - 1) / p) :=
      Real.rpow_nonneg
        (mul_nonneg (by positivity) (integral_cell_rpow_neg_nonneg hT p N hω hN_pos)) _
    exact h0_nn.trans (le_csSup hbdd ⟨0, Finset.mem_coe.mpr (Finset.mem_range.mpr hN_pos), rfl⟩)

/-- Cell bound $W_j \le \tau^{(p-1)/p} \Lambda(\omega, \tau)$ for $0 \le j < N$. -/
theorem cellDualWeightNorm_le_mul_weightModulus {T : ℝ} (hT : 0 < T) (p : ℝ)
    {ω : ℝ → ℝ} (hω : ∀ s ∈ Ioo 0 T, 0 ≤ ω s) {N j : ℕ} (hj : j < N) :
    cellDualWeightNorm T p N ω j ≤ (T / (N : ℝ)) ^ ((p - 1) / p) * weightModulus T p N ω := by
  have hN : 0 < N := Nat.zero_lt_of_lt hj
  have hτ : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr hN)
  have hint_nn : 0 ≤ ∫ s in gridPoint T N j..gridPoint T N (j + 1), (ω s) ^ (-(1 / (p - 1))) :=
    integral_cell_rpow_neg_nonneg hT.le p N hω hj
  have hbdd : BddAbove ((fun k : ℕ ↦ ((1 / (T / (N : ℝ))) *
      ∫ s in gridPoint T N k..gridPoint T N (k + 1),
        (ω s) ^ (-(1 / (p - 1)))) ^ ((p - 1) / p)) '' (Finset.range N : Set ℕ)) :=
    ((Finset.finite_toSet (Finset.range N)).image _).bddAbove
  have hmem : ((1 / (T / (N : ℝ))) *
      ∫ s in gridPoint T N j..gridPoint T N (j + 1),
        (ω s) ^ (-(1 / (p - 1)))) ^ ((p - 1) / p) ≤ weightModulus T p N ω := by
    rw [weightModulus_def]
    exact le_csSup hbdd ⟨j, Finset.mem_coe.mpr (Finset.mem_range.mpr hj), rfl⟩
  rw [cellDualWeightNorm_def]
  have hfac : (∫ s in gridPoint T N j..gridPoint T N (j + 1), (ω s) ^ (-(1 / (p - 1)))) =
      (T / (N : ℝ)) * ((1 / (T / (N : ℝ))) *
        ∫ s in gridPoint T N j..gridPoint T N (j + 1), (ω s) ^ (-(1 / (p - 1)))) := by
    field_simp [hτ.ne', (Nat.cast_ne_zero.mpr hN.ne')]
  rw [hfac, Real.mul_rpow hτ.le (mul_nonneg (by positivity) hint_nn)]
  exact mul_le_mul_of_nonneg_left hmem (Real.rpow_nonneg hτ.le _)

/-- Upper bound $\Lambda(\omega, \tau) \le B$ from cellwise upper bounds for all $j < N$. -/
theorem weightModulus_le_of_forall (T p : ℝ) (N : ℕ) (ω : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j < N, ((1 / (T / (N : ℝ))) *
      ∫ s in gridPoint T N j..gridPoint T N (j + 1),
        (ω s) ^ (-(1 / (p - 1)))) ^ ((p - 1) / p) ≤ B) :
    weightModulus T p N ω ≤ B := by
  rw [weightModulus_def]
  rcases eq_or_ne N 0 with rfl | hN
  · simpa using hB
  · refine csSup_le ?_ ?_
    · exact ⟨_, ⟨0, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.pos_of_ne_zero hN)), rfl⟩⟩
    · rintro _ ⟨j, hj, rfl⟩; exact h j (Finset.mem_range.mp (Finset.mem_coe.mp hj))

/-- Pointwise L1 truncation error $R_n(y) = |D^\alpha y(t_n) - \delta_\tau^\alpha y(t_n)|$
at the grid point $t_n = n(T/N)$. -/
noncomputable def truncationError (α T : ℝ) (N : ℕ) (y : ℝ → ℝ) (n : ℕ) : ℝ :=
  |MeasureTheory.caputoDeriv α 0 y (gridPoint T N n) - l1Scheme α T N y n|

/-- Definitional unfolding of `truncationError`. -/
theorem truncationError_def (α T : ℝ) (N : ℕ) (y : ℝ → ℝ) (n : ℕ) :
    truncationError α T N y n =
      |MeasureTheory.caputoDeriv α 0 y (gridPoint T N n) - l1Scheme α T N y n| := by
  unfold truncationError; rfl

/-- Nonnegativity of `truncationError`. -/
theorem truncationError_nonneg (α T : ℝ) (N : ℕ) (y : ℝ → ℝ) (n : ℕ) :
    0 ≤ truncationError α T N y n := by
  rw [truncationError_def]; exact abs_nonneg _

/-- At $n = 0$, the truncation error vanishes identically. -/
@[simp]
theorem truncationError_zero (α T : ℝ) (N : ℕ) (y : ℝ → ℝ) :
    truncationError α T N y 0 = 0 := by
  simp [truncationError_def, gridPoint_zero, MeasureTheory.caputoDeriv_def,
    MeasureTheory.riemannLiouvilleIntegral_same, l1Scheme_zero]

end TruncationError

end Papers.arxiv_2604_22470

end
