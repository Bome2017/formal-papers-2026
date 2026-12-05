module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lazarev, "A Structural
   Characterization of Entropy Functionals", arXiv:2608.13917 (v1),
   https://arxiv.org/abs/2608.13917v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuasiArithmeticMean.Measure
public import PaperLib.Analysis.QuasiArithmeticMean.Comparison
public import PaperLib.Analysis.QuasiArithmeticMean.Interval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.SimpleFunc
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2608_13917.Definitions
public import Papers.arxiv_2608_13917.Postulates

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Power Means, Rényi and Shannon Entropies, and Simple-Density Approximation

This module formalizes the Cauchy logarithmic characterization of the atomic entropy scale, the
power-mean representation and monotonicity of Rényi and Shannon entropies, reference-measure upper
bounds and entropy maximization, product-space vs. internal factorization characterizations of power
means, the implication from `Postulate 4_int` to `Postulate 4` on `NaturalGHDomain`, and the
simple-density approximation lemma from Daniel Lazarev, *"A Structural Characterization of Entropy
Functionals"* (`arXiv:2608.13917v1`).

## Main declarations

* Atomic scale (`rem:h-log`):
  `Papers.arxiv_2608_13917.continuousOn_mul_eq_add_eq_mul_log`,
  `Papers.arxiv_2608_13917.atomicScale_eq_mul_log`,
  `Papers.arxiv_2608_13917.atomicScale_eq_neg_log`.
* Geometric mean & Rényi–power-mean bridge (`lem:M0`, `rem:ren-ent-M`):
  `Papers.arxiv_2608_13917.powerMean_zero_eq_exp_integral_log`,
  `Papers.arxiv_2608_13917.tendsto_powerMean_zero_of_rpow_integrable`,
  `Papers.arxiv_2608_13917.integrable_rnDeriv_mul_log_iff`,
  `Papers.arxiv_2608_13917.integrable_rnDeriv_rpow_iff`,
  `Papers.arxiv_2608_13917.shannonEntropy_eq_neg_log_powerMean_zero`,
  `Papers.arxiv_2608_13917.renyiEntropy_eq_neg_log_powerMean_of_ne`,
  `Papers.arxiv_2608_13917.powerMean_neg_one_normRnDeriv`,
  `Papers.arxiv_2608_13917.renyiEntropy_zero_eq_neg_log_powerMean`,
  `Papers.arxiv_2608_13917.tendsto_renyiEntropy_one`.
* Monotonicity (`lem:M-monotone`, Corollary):
  `Papers.arxiv_2608_13917.powerMean_mono_of_integrable`,
  `Papers.arxiv_2608_13917.powerMean_eq_iff_of_integrable`,
  `Papers.arxiv_2608_13917.renyiEntropy_antitone`,
  `Papers.arxiv_2608_13917.renyiEntropy_eq_iff`,
  `Papers.arxiv_2608_13917.renyiEntropy_eq_iff_restrict`,
  `Papers.arxiv_2608_13917.renyiEntropy_eq_iff_of_mutual_ac`.
* Reference-measure bounds & entropy maximization (`lem:M`, `remark:ent-max`, `prop:ent-max`):
  `Papers.arxiv_2608_13917.measure_le_powerMean_mul_ref`,
  `Papers.arxiv_2608_13917.measure_le_powerMean_sub_one_mul_ref`,
  `Papers.arxiv_2608_13917.renyiEntropy_le_log_ref`,
  `Papers.arxiv_2608_13917.shannonEntropy_smul_self`,
  `Papers.arxiv_2608_13917.shannonEntropy_eq_log_ref_iff`,
  `Papers.arxiv_2608_13917.shannonEntropy_max`.
* Multiplicative factorization & `Postulate 4_int` (`lem:mean-factorization`, `lem:prod-space-mean`,
  `rem:multip-mean-char`, `lem:4int-4`):
  `Papers.arxiv_2608_13917.powerMean_prod_eq`,
  `Papers.arxiv_2608_13917.powerMean_internal_mul_iff_zero`,
  `Papers.arxiv_2608_13917.multiplicative_quasiArithmeticMean_classification`,
  `Papers.arxiv_2608_13917.quasiArithmeticMean_homogeneous_of_prod`,
  `Papers.arxiv_2608_13917.genGEntropy_prod_of_postulate4Int`,
  `Papers.arxiv_2608_13917.postulate4Int_imp_postulate4_on_integrable`,
  `Papers.arxiv_2608_13917.postulate4Int_imp_postulate4Dom`.
* Simple-density approximation:
  `Papers.arxiv_2608_13917.exists_simpleFunc_tendsto_l1`.

## Source correspondence

Read against `stat-ent-char.tex` (`arXiv:2608.13917v1`,
Sections 2.2, 4, and 5):

* Section 2.2 (`rem:h-log`): `continuousOn_mul_eq_add_eq_mul_log`, `atomicScale_eq_mul_log`,
  `atomicScale_eq_neg_log`.
* Section 4 (`prop:ent-max`, `lem:M0`, `rem:ren-ent-M`, `lem:M-monotone`, Corollary, `lem:M`,
  `lem:mean-factorization`, `lem:prod-space-mean`, `rem:multip-mean-char`, `remark:ent-max`,
  `lem:4int-4`): power-mean representation, monotonicity, reference bounds, maximization,
  multiplicative characterization, and `Postulate 4_int` to `Postulate 4`.
* Section 5 (`Simple-density approximation`): `exists_simpleFunc_tendsto_l1`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_13917

universe u

/-! ### Private Helpers -/

section InternalHelpers

private lemma pme_measureReal_univ_pos {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [NeZero μ] [IsFiniteMeasure μ] : 0 < μ.real Set.univ :=
  ENNReal.toReal_pos (NeZero.ne (μ Set.univ)) (measure_ne_top μ Set.univ)

private lemma pme_measureReal_univ_ne_zero {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [NeZero μ] [IsFiniteMeasure μ] : μ.real Set.univ ≠ 0 :=
  (pme_measureReal_univ_pos μ).ne'

private lemma pme_neZero_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [NeZero μ] [NeZero ν] [IsFiniteMeasure ν] :
    NeZero (μ.prod ν) := by
  refine ⟨fun h ↦ ?_⟩
  have h0 : (μ.prod ν) Set.univ = 0 := by rw [h]; rfl
  rw [← Set.univ_prod_univ, Measure.prod_prod, mul_eq_zero] at h0
  rcases h0 with hμ | hν
  · exact NeZero.ne μ (Measure.measure_univ_eq_zero.mp hμ)
  · exact NeZero.ne ν (Measure.measure_univ_eq_zero.mp hν)

private lemma pme_ae_rnDeriv_pos {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    ∀ᵐ x ∂μ, 0 < (μ.rnDeriv ν x).toReal := by
  filter_upwards [Measure.rnDeriv_pos hμν, hμν (Measure.rnDeriv_lt_top μ ν)] with x hx0 hxtop
  exact ENNReal.toReal_pos hx0.ne' hxtop.ne

private lemma pme_rnDeriv_mul_rpow_sub_one {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    {p : ℝ} (hp0 : p ≠ 0) (x : X) :
    (μ.rnDeriv ν x).toReal * (μ.rnDeriv ν x).toReal ^ (p - 1) = (μ.rnDeriv ν x).toReal ^ p := by
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (μ.rnDeriv ν x).toReal) with hx0 | hxpos
  · rw [← hx0, zero_mul, Real.zero_rpow hp0]
  · calc (μ.rnDeriv ν x).toReal * (μ.rnDeriv ν x).toReal ^ (p - 1)
        = (μ.rnDeriv ν x).toReal ^ (1 : ℝ) * (μ.rnDeriv ν x).toReal ^ (p - 1) := by
          rw [Real.rpow_one]
      _ = (μ.rnDeriv ν x).toReal ^ (1 + (p - 1)) := (Real.rpow_add hxpos 1 (p - 1)).symm
      _ = (μ.rnDeriv ν x).toReal ^ p := by ring_nf

private lemma pme_abs_log_le_of_rpow {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    |Real.log t| ≤ ε⁻¹ * (t ^ ε + t ^ (-ε)) := by
  have h_pos : Real.log t ≤ ε⁻¹ * t ^ ε := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht ε)
    rw [Real.log_rpow ht] at h1
    have h2 : ε * Real.log t ≤ t ^ ε := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at h3
  have h_neg : -Real.log t ≤ ε⁻¹ * t ^ (-ε) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (-ε))
    rw [Real.log_rpow ht] at h1
    have h2 : ε * (-Real.log t) ≤ t ^ (-ε) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at h3
  rw [abs_le]
  have hnn1 : 0 ≤ ε⁻¹ * t ^ (-ε) := mul_nonneg (inv_nonneg.mpr hε.le) (Real.rpow_nonneg ht.le _)
  have hnn2 : 0 ≤ ε⁻¹ * t ^ ε := mul_nonneg (inv_nonneg.mpr hε.le) (Real.rpow_nonneg ht.le _)
  constructor <;> linarith

private lemma pme_integrable_log_of_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf_pos : ∀ᵐ x ∂μ, 0 < f x) {ε : ℝ} (hε : 0 < ε)
    (h_pos : Integrable (fun x ↦ f x ^ ε) μ) (h_neg : Integrable (fun x ↦ f x ^ (-ε)) μ) :
    Integrable (fun x ↦ Real.log (f x)) μ := by
  have hf_meas : AEStronglyMeasurable f μ := by
    have hpow := h_pos.aestronglyMeasurable
    have h_eq : (fun x ↦ (f x ^ ε) ^ ε⁻¹) =ᵐ[μ] f :=
      hf_pos.mono fun _ hx ↦ Real.rpow_rpow_inv hx.le hε.ne'
    exact ((continuous_id.rpow_const fun _ ↦
      Or.inr (inv_pos.mpr hε).le).measurable.comp_aemeasurable
      hpow.aemeasurable).aestronglyMeasurable.congr h_eq
  refine ((h_pos.add h_neg).const_mul ε⁻¹).mono'
    (Real.measurable_log.comp_aemeasurable hf_meas.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hf_pos] with x hx
  rw [Real.norm_eq_abs]
  exact pme_abs_log_le_of_rpow hx hε

private lemma pme_integrable_rpow_of_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf_pos : ∀ᵐ x ∂μ, 0 < f x) {ε q : ℝ} (hε : 0 < ε) (hq : |q| ≤ ε)
    (h_pos : Integrable (fun x ↦ f x ^ ε) μ) (h_neg : Integrable (fun x ↦ f x ^ (-ε)) μ) :
    Integrable (fun x ↦ f x ^ q) μ := by
  have hf_meas : AEStronglyMeasurable f μ := by
    have hpow := h_pos.aestronglyMeasurable
    have h_eq : (fun x ↦ (f x ^ ε) ^ ε⁻¹) =ᵐ[μ] f :=
      hf_pos.mono fun _ hx ↦ Real.rpow_rpow_inv hx.le hε.ne'
    exact ((continuous_id.rpow_const fun _ ↦
      Or.inr (inv_pos.mpr hε).le).measurable.comp_aemeasurable
      hpow.aemeasurable).aestronglyMeasurable.congr h_eq
  refine (h_pos.add h_neg).mono'
    (((measurable_id.pow_const q).comp_aemeasurable hf_meas.aemeasurable).aestronglyMeasurable) ?_
  filter_upwards [hf_pos] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le q)]
  have hq_bounds := abs_le.mp hq
  rcases le_or_gt 1 (f x) with hx1 | hx1
  · have h1 : f x ^ q ≤ f x ^ ε := Real.rpow_le_rpow_of_exponent_le hx1 hq_bounds.2
    have h2 : 0 ≤ f x ^ (-ε) := Real.rpow_nonneg hx.le _
    dsimp only [Pi.add_apply]
    linarith
  · have h1 : f x ^ q ≤ f x ^ (-ε) :=
      Real.rpow_le_rpow_of_exponent_ge hx hx1.le hq_bounds.1
    have h2 : 0 ≤ f x ^ ε := Real.rpow_nonneg hx.le _
    dsimp only [Pi.add_apply]
    linarith

private lemma pme_effectiveSupport_measure_pos {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    0 < ν.real (effectiveSupport μ ν) := by
  have hcompl : μ (effectiveSupport μ ν)ᶜ = 0 := by
    rw [effectiveSupport_def, Set.compl_ofPred]
    exact ae_iff.mp (pme_ae_rnDeriv_pos hμν)
  have hadd : μ (effectiveSupport μ ν) + μ (effectiveSupport μ ν)ᶜ = μ Set.univ := by
    rw [← measure_union disjoint_compl_right (measurableSet_effectiveSupport μ ν).compl,
      Set.union_compl_self]
  rw [hcompl, add_zero] at hadd
  have hμ_ne : μ (effectiveSupport μ ν) ≠ 0 := by
    rw [hadd]
    exact NeZero.ne (μ Set.univ)
  have hν_ne : ν (effectiveSupport μ ν) ≠ 0 := fun h ↦ hμ_ne (hμν h)
  exact ENNReal.toReal_pos hν_ne (measure_ne_top ν _)

end InternalHelpers

/-! ### 1. Cauchy Logarithmic Equation and Atomic Scale -/

/-- Any function `f : ℝ → ℝ` continuous on `(0, ∞)` satisfying `f (r * s) = f r + f s` for all
`r, s > 0` has the form `f r = a * Real.log r` on `(0, ∞)`. -/
theorem continuousOn_mul_eq_add_eq_mul_log {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_mul : ∀ r s : ℝ, 0 < r → 0 < s → f (r * s) = f r + f s) :
    ∃ a : ℝ, ∀ r : ℝ, 0 < r → f r = a * Real.log r := by
  let F : ℝ → ℝ := fun s ↦ f (Real.exp s)
  have hF_cont : Continuous F :=
    hf_cont.comp_continuous Real.continuous_exp (fun s ↦ Real.exp_pos s)
  have hF_add : ∀ s t : ℝ, F (s + t) = F s + F t := by
    intro s t
    dsimp [F]
    rw [Real.exp_add, hf_mul (Real.exp s) (Real.exp t) (Real.exp_pos s) (Real.exp_pos t)]
  let fHom : ℝ →+ ℝ := AddMonoidHom.mk' F hF_add
  have hF_lin : ∀ s : ℝ, F s = s * F 1 := by
    intro s
    have h := map_real_smul fHom hF_cont s 1
    change F (s • 1) = s • F 1 at h
    simpa only [smul_eq_mul, mul_one] using h
  refine ⟨F 1, fun r hr ↦ ?_⟩
  calc f r = f (Real.exp (Real.log r)) := by rw [Real.exp_log hr]
    _ = F (Real.log r) := rfl
    _ = Real.log r * F 1 := hF_lin (Real.log r)
    _ = F 1 * Real.log r := mul_comm _ _

/-- Under `Postulate 2` and `Postulate 4_at`, the induced atomic entropy scale satisfies
`atomicScale H r = a * Real.log r` for some constant `a : ℝ` and all `r > 0`. -/
theorem atomicScale_eq_mul_log
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    (h2 : Postulate2 H) (h4at : Postulate4At H) :
    ∃ a : ℝ, ∀ r : ℝ, 0 < r → atomicScale H r = a * Real.log r :=
  continuousOn_mul_eq_add_eq_mul_log (continuousOn_atomicScale_of_postulate2 h2)
    ((postulate4At_def H).mp h4at)

/-- Adding strict decrease and normalization `atomicScale H (1 / 2) = Real.log 2` forces
`atomicScale H r = -Real.log r` for all `r > 0`. -/
theorem atomicScale_eq_neg_log
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    (h2 : Postulate2 H) (h4at : Postulate4At H)
    (h_anti : StrictAntiOn (atomicScale H) (Set.Ioi 0))
    (h_half : atomicScale H (1 / 2) = Real.log 2) :
    ∀ r : ℝ, 0 < r → atomicScale H r = -Real.log r := by
  obtain ⟨a, ha⟩ := atomicScale_eq_mul_log h2 h4at
  have ha_neg : a < 0 := by
    have hlt := h_anti zero_lt_one zero_lt_two one_lt_two
    rw [ha 1 one_pos, Real.log_one, mul_zero, ha 2 two_pos] at hlt
    exact neg_of_mul_neg_left hlt (Real.log_pos one_lt_two).le
  have h12 : a * Real.log (1 / 2) = Real.log 2 := by
    rw [← ha (1 / 2) (by norm_num), h_half]
  rw [one_div, Real.log_inv] at h12
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have ha_eq : a = -1 := by
    have hneg : (-a) * Real.log 2 = 1 * Real.log 2 := by linarith
    have ha' : -a = 1 := mul_right_cancel₀ hlog2_ne hneg
    linarith [ha_neg]
  intro r hr
  rw [ha r hr, ha_eq, neg_one_mul]

/-! ### 2. Geometric Mean and Rényi–Power-Mean Representation -/

/-- The power mean of order `0` is the geometric mean `exp ((μ X)⁻¹ * ∫ log f dμ)`. -/
theorem powerMean_zero_eq_exp_integral_log {X : Type*} [MeasurableSpace X]
    (f : X → ℝ) (μ : Measure X) :
    powerMean μ 0 f = Real.exp ((μ.real Set.univ)⁻¹ * ∫ x, Real.log (f x) ∂μ) := by
  rw [powerMean_zero, average_eq, smul_eq_mul]

/-- If `f > 0` `μ`-a.e. and `f ^ ε, f ^ (-ε) ∈ L¹(μ)` for some `ε > 0`, then
`powerMean μ p f → exp ((μ X)⁻¹ * ∫ log f dμ)` as `p → 0`. -/
theorem tendsto_powerMean_zero_of_rpow_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [NeZero μ] [IsFiniteMeasure μ] {f : X → ℝ}
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x)
    (h_int : ∃ ε : ℝ, 0 < ε ∧
      Integrable (fun x ↦ f x ^ ε) μ ∧ Integrable (fun x ↦ f x ^ (-ε)) μ) :
    Tendsto (fun p ↦ powerMean μ p f) (𝓝 0)
      (𝓝 (Real.exp ((μ.real Set.univ)⁻¹ * ∫ x, Real.log (f x) ∂μ))) := by
  rw [← powerMean_zero_eq_exp_integral_log f μ]
  exact tendsto_powerMean_zero_of_integrable hf_pos h_int

/-- Equivalence between Shannon-entropy `ν`-integrability and `μ`-integrability of
`log (normRnDeriv μ ν)`. -/
theorem integrable_rnDeriv_mul_log_iff {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν) :
    Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν ↔
      Integrable (fun x ↦ Real.log (normRnDeriv μ ν x)) μ := by
  have hm : 0 < (μ.real Set.univ)⁻¹ := inv_pos.mpr (pme_measureReal_univ_pos μ)
  have h1 : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν ↔
      Integrable (fun x ↦ Real.log (μ.rnDeriv ν x).toReal) μ :=
    integrable_rnDeriv_smul_iff (E := ℝ) hμν
  rw [h1]
  have h_ae : (fun x ↦ Real.log (normRnDeriv μ ν x)) =ᵐ[μ]
      fun x ↦ Real.log (μ.real Set.univ)⁻¹ + Real.log (μ.rnDeriv ν x).toReal := by
    filter_upwards [pme_ae_rnDeriv_pos hμν] with x hx
    rw [normRnDeriv_def, Real.log_mul hm.ne' hx.ne']
  constructor
  · intro h
    exact ((integrable_const (Real.log (μ.real Set.univ)⁻¹)).add h).congr h_ae.symm
  · intro h
    have hsub := (h.congr h_ae).sub (integrable_const (Real.log (μ.real Set.univ)⁻¹))
    exact hsub.congr (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)

/-- For `p ≠ 0`, `ν`-integrability of `(dμ/dν)^p` is equivalent to `μ`-integrability of
`(normRnDeriv μ ν)^(p - 1)`. -/
theorem integrable_rnDeriv_rpow_iff {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    {p : ℝ} (hp0 : p ≠ 0) :
    Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ p) ν ↔
      Integrable (fun x ↦ normRnDeriv μ ν x ^ (p - 1)) μ := by
  have hm : 0 < (μ.real Set.univ)⁻¹ := inv_pos.mpr (pme_measureReal_univ_pos μ)
  have hc : 0 < (μ.real Set.univ)⁻¹ ^ (p - 1) := Real.rpow_pos_of_pos hm (p - 1)
  have h1 : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ p) ν ↔
      Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ (p - 1)) μ := by
    have heq : (fun x ↦ (μ.rnDeriv ν x).toReal ^ p) =
        fun x ↦ (μ.rnDeriv ν x).toReal • (μ.rnDeriv ν x).toReal ^ (p - 1) := by
      ext x; exact (pme_rnDeriv_mul_rpow_sub_one μ ν hp0 x).symm
    rw [heq]
    exact integrable_rnDeriv_smul_iff (E := ℝ) hμν
  rw [h1]
  have h_ae : (fun x ↦ normRnDeriv μ ν x ^ (p - 1)) =ᵐ[μ]
      fun x ↦ (μ.real Set.univ)⁻¹ ^ (p - 1) * (μ.rnDeriv ν x).toReal ^ (p - 1) := by
    filter_upwards [pme_ae_rnDeriv_pos hμν] with x hx
    rw [normRnDeriv_def, Real.mul_rpow hm.le hx.le]
  constructor
  · intro h
    exact (h.const_mul _).congr h_ae.symm
  · intro h
    have hmul := (h.congr h_ae).const_mul ((μ.real Set.univ)⁻¹ ^ (p - 1))⁻¹
    refine hmul.congr (Eventually.of_forall fun x ↦ ?_)
    field_simp [hc.ne']

/-- Shannon entropy equals `-log M_μ^0 (normRnDeriv μ ν)` and `log μ(X) - log M_μ^0 (dμ/dν)`. -/
theorem shannonEntropy_eq_neg_log_powerMean_zero {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    (h_int :
      Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν) :
    shannonEntropy μ ν = -Real.log (powerMean μ 0 (normRnDeriv μ ν)) ∧
      shannonEntropy μ ν =
        Real.log (μ.real Set.univ) -
          Real.log (powerMean μ 0 (fun x ↦ (μ.rnDeriv ν x).toReal)) := by
  have hm_pos : 0 < μ.real Set.univ := pme_measureReal_univ_pos μ
  have hm_ne : μ.real Set.univ ≠ 0 := hm_pos.ne'
  have h_int_rn : Integrable (fun x ↦ Real.log (μ.rnDeriv ν x).toReal) μ :=
    (integrable_rnDeriv_smul_iff (E := ℝ) hμν).mp h_int
  have h_int_eq : ∫ x, (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal ∂ν =
      ∫ x, Real.log (μ.rnDeriv ν x).toReal ∂μ := by
    simpa only [smul_eq_mul] using integral_rnDeriv_smul (E := ℝ) hμν
  have h_second : shannonEntropy μ ν =
      Real.log (μ.real Set.univ) -
        Real.log (powerMean μ 0 (fun x ↦ (μ.rnDeriv ν x).toReal)) := by
    rw [shannonEntropy_def, powerMean_zero, average_eq, smul_eq_mul, Real.log_exp, h_int_eq]
  have h_pm : powerMean μ 0 (normRnDeriv μ ν) =
      (μ.real Set.univ)⁻¹ * powerMean μ 0 (fun x ↦ (μ.rnDeriv ν x).toReal) := by
    have h_eq : normRnDeriv μ ν = fun x ↦ (μ.real Set.univ)⁻¹ * (μ.rnDeriv ν x).toReal :=
      funext (normRnDeriv_def μ ν)
    have h_if : (if (0 : ℝ) = 0 then Integrable (fun x ↦ Real.log (μ.rnDeriv ν x).toReal) μ
        else Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ (0 : ℝ)) μ) := by
      simp only [↓reduceIte]
      exact h_int_rn
    rw [h_eq]
    exact powerMean_const_mul 0 (inv_pos.mpr hm_pos) (pme_ae_rnDeriv_pos hμν) h_if
  have h_pm_pos : 0 < powerMean μ 0 (fun x ↦ (μ.rnDeriv ν x).toReal) :=
    powerMean_pos_of_integrable 0 (pme_ae_rnDeriv_pos hμν) (fun h ↦ absurd rfl h)
  have h_first : shannonEntropy μ ν = -Real.log (powerMean μ 0 (normRnDeriv μ ν)) := by
    rw [h_second, h_pm, Real.log_mul (inv_ne_zero hm_ne) h_pm_pos.ne', Real.log_inv]
    ring
  exact ⟨h_first, h_second⟩

/-- For `p ≠ 0, 1`, Rényi entropy of order `p` equals `-log M_μ^{p-1} (normRnDeriv μ ν)` and
`log μ(X) - log M_μ^{p-1} (dμ/dν)`. -/
theorem renyiEntropy_eq_neg_log_powerMean_of_ne {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (h_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ p) ν) :
    renyiEntropy p μ ν = -Real.log (powerMean μ (p - 1) (normRnDeriv μ ν)) ∧
      renyiEntropy p μ ν =
        Real.log (μ.real Set.univ) -
          Real.log (powerMean μ (p - 1) (fun x ↦ (μ.rnDeriv ν x).toReal)) := by
  have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have hm_pos : 0 < μ.real Set.univ := pme_measureReal_univ_pos μ
  have hm_ne : μ.real Set.univ ≠ 0 := hm_pos.ne'
  have h_int_rn : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ (p - 1)) μ := by
    have heq : (fun x ↦ (μ.rnDeriv ν x).toReal ^ p) =
        fun x ↦ (μ.rnDeriv ν x).toReal • (μ.rnDeriv ν x).toReal ^ (p - 1) := by
      ext x; exact (pme_rnDeriv_mul_rpow_sub_one μ ν hp0 x).symm
    rw [heq] at h_int
    exact (integrable_rnDeriv_smul_iff (E := ℝ) hμν).mp h_int
  have h_int_eq : ∫ x, (μ.rnDeriv ν x).toReal ^ p ∂ν =
      ∫ x, (μ.rnDeriv ν x).toReal ^ (p - 1) ∂μ := by
    have heq : (fun x ↦ (μ.rnDeriv ν x).toReal ^ p) =
        fun x ↦ (μ.rnDeriv ν x).toReal • (μ.rnDeriv ν x).toReal ^ (p - 1) := by
      ext x; exact (pme_rnDeriv_mul_rpow_sub_one μ ν hp0 x).symm
    rw [heq]
    exact integral_rnDeriv_smul (E := ℝ) hμν
  have h_pm_rn_pos : 0 < powerMean μ (p - 1) (fun x ↦ (μ.rnDeriv ν x).toReal) :=
    powerMean_pos_of_integrable (p - 1) (pme_ae_rnDeriv_pos hμν) (fun _ ↦ h_int_rn)
  have h_avg_pos : 0 < (μ.real Set.univ)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ (p - 1) ∂μ := by
    have hg_cont : ContinuousOn (fun t : ℝ ↦ t ^ (p - 1)) (Set.Ioi 0) :=
      continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)
    have hg_mono : StrictMonoOn (fun t : ℝ ↦ t ^ (p - 1)) (Set.Ioi 0) ∨
        StrictAntiOn (fun t : ℝ ↦ t ^ (p - 1)) (Set.Ioi 0) := by
      rcases lt_or_gt_of_ne hp1_ne with hlt | hgt
      · exact Or.inr (Real.strictAntiOn_rpow_Ioi_of_exponent_neg hlt)
      · exact Or.inl
          ((Real.strictMonoOn_rpow_Ici_of_exponent_pos hgt).mono Set.Ioi_subset_Ici_self)
    obtain ⟨t, ht, ht_eq⟩ := integral_div_measure_mem_image (convex_Ioi 0) hg_cont
      (pme_ae_rnDeriv_pos hμν) h_int_rn
    rw [← ht_eq]
    exact Real.rpow_pos_of_pos ht _
  have h_second : renyiEntropy p μ ν =
      Real.log (μ.real Set.univ) -
        Real.log (powerMean μ (p - 1) (fun x ↦ (μ.rnDeriv ν x).toReal)) := by
    rw [renyiEntropy_of_ne hp0 hp1, powerMean_of_ne_zero hp1_ne, Real.log_rpow h_avg_pos, h_int_eq]
    have h_inv_neg : (1 - p)⁻¹ = -(p - 1)⁻¹ := by
      have : 1 - p = -(p - 1) := by ring
      rw [this, inv_neg]
    rw [h_inv_neg]
    ring
  have h_pm : powerMean μ (p - 1) (normRnDeriv μ ν) =
      (μ.real Set.univ)⁻¹ * powerMean μ (p - 1) (fun x ↦ (μ.rnDeriv ν x).toReal) := by
    have h_eq : normRnDeriv μ ν = fun x ↦ (μ.real Set.univ)⁻¹ * (μ.rnDeriv ν x).toReal :=
      funext (normRnDeriv_def μ ν)
    have h_if : (if p - 1 = 0 then Integrable (fun x ↦ Real.log (μ.rnDeriv ν x).toReal) μ
        else Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ (p - 1)) μ) := by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp1_ne)]
      exact h_int_rn
    rw [h_eq]
    exact powerMean_const_mul (p - 1) (inv_pos.mpr hm_pos) (pme_ae_rnDeriv_pos hμν) h_if
  have h_first : renyiEntropy p μ ν = -Real.log (powerMean μ (p - 1) (normRnDeriv μ ν)) := by
    rw [h_second, h_pm, Real.log_mul (inv_ne_zero hm_ne) h_pm_rn_pos.ne', Real.log_inv]
    ring
  exact ⟨h_first, h_second⟩

/-- The `(-1)`-power mean of `normRnDeriv μ ν` equals `(ν.real (effectiveSupport μ ν))⁻¹`. -/
theorem powerMean_neg_one_normRnDeriv {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    powerMean μ (-1) (normRnDeriv μ ν) = (ν.real (effectiveSupport μ ν))⁻¹ := by
  have hm_ne : μ.real Set.univ ≠ 0 := pme_measureReal_univ_ne_zero μ
  have h_ae : (fun x ↦ (normRnDeriv μ ν x)⁻¹) =ᵐ[μ]
      fun x ↦ μ.real Set.univ * ((μ.rnDeriv ν x).toReal)⁻¹ := by
    filter_upwards [pme_ae_rnDeriv_pos hμν] with x _
    rw [normRnDeriv_def, mul_inv, inv_inv]
  have h_int_eq : ∫ x, (normRnDeriv μ ν x)⁻¹ ∂μ =
      ∫ x, (μ.rnDeriv ν x).toReal * (μ.real Set.univ * ((μ.rnDeriv ν x).toReal)⁻¹) ∂ν := by
    rw [integral_congr_ae h_ae]
    simpa only [smul_eq_mul] using (integral_rnDeriv_smul (E := ℝ) hμν).symm
  have h_ind : (fun x ↦ (μ.rnDeriv ν x).toReal * (μ.real Set.univ * ((μ.rnDeriv ν x).toReal)⁻¹)) =
      (effectiveSupport μ ν).indicator (fun _ ↦ μ.real Set.univ) := by
    ext x
    by_cases hx : x ∈ effectiveSupport μ ν
    · have hpos : 0 < (μ.rnDeriv ν x).toReal := by
        rwa [effectiveSupport_def, Set.mem_ofPred_eq] at hx
      rw [Set.indicator_of_mem hx]
      field_simp [hpos.ne']
    · have hx' : ¬ 0 < (μ.rnDeriv ν x).toReal := by
        rwa [effectiveSupport_def, Set.mem_ofPred_eq] at hx
      have hzero : (μ.rnDeriv ν x).toReal = 0 :=
        le_antisymm (not_lt.mp hx') ENNReal.toReal_nonneg
      rw [Set.indicator_of_notMem hx, hzero, zero_mul]
  rw [powerMean_harmonic_eq, h_int_eq, h_ind,
    integral_indicator (measurableSet_effectiveSupport μ ν), setIntegral_const, smul_eq_mul]
  congr 1
  field_simp [hm_ne]

/-- Order-`0` Rényi entropy equals `-log (powerMean μ (-1) (normRnDeriv μ ν))`. -/
theorem renyiEntropy_zero_eq_neg_log_powerMean {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    renyiEntropy 0 μ ν = -Real.log (powerMean μ (-1) (normRnDeriv μ ν)) := by
  rw [renyiEntropy_zero, powerMean_neg_one_normRnDeriv hμν, Real.log_inv, neg_neg]

/-- Continuity of Rényi entropy at `p = 1`: under `∃ ε > 0`, `(normRnDeriv μ ν)^ε ∈ L¹(μ)` and
`(normRnDeriv μ ν)^(-ε) ∈ L¹(μ)`, `renyiEntropy p μ ν → shannonEntropy μ ν` as `p → 1`. -/
theorem tendsto_renyiEntropy_one {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    (h_int : ∃ ε : ℝ, 0 < ε ∧
      Integrable (fun x ↦ normRnDeriv μ ν x ^ ε) μ ∧
      Integrable (fun x ↦ normRnDeriv μ ν x ^ (-ε)) μ) :
    Tendsto (fun p ↦ renyiEntropy p μ ν) (𝓝 1) (𝓝 (shannonEntropy μ ν)) := by
  rcases h_int with ⟨ε, hε, h_pos, h_neg⟩
  have hlog_mu : Integrable (fun x ↦ Real.log (normRnDeriv μ ν x)) μ :=
    pme_integrable_log_of_rpow (ae_normRnDeriv_pos hμν) hε h_pos h_neg
  have hlog_nu :
      Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν :=
    (integrable_rnDeriv_mul_log_iff hμν).mpr hlog_mu
  have h_shannon : shannonEntropy μ ν = -Real.log (powerMean μ 0 (normRnDeriv μ ν)) :=
    (shannonEntropy_eq_neg_log_powerMean_zero hμν hlog_nu).1
  have h_pm_lim : Tendsto (fun q ↦ powerMean μ q (normRnDeriv μ ν)) (𝓝 0)
      (𝓝 (powerMean μ 0 (normRnDeriv μ ν))) :=
    tendsto_powerMean_zero_of_integrable (ae_normRnDeriv_pos hμν) ⟨ε, hε, h_pos, h_neg⟩
  have h_sub_lim : Tendsto (fun p : ℝ ↦ p - 1) (𝓝[≠] 1) (𝓝 0) := by
    have : Tendsto (fun p : ℝ ↦ p - 1) (𝓝 1) (𝓝 (1 - 1)) := tendsto_id.sub tendsto_const_nhds
    rw [sub_self] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have h_pm_p : Tendsto (fun p ↦ powerMean μ (p - 1) (normRnDeriv μ ν)) (𝓝[≠] 1)
      (𝓝 (powerMean μ 0 (normRnDeriv μ ν))) :=
    h_pm_lim.comp h_sub_lim
  have h0_pos : 0 < powerMean μ 0 (normRnDeriv μ ν) :=
    powerMean_pos_of_integrable 0 (ae_normRnDeriv_pos hμν) (fun h ↦ absurd rfl h)
  have h_neg_log : Tendsto (fun p ↦ -Real.log (powerMean μ (p - 1) (normRnDeriv μ ν))) (𝓝[≠] 1)
      (𝓝 (-Real.log (powerMean μ 0 (normRnDeriv μ ν)))) :=
    (Real.continuousAt_log h0_pos.ne').tendsto.comp h_pm_p |>.neg
  have h_ev_eq : ∀ᶠ p : ℝ in 𝓝[≠] 1,
      -Real.log (powerMean μ (p - 1) (normRnDeriv μ ν)) = renyiEntropy p μ ν := by
    have h_ball : ∀ᶠ p : ℝ in 𝓝[≠] 1, p ∈ Metric.ball (1 : ℝ) (min ε 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        (Metric.ball_mem_nhds 1 (lt_min hε zero_lt_one))
    filter_upwards [h_ball, self_mem_nhdsWithin] with p hp_ball (hp1 : p ≠ 1)
    rw [Metric.mem_ball, Real.dist_eq] at hp_ball
    have hp0 : p ≠ 0 := by
      have hlt : |p - 1| < 1 := hp_ball.trans_le (min_le_right _ _)
      linarith [abs_lt.mp hlt]
    have h_abs_le : |p - 1| ≤ ε := (hp_ball.trans_le (min_le_left _ _)).le
    have hp_mu : Integrable (fun x ↦ normRnDeriv μ ν x ^ (p - 1)) μ :=
      pme_integrable_rpow_of_abs_le (ae_normRnDeriv_pos hμν) hε h_abs_le h_pos h_neg
    have hp_nu : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ p) ν :=
      (integrable_rnDeriv_rpow_iff hμν hp0).mpr hp_mu
    exact (renyiEntropy_eq_neg_log_powerMean_of_ne hμν hp0 hp1 hp_nu).1.symm
  have h_nhds_ne : Tendsto (fun p ↦ renyiEntropy p μ ν) (𝓝[≠] 1) (𝓝 (shannonEntropy μ ν)) := by
    rw [h_shannon]
    exact h_neg_log.congr' h_ev_eq
  have h_at_one : renyiEntropy 1 μ ν = shannonEntropy μ ν := renyiEntropy_one μ ν
  rw [← h_at_one] at h_nhds_ne ⊢
  exact continuousWithinAt_compl_self.mp h_nhds_ne

/-! ### 3. Monotonicity of Power Means and Rényi Entropies -/

private lemma pme_isProb_inv_smul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [NeZero μ] [IsFiniteMeasure μ] :
    IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) :=
  ⟨by
    rw [smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel (NeZero.ne (μ Set.univ)) (measure_ne_top μ Set.univ)]⟩

private lemma pme_powerMean_eq_prob_integral_rpow {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p : ℝ} (hp : p ≠ 0) (f : X → ℝ) :
    powerMean μ p f = (∫ x, f x ^ p ∂((μ Set.univ)⁻¹ • μ)) ^ (1 / p) := by
  rw [powerMean_of_ne_zero hp, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← measureReal_def, one_div]

/-- Monotonicity of `L^p` power means for `r ≤ s` under endpoint integrability, assuming `0 ≤ f`
`μ`-a.e. and `0 < f` `μ`-a.e. when `r ≤ 0`. -/
theorem powerMean_mono_of_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] {r s : ℝ} (hrs : r ≤ s) {f : X → ℝ}
    (hf_nonneg : ∀ᵐ x ∂μ, 0 ≤ f x) (hf_pos : r ≤ 0 → ∀ᵐ x ∂μ, 0 < f x)
    (hr_int : if r = 0 then Integrable (fun x ↦ Real.log (f x)) μ
      else Integrable (fun x ↦ f x ^ r) μ)
    (hs_int : if s = 0 then Integrable (fun x ↦ Real.log (f x)) μ
      else Integrable (fun x ↦ f x ^ s) μ) :
    powerMean μ r f ≤ powerMean μ s f := by
  by_cases hr : r ≤ 0
  · exact powerMean_mono hrs (hf_pos hr) hr_int hs_int
  · have hr_pos : 0 < r := lt_of_not_ge hr
    have hs_pos : 0 < s := hr_pos.trans_le hrs
    simp only [hr_pos.ne', hs_pos.ne', ↓reduceIte] at hr_int hs_int
    have _ : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) := pme_isProb_inv_smul μ
    have hc_ne_zero : (μ Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top μ Set.univ)
    have hc_ne_top : (μ Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (NeZero.ne (μ Set.univ))
    have hρ_nonneg : ∀ᵐ x ∂((μ Set.univ)⁻¹ • μ), 0 ≤ f x :=
      (Measure.ae_ennreal_smul_measure_iff hc_ne_zero).mpr hf_nonneg
    rw [pme_powerMean_eq_prob_integral_rpow μ hr_pos.ne' f,
      pme_powerMean_eq_prob_integral_rpow μ hs_pos.ne' f]
    exact PaperLib.MeasureTheory.integral_rpow_le_rpow_of_le hr_pos hrs hρ_nonneg
      (hr_int.smul_measure hc_ne_top) (hs_int.smul_measure hc_ne_top)

/-- Strict monotonicity equality characterization for `L^p` power means (`r < s`): assuming
`0 ≤ f` `μ`-a.e. and `0 < f` `μ`-a.e. when `r ≤ 0`, equality holds if and only if `f` is `μ`-a.e.
constant. -/
theorem powerMean_eq_iff_of_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [NeZero μ] [IsFiniteMeasure μ] {r s : ℝ} (hrs : r < s) {f : X → ℝ}
    (hf_nonneg : ∀ᵐ x ∂μ, 0 ≤ f x) (hf_pos : r ≤ 0 → ∀ᵐ x ∂μ, 0 < f x)
    (hr_int : if r = 0 then Integrable (fun x ↦ Real.log (f x)) μ
      else Integrable (fun x ↦ f x ^ r) μ)
    (hs_int : if s = 0 then Integrable (fun x ↦ Real.log (f x)) μ
      else Integrable (fun x ↦ f x ^ s) μ) :
    powerMean μ r f = powerMean μ s f ↔ ∃ c : ℝ, f =ᵐ[μ] fun _ ↦ c := by
  by_cases hr : r ≤ 0
  · rw [powerMean_eq_iff hrs (hf_pos hr) hr_int hs_int]
    refine ⟨fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    obtain ⟨x₀, hx₀_pos, hx₀_eq⟩ := ((hf_pos hr).and hc).exists
    exact ⟨c, by rwa [hx₀_eq] at hx₀_pos, hc⟩
  · have hr_pos : 0 < r := lt_of_not_ge hr
    have hs_pos : 0 < s := hr_pos.trans hrs
    simp only [hr_pos.ne', hs_pos.ne', ↓reduceIte] at hr_int hs_int
    have _ : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) := pme_isProb_inv_smul μ
    have hc_ne_zero : (μ Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top μ Set.univ)
    have hc_ne_top : (μ Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (NeZero.ne (μ Set.univ))
    have hρ_nonneg : ∀ᵐ x ∂((μ Set.univ)⁻¹ • μ), 0 ≤ f x :=
      (Measure.ae_ennreal_smul_measure_iff hc_ne_zero).mpr hf_nonneg
    rw [pme_powerMean_eq_prob_integral_rpow μ hr_pos.ne' f,
      pme_powerMean_eq_prob_integral_rpow μ hs_pos.ne' f,
      PaperLib.MeasureTheory.integral_rpow_eq_rpow_iff hr_pos hrs hρ_nonneg
        (hr_int.smul_measure hc_ne_top) (hs_int.smul_measure hc_ne_top)]
    refine exists_congr fun c ↦ ?_
    change (∀ᶠ x in ae ((μ Set.univ)⁻¹ • μ), f x = c) ↔ ∀ᶠ x in ae μ, f x = c
    rw [Measure.ae_ennreal_smul_measure_eq hc_ne_zero]

private lemma pme_renyiEntropy_eq_neg_log_powerMean_of_nonneg {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    {p : ℝ} (hp0 : 0 ≤ p)
    (hp_int : if p = 0 then True
      else if p = 1 then
        Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν
      else Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ p) ν) :
    renyiEntropy p μ ν = -Real.log (powerMean μ (p - 1) (normRnDeriv μ ν)) ∧
      (if p - 1 = 0 then Integrable (fun x ↦ Real.log (normRnDeriv μ ν x)) μ
      else Integrable (fun x ↦ normRnDeriv μ ν x ^ (p - 1)) μ) := by
  by_cases hp_zero : p = 0
  · subst hp_zero
    rw [zero_sub]
    refine ⟨renyiEntropy_zero_eq_neg_log_powerMean hμν, ?_⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num : (-1 : ℝ) ≠ 0))]
    have hinv := integrable_inv_normRnDeriv hμν
    refine hinv.congr (Eventually.of_forall fun x ↦ ?_)
    exact (Real.rpow_neg_one (normRnDeriv μ ν x)).symm
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp_zero)] at hp_int
    by_cases hp_one : p = 1
    · subst hp_one
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hp_int
      rw [sub_self, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), renyiEntropy_one]
      exact ⟨(shannonEntropy_eq_neg_log_powerMean_zero hμν hp_int).1,
        (integrable_rnDeriv_mul_log_iff hμν).mp hp_int⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp_one)] at hp_int
      have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp_one
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp1_ne)]
      exact ⟨(renyiEntropy_eq_neg_log_powerMean_of_ne hμν hp_zero hp_one hp_int).1,
        (integrable_rnDeriv_rpow_iff hμν hp_zero).mp hp_int⟩

/-- Rényi entropy is antitone in its order `0 ≤ r < s`: `H^s_ν(μ, X) ≤ H^r_ν(μ, X)`. -/
theorem renyiEntropy_antitone {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r < s)
    (hr_int : if r = 0 then True
      else if r = 1 then
        Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν
      else Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ r) ν)
    (hs_int : if s = 1 then
        Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν
      else Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ s) ν) :
    renyiEntropy s μ ν ≤ renyiEntropy r μ ν := by
  have hs0 : 0 ≤ s := hr0.trans hrs.le
  have hs_ne0 : s ≠ 0 := (hr0.trans_lt hrs).ne'
  have hs_int' : (if s = 0 then True
      else if s = 1 then
        Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν
      else Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ s) ν) := by
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs_ne0)]
    exact hs_int
  obtain ⟨hr_eq, hr_pm⟩ := pme_renyiEntropy_eq_neg_log_powerMean_of_nonneg hμν hr0 hr_int
  obtain ⟨hs_eq, hs_pm⟩ := pme_renyiEntropy_eq_neg_log_powerMean_of_nonneg hμν hs0 hs_int'
  have hmono := powerMean_mono (by linarith : r - 1 ≤ s - 1) (ae_normRnDeriv_pos hμν) hr_pm hs_pm
  have hpos_r : 0 < powerMean μ (r - 1) (normRnDeriv μ ν) := by
    refine powerMean_pos_of_integrable (r - 1) (ae_normRnDeriv_pos hμν) fun hne ↦ ?_
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hr_pm
    exact hr_pm
  rw [hr_eq, hs_eq, neg_le_neg_iff]
  exact Real.log_le_log hpos_r hmono

/-- Equality in Rényi entropy monotonicity (`0 ≤ r < s`) holds if and only if `normRnDeriv μ ν` is
`μ`-a.e. constant. -/
theorem renyiEntropy_eq_iff {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r < s)
    (hr_int : if r = 0 then True
      else if r = 1 then
        Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν
      else Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ r) ν)
    (hs_int : if s = 1 then
        Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν
      else Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ s) ν) :
    renyiEntropy r μ ν = renyiEntropy s μ ν ↔
      ∃ c : ℝ, 0 < c ∧ normRnDeriv μ ν =ᵐ[μ] fun _ ↦ c := by
  have hs0 : 0 ≤ s := hr0.trans hrs.le
  have hs_ne0 : s ≠ 0 := (hr0.trans_lt hrs).ne'
  have hs_int' : (if s = 0 then True
      else if s = 1 then
        Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν
      else Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ s) ν) := by
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs_ne0)]
    exact hs_int
  obtain ⟨hr_eq, hr_pm⟩ := pme_renyiEntropy_eq_neg_log_powerMean_of_nonneg hμν hr0 hr_int
  obtain ⟨hs_eq, hs_pm⟩ := pme_renyiEntropy_eq_neg_log_powerMean_of_nonneg hμν hs0 hs_int'
  have hpos_r : 0 < powerMean μ (r - 1) (normRnDeriv μ ν) := by
    refine powerMean_pos_of_integrable (r - 1) (ae_normRnDeriv_pos hμν) fun hne ↦ ?_
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hr_pm
    exact hr_pm
  have hpos_s : 0 < powerMean μ (s - 1) (normRnDeriv μ ν) := by
    refine powerMean_pos_of_integrable (s - 1) (ae_normRnDeriv_pos hμν) fun hne ↦ ?_
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hs_pm
    exact hs_pm
  rw [hr_eq, hs_eq, neg_inj, Real.log_injOn_pos.eq_iff hpos_r hpos_s]
  exact powerMean_eq_iff (by linarith : r - 1 < s - 1) (ae_normRnDeriv_pos hμν) hr_pm hs_pm

private lemma pme_ae_const_normRnDeriv_iff_restrict {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) :
    (∃ c : ℝ, 0 < c ∧ normRnDeriv μ ν =ᵐ[μ] fun _ ↦ c) ↔
      ∃ c : ℝ, 0 < c ∧ μ = ENNReal.ofReal c • ν.restrict (effectiveSupport μ ν) := by
  have hm_pos : 0 < μ.real Set.univ := pme_measureReal_univ_pos μ
  let S : Set X := effectiveSupport μ ν
  have hS : MeasurableSet S := measurableSet_effectiveSupport μ ν
  constructor
  · rintro ⟨a, ha, h_ae⟩
    let c : ℝ := a * μ.real Set.univ
    have hc : 0 < c := mul_pos ha hm_pos
    refine ⟨c, hc, ?_⟩
    have h_rn_mu : μ.rnDeriv ν =ᵐ[μ] fun _ ↦ ENNReal.ofReal c := by
      filter_upwards [h_ae, hμν (Measure.rnDeriv_lt_top μ ν)] with x hx hxtop
      have h_eq : (μ.rnDeriv ν x).toReal = c := by
        rw [normRnDeriv_def] at hx
        dsimp only [c]
        calc (μ.rnDeriv ν x).toReal
            = ((μ.real Set.univ)⁻¹ * (μ.rnDeriv ν x).toReal) * μ.real Set.univ := by
                field_simp [hm_pos.ne']
          _ = a * μ.real Set.univ := by rw [hx]
      rw [← ENNReal.ofReal_toReal hxtop.ne, h_eq]
    let A : Set X := S ∩ (μ.rnDeriv ν ⁻¹' {ENNReal.ofReal c}ᶜ)
    have hA_meas : MeasurableSet A :=
      hS.inter ((Measure.measurable_rnDeriv μ ν) (measurableSet_singleton _).compl)
    have hμA : μ A = 0 := by
      have hnot : ∀ᵐ x ∂μ, x ∉ A := h_rn_mu.mono fun x hx hmem ↦ hmem.2 hx
      have heq : A = {x | ¬ x ∉ A} := by ext x; simp
      rw [heq]
      exact ae_iff.mp hnot
    have hlint : ∫⁻ x in A, μ.rnDeriv ν x ∂ν = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.setLIntegral_rnDeriv_le A).trans_eq hμA)
    rw [setLIntegral_eq_zero_iff hA_meas (Measure.measurable_rnDeriv μ ν)] at hlint
    have h_rn_ind : μ.rnDeriv ν =ᵐ[ν] S.indicator (fun _ ↦ ENNReal.ofReal c) := by
      filter_upwards [hlint, Measure.rnDeriv_lt_top μ ν] with x hxA hxtop
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS]
        by_contra hne
        have hmem : x ∈ A := ⟨hxS, hne⟩
        have h0 : μ.rnDeriv ν x = 0 := hxA hmem
        have hpos : 0 < (μ.rnDeriv ν x).toReal := by
          dsimp only [S] at hxS
          rwa [effectiveSupport_def, Set.mem_ofPred_eq] at hxS
        simp [h0] at hpos
      · rw [Set.indicator_of_notMem hxS]
        have hx' : ¬ 0 < (μ.rnDeriv ν x).toReal := by
          dsimp only [S] at hxS
          rwa [effectiveSupport_def, Set.mem_ofPred_eq] at hxS
        have h0 : (μ.rnDeriv ν x).toReal = 0 :=
          le_antisymm (not_lt.mp hx') ENNReal.toReal_nonneg
        rw [← ENNReal.ofReal_toReal hxtop.ne, h0, ENNReal.ofReal_zero]
    have hμ_wd : μ = ν.withDensity (μ.rnDeriv ν) := (Measure.withDensity_rnDeriv_eq μ ν hμν).symm
    ext T hT
    calc μ T
        = (ν.withDensity (μ.rnDeriv ν)) T := congrArg (fun m : Measure X ↦ m T) hμ_wd
      _ = (ν.withDensity (S.indicator (fun _ ↦ ENNReal.ofReal c))) T := by
          rw [withDensity_congr_ae h_rn_ind]
      _ = ∫⁻ x in T, S.indicator (fun _ ↦ ENNReal.ofReal c) x ∂ν := withDensity_apply _ hT
      _ = ENNReal.ofReal c * ν (T ∩ S) := by
          rw [lintegral_indicator hS, Measure.restrict_restrict hS, setLIntegral_const,
            Set.inter_comm S T]
      _ = (ENNReal.ofReal c • ν.restrict S) T := by
          rw [smul_apply, smul_eq_mul, Measure.restrict_apply hT]
  · rintro ⟨c, hc, hμ_eq⟩
    refine ⟨(μ.real Set.univ)⁻¹ * c, mul_pos (inv_pos.mpr hm_pos) hc, ?_⟩
    have h_rn_nu : μ.rnDeriv ν =ᵐ[ν] S.indicator (fun _ ↦ ENNReal.ofReal c) := by
      have h1 : μ.rnDeriv ν =ᵐ[ν] (ENNReal.ofReal c • ν.restrict S).rnDeriv ν := by
        rw [hμ_eq]
      have h2 := Measure.rnDeriv_smul_left_of_ne_top (ν.restrict S) ν (r := ENNReal.ofReal c)
        ENNReal.ofReal_ne_top
      have h3 := Measure.rnDeriv_restrict ν ν hS
      filter_upwards [h1, h2, h3, ν.rnDeriv_self] with x hx1 hx2 hx3 hx4
      rw [hx1, hx2, Pi.smul_apply, hx3, smul_eq_mul]
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem hxS, hx4, mul_one]
      · rw [Set.indicator_of_notMem hxS, Set.indicator_of_notMem hxS, mul_zero]
    have hμ_S : ∀ᵐ x ∂μ, x ∈ S := by
      filter_upwards [pme_ae_rnDeriv_pos hμν] with x hx
      dsimp only [S]
      rwa [effectiveSupport_def, Set.mem_ofPred_eq]
    filter_upwards [hμν h_rn_nu, hμ_S] with x hx hxS
    rw [normRnDeriv_def, hx, Set.indicator_of_mem hxS, ENNReal.toReal_ofReal hc.le]

/-- Equality in Rényi entropy monotonicity (`0 ≤ r < s`) holds if and only if `μ` is proportional
to `ν` restricted to `effectiveSupport μ ν`. -/
theorem renyiEntropy_eq_iff_restrict {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r < s)
    (hr_int : if r = 0 then True
      else if r = 1 then
        Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν
      else Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ r) ν)
    (hs_int : if s = 1 then
        Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν
      else Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ s) ν) :
    renyiEntropy r μ ν = renyiEntropy s μ ν ↔
      ∃ c : ℝ, 0 < c ∧ μ = ENNReal.ofReal c • ν.restrict (effectiveSupport μ ν) :=
  (renyiEntropy_eq_iff hμν hr0 hrs hr_int hs_int).trans (pme_ae_const_normRnDeriv_iff_restrict hμν)

/-- Under mutual absolute continuity `μ ≪ ν` and `ν ≪ μ`, equality `H^r = H^s` (`0 ≤ r < s`)
holds if and only if `μ = ENNReal.ofReal c • ν` for some `c > 0`. -/
theorem renyiEntropy_eq_iff_of_mutual_ac {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r < s)
    (hr_int : if r = 0 then True
      else if r = 1 then
        Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν
      else Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ r) ν)
    (hs_int : if s = 1 then
        Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν
      else Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ s) ν) :
    renyiEntropy r μ ν = renyiEntropy s μ ν ↔
      ∃ c : ℝ, 0 < c ∧ μ = ENNReal.ofReal c • ν := by
  have hS_ae : ∀ᵐ x ∂ν, x ∈ effectiveSupport μ ν := by
    filter_upwards [hνμ (pme_ae_rnDeriv_pos hμν)] with x hx
    rwa [effectiveSupport_def, Set.mem_ofPred_eq]
  have h_rest : ν.restrict (effectiveSupport μ ν) = ν :=
    Measure.restrict_eq_self_of_ae_mem hS_ae
  rw [renyiEntropy_eq_iff_restrict hμν hr0 hrs hr_int hs_int, h_rest]

/-! ### 4. Reference-Measure Upper Bounds and Shannon Entropy Maximization -/

/-- For `p > 1` and `μ ≪ ν`, `μ(X) ≤ M_ν^p(dμ/dν) * ν(X)` (`lem:M`). -/
theorem measure_le_powerMean_mul_ref {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    {p : ℝ} (hp : 1 < p)
    (h_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ p) ν) :
    μ.real Set.univ ≤ powerMean ν p (fun x ↦ (μ.rnDeriv ν x).toReal) * ν.real Set.univ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hν_pos : 0 < ν.real Set.univ := pme_measureReal_univ_pos ν
  have hmem : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ∈ Set.Ici 0 :=
    Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  have hh_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν := by
    have h1 : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal • (1 : ℝ)) ν :=
      (integrable_rnDeriv_smul_iff (E := ℝ) hμν).mpr (integrable_const 1)
    simpa only [smul_eq_mul, mul_one] using h1
  have hjen := PaperLib.ConvexOn.map_average_le_real (convexOn_rpow hp.le) hmem hh_int h_int
  have h_avg : ⨍ x, (μ.rnDeriv ν x).toReal ∂ν = μ.real Set.univ / ν.real Set.univ := by
    have h_int_rn : ∫ x, (μ.rnDeriv ν x).toReal ∂ν = μ.real Set.univ := by
      have h1 : ∫ x, (μ.rnDeriv ν x).toReal • (1 : ℝ) ∂ν = ∫ _, (1 : ℝ) ∂μ :=
        integral_rnDeriv_smul (E := ℝ) hμν
      simpa only [smul_eq_mul, mul_one, integral_const] using h1
    rw [average_eq, smul_eq_mul, h_int_rn, div_eq_inv_mul]
  have h_avg_rhs : ⨍ x, (μ.rnDeriv ν x).toReal ^ p ∂ν =
      (ν.real Set.univ)⁻¹ * ∫ x, (μ.rnDeriv ν x).toReal ^ p ∂ν := by
    rw [average_eq, smul_eq_mul]
  rw [h_avg, h_avg_rhs] at hjen
  have h_nn : 0 ≤ μ.real Set.univ / ν.real Set.univ :=
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have h_rpow := Real.rpow_le_rpow (Real.rpow_nonneg h_nn p) hjen (inv_nonneg.mpr hp_pos.le)
  rw [Real.rpow_rpow_inv h_nn hp0, ← powerMean_of_ne_zero hp0] at h_rpow
  exact (div_le_iff₀ hν_pos).mp h_rpow

/-- For `p > 1` and nonzero finite `μ ≪ ν`, `μ(X) ≤ M_μ^{p-1}(dμ/dν) * ν(X)` (`lem:M`). -/
theorem measure_le_powerMean_sub_one_mul_ref {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) {p : ℝ} (hp : 1 < p)
    (h_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ p) ν) :
    μ.real Set.univ ≤
      powerMean μ (p - 1) (fun x ↦ (μ.rnDeriv ν x).toReal) * ν.real Set.univ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hμ_pos : 0 < μ.real Set.univ := pme_measureReal_univ_pos μ
  have hν_pos : 0 < ν.real Set.univ := pme_measureReal_univ_pos ν
  have h1 := measure_le_powerMean_mul_ref hμν hp h_int
  rw [powerMean_of_ne_zero hp0] at h1
  set I : ℝ := ∫ x, (μ.rnDeriv ν x).toReal ^ p ∂ν
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p
  have h_p := Real.rpow_le_rpow hμ_pos.le h1 (zero_lt_one.trans hp).le
  have h_rhs_eq : (((ν.real Set.univ)⁻¹ * I) ^ p⁻¹ * ν.real Set.univ) ^ p =
      I * ν.real Set.univ ^ (p - 1) := by
    have hνp : (ν.real Set.univ)⁻¹ * ν.real Set.univ ^ p = ν.real Set.univ ^ (p - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hν_pos, neg_add_eq_sub]
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hν_pos.le,
      Real.rpow_inv_rpow (by positivity) hp0]
    calc (ν.real Set.univ)⁻¹ * I * ν.real Set.univ ^ p
        = I * ((ν.real Set.univ)⁻¹ * ν.real Set.univ ^ p) := by ring
      _ = I * ν.real Set.univ ^ (p - 1) := by rw [hνp]
  rw [h_rhs_eq] at h_p
  have h_div : μ.real Set.univ ^ (p - 1) ≤
      (μ.real Set.univ)⁻¹ * I * ν.real Set.univ ^ (p - 1) := by
    have hμ_pow : μ.real Set.univ ^ p = μ.real Set.univ * μ.real Set.univ ^ (p - 1) := by
      calc μ.real Set.univ ^ p = μ.real Set.univ ^ (1 + (p - 1)) := by ring_nf
        _ = μ.real Set.univ ^ (1 : ℝ) * μ.real Set.univ ^ (p - 1) := Real.rpow_add hμ_pos _ _
        _ = μ.real Set.univ * μ.real Set.univ ^ (p - 1) := by rw [Real.rpow_one]
    rw [hμ_pow] at h_p
    have hmul := mul_le_mul_of_nonneg_left h_p (inv_nonneg.mpr hμ_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hμ_pos.ne', one_mul, ← mul_assoc] at hmul
  have h_rpow2 := Real.rpow_le_rpow (Real.rpow_nonneg hμ_pos.le _) h_div (inv_nonneg.mpr hp1_pos.le)
  rw [Real.rpow_rpow_inv hμ_pos.le hp1_pos.ne',
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hν_pos.le _),
    Real.rpow_rpow_inv hν_pos.le hp1_pos.ne'] at h_rpow2
  have h_int_eq : I = ∫ x, (μ.rnDeriv ν x).toReal ^ (p - 1) ∂μ := by
    have heq : (fun x ↦ (μ.rnDeriv ν x).toReal ^ p) =
        fun x ↦ (μ.rnDeriv ν x).toReal • (μ.rnDeriv ν x).toReal ^ (p - 1) := by
      ext x; exact (pme_rnDeriv_mul_rpow_sub_one μ ν hp0 x).symm
    dsimp only [I]
    rw [heq]
    exact integral_rnDeriv_smul (E := ℝ) hμν
  rwa [h_int_eq, ← powerMean_of_ne_zero hp1_pos.ne'] at h_rpow2

/-- Upper bound `H^p_ν(μ, X) ≤ log ν(X)` for all `p ≥ 0` (`remark:ent-max`). -/
theorem renyiEntropy_le_log_ref {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) {p : ℝ} (hp0 : 0 ≤ p)
    (hp_int : if p = 0 then True
      else if p = 1 then
        Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν
      else Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ p) ν) :
    renyiEntropy p μ ν ≤ Real.log (ν.real Set.univ) := by
  have h0_le : renyiEntropy 0 μ ν ≤ Real.log (ν.real Set.univ) := by
    rw [renyiEntropy_zero]
    exact Real.log_le_log (pme_effectiveSupport_measure_pos hμν)
      (measureReal_mono (Set.subset_univ _))
  by_cases hp_zero : p = 0
  · subst hp_zero; exact h0_le
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp_zero)] at hp_int
    rcases le_or_gt p 1 with hp_le1 | hp_gt1
    · have h0_le_p := renyiEntropy_antitone hμν le_rfl hp_pos (by simp) hp_int
      exact h0_le_p.trans h0_le
    · have hp1 : p ≠ 1 := hp_gt1.ne'
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp1)] at hp_int
      have h_ren := (renyiEntropy_eq_neg_log_powerMean_of_ne hμν hp_zero hp1 hp_int).2
      have h_bound := measure_le_powerMean_sub_one_mul_ref hμν hp_gt1 hp_int
      have h_int_rn : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ (p - 1)) μ := by
        have heq : (fun x ↦ (μ.rnDeriv ν x).toReal ^ p) =
            fun x ↦ (μ.rnDeriv ν x).toReal • (μ.rnDeriv ν x).toReal ^ (p - 1) := by
          ext x; exact (pme_rnDeriv_mul_rpow_sub_one μ ν hp_zero x).symm
        rw [heq] at hp_int
        exact (integrable_rnDeriv_smul_iff (E := ℝ) hμν).mp hp_int
      have h_pm_pos : 0 < powerMean μ (p - 1) (fun x ↦ (μ.rnDeriv ν x).toReal) :=
        powerMean_pos_of_integrable (p - 1) (pme_ae_rnDeriv_pos hμν) (fun _ ↦ h_int_rn)
      have h_log := Real.log_le_log (pme_measureReal_univ_pos μ) h_bound
      rw [Real.log_mul h_pm_pos.ne' (pme_measureReal_univ_ne_zero ν)] at h_log
      linarith

/-- Shannon entropy of a positive scalar multiple `c • ν` with respect to `ν` equals
`log ν(X)`. -/
theorem shannonEntropy_smul_self {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [NeZero ν] [IsFiniteMeasure ν] {c : ℝ} (hc : 0 < c) :
    shannonEntropy (ENNReal.ofReal c • ν) ν = Real.log (ν.real Set.univ) := by
  have hν_pos : 0 < ν.real Set.univ := pme_measureReal_univ_pos ν
  have h_rn : (ENNReal.ofReal c • ν).rnDeriv ν =ᵐ[ν] fun _ ↦ ENNReal.ofReal c := by
    filter_upwards [Measure.rnDeriv_smul_left_of_ne_top ν ν ENNReal.ofReal_ne_top,
      ν.rnDeriv_self] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2, smul_eq_mul, mul_one]
  have h_ae : (fun x ↦ ((ENNReal.ofReal c • ν).rnDeriv ν x).toReal *
      Real.log ((ENNReal.ofReal c • ν).rnDeriv ν x).toReal) =ᵐ[ν] fun _ ↦ c * Real.log c :=
    h_rn.mono fun _ hx ↦ by dsimp only; rw [hx, ENNReal.toReal_ofReal hc.le]
  have h_univ : (ENNReal.ofReal c • ν).real Set.univ = c * ν.real Set.univ := by
    rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc.le, measureReal_def]
  rw [shannonEntropy_def, h_univ, integral_congr_ae h_ae, integral_const, smul_eq_mul,
    Real.log_mul hc.ne' hν_pos.ne']
  field_simp [hc.ne', hν_pos.ne']
  ring

/-- Equality `S_ν(μ, X) = log ν(X)` holds if and only if `μ = ENNReal.ofReal c • ν` for some
`c > 0` (`prop:ent-max`). -/
theorem shannonEntropy_eq_log_ref_iff {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν)
    (h_int :
      Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν) :
    shannonEntropy μ ν = Real.log (ν.real Set.univ) ↔
      ∃ c : ℝ, 0 < c ∧ μ = ENNReal.ofReal c • ν := by
  constructor
  · intro h_eq
    have h1_le_0 : renyiEntropy 1 μ ν ≤ renyiEntropy 0 μ ν :=
      renyiEntropy_antitone hμν le_rfl zero_lt_one (by simp) (by simp [h_int])
    have h0_le : renyiEntropy 0 μ ν ≤ Real.log (ν.real Set.univ) := by
      rw [renyiEntropy_zero]
      exact Real.log_le_log (pme_effectiveSupport_measure_pos hμν)
        (measureReal_mono (Set.subset_univ _))
    rw [renyiEntropy_one] at h1_le_0
    have h01 : renyiEntropy 0 μ ν = renyiEntropy 1 μ ν := by
      rw [renyiEntropy_one]; exact le_antisymm (by linarith) h1_le_0
    have h0_eq : Real.log (ν.real (effectiveSupport μ ν)) = Real.log (ν.real Set.univ) := by
      rw [← renyiEntropy_zero]; linarith
    have h_univ_eq : ν.real (effectiveSupport μ ν) = ν.real Set.univ :=
      Real.log_injOn_pos (pme_effectiveSupport_measure_pos hμν) (pme_measureReal_univ_pos ν) h0_eq
    have h_meas_eq : ν (effectiveSupport μ ν) = ν Set.univ := by
      have h1 := congrArg ENNReal.ofReal h_univ_eq
      rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _),
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)] at h1
    have h_compl_zero : ν (effectiveSupport μ ν)ᶜ = 0 := by
      have hadd : ν (effectiveSupport μ ν) + ν (effectiveSupport μ ν)ᶜ = ν Set.univ := by
        rw [← measure_union disjoint_compl_right (measurableSet_effectiveSupport μ ν).compl,
          Set.union_compl_self]
      rw [h_meas_eq] at hadd
      exact (ENNReal.add_right_inj (measure_ne_top ν _)).mp (hadd.trans (add_zero _).symm)
    have h_rest : ν.restrict (effectiveSupport μ ν) = ν := by
      refine Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)
      have heq : {a | a ∉ effectiveSupport μ ν} = (effectiveSupport μ ν)ᶜ := rfl
      rwa [heq]
    obtain ⟨c, hc, h_restr⟩ :=
      (renyiEntropy_eq_iff_restrict hμν le_rfl zero_lt_one (by simp) (by simp [h_int])).mp h01
    rw [h_rest] at h_restr
    exact ⟨c, hc, h_restr⟩
  · rintro ⟨c, hc, rfl⟩
    exact shannonEntropy_smul_self ν hc

/-- Shannon entropy dominates Rényi entropy for `p ≥ 1` and is bounded above by `log ν(X)`
(`prop:ent-max`). -/
theorem shannonEntropy_max {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) {p : ℝ} (hp : 1 ≤ p)
    (h_shannon_int :
      Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν)
    (hp_int : p ≠ 1 → Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ p) ν) :
    renyiEntropy p μ ν ≤ shannonEntropy μ ν ∧ shannonEntropy μ ν ≤ Real.log (ν.real Set.univ) := by
  have h_le_log : shannonEntropy μ ν ≤ Real.log (ν.real Set.univ) := by
    rw [← renyiEntropy_one]
    exact renyiEntropy_le_log_ref hμν zero_le_one (by simp [h_shannon_int])
  refine ⟨?_, h_le_log⟩
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · rw [renyiEntropy_one]
  · rw [← renyiEntropy_one]
    exact renyiEntropy_antitone hμν zero_le_one hp_gt
      (by simp [h_shannon_int])
      (by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp_gt.ne')]; exact hp_int hp_gt.ne')

/-! ### 5. Product Factorization, Multiplicative Mean Characterization, and `Postulate 4_int` -/

/-- Product factorization of `L^p` power means (`lem:prod-space-mean`), assuming `0 ≤ f` `μ`-a.e.,
`0 ≤ f'` `ν`-a.e., and `0 < f`, `0 < f'` a.e. when `p ≤ 0`. -/
theorem powerMean_prod_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (p : ℝ) (f : X → ℝ) (f' : Y → ℝ) (μ : Measure X) (ν : Measure Y)
    [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν]
    (hf_nonneg : ∀ᵐ x ∂μ, 0 ≤ f x) (hf'_nonneg : ∀ᵐ y ∂ν, 0 ≤ f' y)
    (hf_pos : p ≤ 0 → ∀ᵐ x ∂μ, 0 < f x) (hf'_pos : p ≤ 0 → ∀ᵐ y ∂ν, 0 < f' y)
    (hf_int : if p = 0 then Integrable (fun x ↦ Real.log (f x)) μ
      else Integrable (fun x ↦ f x ^ p) μ)
    (hf'_int : if p = 0 then Integrable (fun y ↦ Real.log (f' y)) ν
      else Integrable (fun y ↦ f' y ^ p) ν) :
    powerMean (μ.prod ν) p (fun z : X × Y ↦ f z.1 * f' z.2) =
      powerMean μ p f * powerMean ν p f' := by
  by_cases hp : p ≤ 0
  · exact powerMean_prod p f f' μ ν (hf_pos hp) (hf'_pos hp) hf_int hf'_int
  · have hp_pos : 0 < p := lt_of_not_ge hp
    have hp0 : p ≠ 0 := hp_pos.ne'
    rw [powerMean_of_ne_zero hp0, powerMean_of_ne_zero hp0, powerMean_of_ne_zero hp0]
    have h_ae : (fun z : X × Y ↦ (f z.1 * f' z.2) ^ p) =ᵐ[μ.prod ν]
        fun z : X × Y ↦ f z.1 ^ p * f' z.2 ^ p := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf_nonneg,
        Measure.quasiMeasurePreserving_snd.ae hf'_nonneg] with z hz1 hz2
      exact Real.mul_rpow hz1 hz2
    have h_univ : (μ.prod ν).real Set.univ = μ.real Set.univ * ν.real Set.univ := by
      rw [← Set.univ_prod_univ, measureReal_prod_prod]
    rw [integral_congr_ae h_ae,
      MeasureTheory.integral_prod_mul (fun x ↦ f x ^ p) (fun y ↦ f' y ^ p), h_univ]
    have h_arg : (μ.real Set.univ * ν.real Set.univ)⁻¹ *
          ((∫ x, f x ^ p ∂μ) * ∫ y, f' y ^ p ∂ν) =
        ((μ.real Set.univ)⁻¹ * ∫ x, f x ^ p ∂μ) *
          ((ν.real Set.univ)⁻¹ * ∫ y, f' y ^ p ∂ν) := by
      rw [mul_inv]
      ring
    rw [h_arg]
    have h1_nn : 0 ≤ (μ.real Set.univ)⁻¹ * ∫ x, f x ^ p ∂μ :=
      mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (integral_nonneg_of_ae (hf_nonneg.mono fun _ hx ↦ Real.rpow_nonneg hx p))
    have h2_nn : 0 ≤ (ν.real Set.univ)⁻¹ * ∫ y, f' y ^ p ∂ν :=
      mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (integral_nonneg_of_ae (hf'_nonneg.mono fun _ hy ↦ Real.rpow_nonneg hy p))
    exact Real.mul_rpow h1_nn h2_nn

private lemma pme_quasiArithmeticMean_map_equiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (T : β ≃ᵐ α) (g : ℝ → ℝ) (f : α → ℝ) (μ : Measure α) :
    quasiArithmeticMean g (fun y ↦ f (T y)) (μ.map T.symm) = quasiArithmeticMean g f μ := by
  have h_univ : (μ.map T.symm).real Set.univ = μ.real Set.univ := by
    rw [map_measureReal_apply T.symm.measurable MeasurableSet.univ, Set.preimage_univ]
  rw [quasiArithmeticMean_def, quasiArithmeticMean_def, h_univ, integral_map_equiv]
  simp only [MeasurableEquiv.apply_symm_apply]

/-- Universe-polymorphic multiplicative characterization of the geometric mean
(`lem:mean-factorization`). -/
theorem powerMean_internal_mul_iff_zero (p : ℝ) :
    p = 0 ↔
      ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [NeZero μ] [IsFiniteMeasure μ]
        (f f' : X → ℝ), (∀ x, 0 < f x) → (∀ x, 0 < f' x) →
        (if p = 0 then Integrable (fun x ↦ Real.log (f x)) μ
          else Integrable (fun x ↦ f x ^ p) μ) →
        (if p = 0 then Integrable (fun x ↦ Real.log (f' x)) μ
          else Integrable (fun x ↦ f' x ^ p) μ) →
        powerMean μ p (fun x ↦ f x * f' x) = powerMean μ p f * powerMean μ p f' :=
  powerMean_mul_eq_iff_zero.{u} p

/-- Classification of quasi-arithmetic means satisfying product-space multiplicativity across
`Type u` (`rem:multip-mean-char`). -/
theorem multiplicative_quasiArithmeticMean_classification {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (h_prod : ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
      (μ : Measure X) (ν : Measure Y) [NeZero μ] [IsFiniteMeasure μ]
      [NeZero ν] [IsFiniteMeasure ν] (f : X → ℝ) (f' : Y → ℝ),
      Measurable f → Measurable f' → (∀ x, 0 < f x) → (∀ y, 0 < f' y) →
      Integrable (fun x ↦ g (f x)) μ → Integrable (fun y ↦ g (f' y)) ν →
      Integrable (fun z : X × Y ↦ g (f z.1 * f' z.2)) (μ.prod ν) →
      quasiArithmeticMean g (fun z : X × Y ↦ f z.1 * f' z.2) (μ.prod ν) =
        quasiArithmeticMean g f μ * quasiArithmeticMean g f' ν) :
    ∃ (a b p : ℝ), a ≠ 0 ∧
      ∀ t > 0, g t = if p = 0 then a * Real.log t + b else a * t ^ p + b := by
  have h_bin : ∀ x y lam c : ℝ, 0 < x → 0 < y → 0 < lam → lam < 1 → 0 < c →
      Real.invOnSet g (Set.Ioi 0) (lam * g (c * x) + (1 - lam) * g (c * y)) =
        c * Real.invOnSet g (Set.Ioi 0) (lam * g x + (1 - lam) * g y) := by
    intro x y lam c hx hy hlam0 hlam1 hc
    let μ₀ : Measure Bool := ENNReal.ofReal lam • Measure.dirac true +
      ENNReal.ofReal (1 - lam) • Measure.dirac false
    have hμ₀_ne : NeZero μ₀ := ⟨fun h ↦ by
      have h0 : μ₀ Set.univ = 0 := by rw [h]; rfl
      simp only [μ₀, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
        Pi.one_apply, mul_one, add_eq_zero] at h0
      exact (ENNReal.ofReal_pos.mpr hlam0).ne' h0.1⟩
    have hμ₀_fin : IsFiniteMeasure μ₀ := ⟨by
      simp only [μ₀, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
        Pi.one_apply, mul_one]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩⟩
    let T : ULift.{u, 0} Bool ≃ᵐ Bool := MeasurableEquiv.ulift
    let μ : Measure (ULift.{u, 0} Bool) := μ₀.map T.symm
    have hμ_ne : NeZero μ := ⟨fun h ↦ by
      have h0 : μ Set.univ = 0 := by rw [h]; rfl
      rw [Measure.map_apply T.symm.measurable MeasurableSet.univ, Set.preimage_univ] at h0
      exact NeZero.ne μ₀ (Measure.measure_univ_eq_zero.mp h0)⟩
    have hμ_fin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map μ₀ T.symm
    let ν : Measure PUnit.{u + 1} := Measure.dirac PUnit.unit
    let f₀ : Bool → ℝ := fun b ↦ if b then x else y
    let f : ULift.{u, 0} Bool → ℝ := fun b ↦ f₀ (T b)
    let f' : PUnit.{u + 1} → ℝ := fun _ ↦ c
    have hf_meas : Measurable f := (Measurable.of_discrete (f := f₀)).comp T.measurable
    have hf'_meas : Measurable f' := measurable_const
    have hf_pos : ∀ b, 0 < f b := fun b ↦ by cases hTb : T b <;> simp [f, f₀, hTb, hx, hy]
    have h_eq := h_prod μ ν f f' hf_meas hf'_meas hf_pos (fun _ ↦ hc)
      Integrable.of_finite Integrable.of_finite Integrable.of_finite
    have h_lhs : quasiArithmeticMean g (fun z : ULift.{u, 0} Bool × PUnit.{u + 1} ↦
        f z.1 * f' z.2) (μ.prod ν) = quasiArithmeticMean g (fun b ↦ c * f₀ b) μ₀ := by
      have h_mul : (fun z : ULift.{u, 0} Bool × PUnit.{u + 1} ↦ f z.1 * f' z.2) =
          fun z ↦ c * f z.1 := by ext z; dsimp [f']; ring
      have h_fst := quasiArithmeticMean_prod_fst g (fun b ↦ c * f b) μ ν
      rw [h_mul, h_fst]
      exact pme_quasiArithmeticMean_map_equiv T g (fun b ↦ c * f₀ b) μ₀
    have h_rhs1 : quasiArithmeticMean g f μ = quasiArithmeticMean g f₀ μ₀ :=
      pme_quasiArithmeticMean_map_equiv T g f₀ μ₀
    have h_rhs2 : quasiArithmeticMean g f' ν = c := quasiArithmeticMean_const hg_mono hc
    rw [h_lhs, h_rhs1, h_rhs2, mul_comm _ c] at h_eq
    have hμ₀_true : μ₀.real {true} = lam := by
      rw [measureReal_def]
      dsimp only [μ₀]
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp [ENNReal.toReal_ofReal hlam0.le]
    have hμ₀_false : μ₀.real {false} = 1 - lam := by
      rw [measureReal_def]
      dsimp only [μ₀]
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hlam1.le)]
    have h_bool1 : quasiArithmeticMean g f₀ μ₀ =
        Real.invOnSet g (Set.Ioi 0) (lam * g x + (1 - lam) * g y) := by
      rw [quasiArithmeticMean_bool, hμ₀_true, hμ₀_false]
      simp [f₀, add_sub_cancel]
    have h_bool2 : quasiArithmeticMean g (fun b ↦ c * f₀ b) μ₀ =
        Real.invOnSet g (Set.Ioi 0) (lam * g (c * x) + (1 - lam) * g (c * y)) := by
      rw [quasiArithmeticMean_bool, hμ₀_true, hμ₀_false]
      simp [f₀, add_sub_cancel]
    rwa [h_bool1, h_bool2] at h_eq
  exact ((quasiArithmeticMean_homogeneous_iff.{u} hg_cont hg_mono).out 2 3).mp h_bin

/-- Positive homogeneity across `Type u` from product-space multiplicativity
(`rem:multip-mean-char`). -/
theorem quasiArithmeticMean_homogeneous_of_prod {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (h_prod : ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
      (μ : Measure X) (ν : Measure Y) [NeZero μ] [IsFiniteMeasure μ]
      [NeZero ν] [IsFiniteMeasure ν] (f : X → ℝ) (f' : Y → ℝ),
      Measurable f → Measurable f' → (∀ x, 0 < f x) → (∀ y, 0 < f' y) →
      Integrable (fun x ↦ g (f x)) μ → Integrable (fun y ↦ g (f' y)) ν →
      Integrable (fun z : X × Y ↦ g (f z.1 * f' z.2)) (μ.prod ν) →
      quasiArithmeticMean g (fun z : X × Y ↦ f z.1 * f' z.2) (μ.prod ν) =
        quasiArithmeticMean g f μ * quasiArithmeticMean g f' ν) :
    ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [NeZero μ] [IsFiniteMeasure μ]
      (c : ℝ), 0 < c → ∀ f : X → ℝ, (∀ᵐ x ∂μ, 0 < f x) →
      Integrable (fun x ↦ g (f x)) μ → Integrable (fun x ↦ g (c * f x)) μ →
      quasiArithmeticMean g (fun x ↦ c * f x) μ = c * quasiArithmeticMean g f μ := by
  obtain ⟨a, b, p, ha, hg⟩ :=
    multiplicative_quasiArithmeticMean_classification hg_cont hg_mono h_prod
  intro X _ μ _ _ c hc f hf_pos hgf hgcf
  have hcf_pos : ∀ᵐ x ∂μ, 0 < c * f x := hf_pos.mono fun _ hx ↦ mul_pos hc hx
  have hgp_int : if p = 0 then Integrable (fun x ↦ Real.log (f x)) μ
      else Integrable (fun x ↦ f x ^ p) μ := by
    have h_base : Integrable (fun x ↦ a⁻¹ * (g (f x) - b)) μ :=
      (hgf.sub (integrable_const b)).const_mul a⁻¹
    by_cases hp : p = 0
    · simp only [hp, ↓reduceIte]
      refine h_base.congr (hf_pos.mono fun x hx ↦ ?_)
      have hgx := hg (f x) hx; simp only [hp, ↓reduceIte] at hgx
      dsimp only; rw [hgx]; field_simp [ha]; ring
    · simp only [hp, ↓reduceIte]
      refine h_base.congr (hf_pos.mono fun x hx ↦ ?_)
      have hgx := hg (f x) hx; simp only [hp, ↓reduceIte] at hgx
      dsimp only; rw [hgx]; field_simp [ha]; ring
  rw [quasiArithmeticMean_eq_powerMean_of_generator ha hg hf_pos hgf,
    quasiArithmeticMean_eq_powerMean_of_generator ha hg hcf_pos hgcf,
    powerMean_const_mul p hc hf_pos hgp_int]

private lemma pme_quasiArithmeticMean_prod_snd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (g : ℝ → ℝ) (f : Y → ℝ) (μ : Measure X) [NeZero μ] [IsFiniteMeasure μ]
    (ν : Measure Y) [SFinite ν] :
    quasiArithmeticMean g (fun z : X × Y ↦ f z.2) (μ.prod ν) = quasiArithmeticMean g f ν := by
  have hμ : μ.real Set.univ ≠ 0 := pme_measureReal_univ_ne_zero μ
  have h_univ : (μ.prod ν).real Set.univ = μ.real Set.univ * ν.real Set.univ := by
    rw [← Set.univ_prod_univ, measureReal_prod_prod]
  rw [quasiArithmeticMean_def, quasiArithmeticMean_def, integral_fun_snd (fun y ↦ g (f y)),
    smul_eq_mul, h_univ, mul_inv_rev]
  congr 1
  field_simp [hμ]

/-- Product additivity of `genGEntropy g` from `Postulate 4_int` under integrability
(`lem:4int-4`). -/
theorem genGEntropy_prod_of_postulate4Int {g : ℝ → ℝ} (h4int : Postulate4Int.{u} g)
    {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [NeZero μ₁] [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁]
    [NeZero μ₂] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂]
    (h₁ : μ₁ ≪ ν₁) (h₂ : μ₂ ≪ ν₂)
    (hint₁ : Integrable (fun x ↦ g (normRnDeriv μ₁ ν₁ x)) μ₁)
    (hint₂ : Integrable (fun y ↦ g (normRnDeriv μ₂ ν₂ y)) μ₂)
    (hint₁₂ : Integrable (fun z ↦ g (normRnDeriv (μ₁.prod μ₂) (ν₁.prod ν₂) z)) (μ₁.prod μ₂)) :
    genGEntropy g (μ₁.prod μ₂) (ν₁.prod ν₂) = genGEntropy g μ₁ ν₁ + genGEntropy g μ₂ ν₂ := by
  have hne : NeZero (μ₁.prod μ₂) := pme_neZero_prod μ₁ μ₂
  let f₁ : X × Y → ℝ := fun z ↦ normRnDeriv μ₁ ν₁ z.1
  let f₂ : X × Y → ℝ := fun z ↦ normRnDeriv μ₂ ν₂ z.2
  have hf₁_meas : Measurable f₁ := (measurable_normRnDeriv μ₁ ν₁).comp measurable_fst
  have hf₂_meas : Measurable f₂ := (measurable_normRnDeriv μ₂ ν₂).comp measurable_snd
  have hf₁_pos : ∀ᵐ z ∂(μ₁.prod μ₂), 0 < f₁ z :=
    Measure.quasiMeasurePreserving_fst.ae (ae_normRnDeriv_pos h₁)
  have hf₂_pos : ∀ᵐ z ∂(μ₁.prod μ₂), 0 < f₂ z :=
    Measure.quasiMeasurePreserving_snd.ae (ae_normRnDeriv_pos h₂)
  have hf₁_int : Integrable (fun z ↦ g (f₁ z)) (μ₁.prod μ₂) := hint₁.comp_fst μ₂
  have hf₂_int : Integrable (fun z ↦ g (f₂ z)) (μ₁.prod μ₂) := hint₂.comp_snd μ₁
  have h_ac_prod : μ₁.prod μ₂ ≪ ν₁.prod ν₂ := h₁.prod h₂
  have h_rn_eq : normRnDeriv (μ₁.prod μ₂) (ν₁.prod ν₂) =ᵐ[μ₁.prod μ₂] fun z ↦ f₁ z * f₂ z :=
    h_ac_prod (normRnDeriv_prod μ₁ ν₁ μ₂ ν₂)
  have hf₁₂_int : Integrable (fun z ↦ g (f₁ z * f₂ z)) (μ₁.prod μ₂) :=
    hint₁₂.congr (h_rn_eq.mono fun _ hx ↦ by dsimp only; rw [hx])
  have h_add := ((postulate4Int_def.{u} g).mp h4int) (μ₁.prod μ₂) f₁ f₂
    hf₁_meas hf₂_meas hf₁_pos hf₂_pos hf₁_int hf₂_int hf₁₂_int
  have h_lhs : tildeGenGEntropy g (fun z ↦ f₁ z * f₂ z) (μ₁.prod μ₂) =
      genGEntropy g (μ₁.prod μ₂) (ν₁.prod ν₂) := by
    rw [tildeGenGEntropy_def, genGEntropy_def, quasiArithmeticMean_congr_ae h_rn_eq.symm]
  have h_rhs1 : tildeGenGEntropy g f₁ (μ₁.prod μ₂) = genGEntropy g μ₁ ν₁ := by
    rw [tildeGenGEntropy_def, genGEntropy_def, quasiArithmeticMean_prod_fst]
  have h_rhs2 : tildeGenGEntropy g f₂ (μ₁.prod μ₂) = genGEntropy g μ₂ ν₂ := by
    rw [tildeGenGEntropy_def, genGEntropy_def, pme_quasiArithmeticMean_prod_snd]
  rwa [h_lhs, h_rhs1, h_rhs2] at h_add

/-- On the integrable domain, `Postulate 4_int` implies external additivity of `genGEntropy g`
(`lem:4int-4`). -/
theorem postulate4Int_imp_postulate4_on_integrable {g : ℝ → ℝ} (h4int : Postulate4Int.{u} g) :
    ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
      (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
      [NeZero μ₁] [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁]
      [NeZero μ₂] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂],
      μ₁ ≪ ν₁ → μ₂ ≪ ν₂ →
      Integrable (fun x ↦ g (normRnDeriv μ₁ ν₁ x)) μ₁ →
      Integrable (fun y ↦ g (normRnDeriv μ₂ ν₂ y)) μ₂ →
      Integrable (fun z ↦ g (normRnDeriv (μ₁.prod μ₂) (ν₁.prod ν₂) z)) (μ₁.prod μ₂) →
      genGEntropy g (μ₁.prod μ₂) (ν₁.prod ν₂) = genGEntropy g μ₁ ν₁ + genGEntropy g μ₂ ν₂ := by
  intro X Y _ _ μ₁ ν₁ μ₂ ν₂ _ _ _ _ _ _ h₁ h₂ hint₁ hint₂ hint₁₂
  exact genGEntropy_prod_of_postulate4Int h4int μ₁ ν₁ μ₂ ν₂ h₁ h₂ hint₁ hint₂ hint₁₂

/-- `Postulate 4_int` implies `Postulate 4` for `genGEntropy g` on `NaturalGHDomain g`
(`lem:4int-4`). -/
theorem postulate4Int_imp_postulate4Dom {g : ℝ → ℝ} (h4int : Postulate4Int.{u} g) :
    Postulate4Dom (genGEntropy.{u} g) (NaturalGHDomain.{u} g) := by
  rw [postulate4Dom_def]
  intro X Y _ _ μ₁ ν₁ μ₂ ν₂ _ _ _ _ _ _ _ _ h₁ h₂ hd₁ hd₂ hd₁₂
  have hneμ : NeZero (μ₁.prod μ₂) := pme_neZero_prod μ₁ μ₂
  exact genGEntropy_prod_of_postulate4Int h4int μ₁ ν₁ μ₂ ν₂ h₁ h₂
    ((naturalGHDomain_def g μ₁ ν₁).mp hd₁) ((naturalGHDomain_def g μ₂ ν₂).mp hd₂)
    ((naturalGHDomain_def g (μ₁.prod μ₂) (ν₁.prod ν₂)).mp hd₁₂)

/-! ### 6. Simple-Density Approximation -/

/-- Simple-density approximation (`L2060-2088`): for `μ` nonzero finite, measurable `r > 0`
`μ`-a.e., continuous strictly monotone `g` on `(0, ∞)` with `g ∘ r ∈ L¹(μ)`, there exist positive
simple functions `rₙ` bounded above and bounded away from zero such that `g ∘ rₙ → g ∘ r` in
`L¹(μ)` and `μ`-a.e. -/
theorem exists_simpleFunc_tendsto_l1 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [NeZero μ] [IsFiniteMeasure μ]
    {r : X → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ᵐ x ∂μ, 0 < r x)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (hgr_int : Integrable (fun x ↦ g (r x)) μ) :
    ∃ rₙ : ℕ → SimpleFunc X ℝ,
      (∀ n x, 0 < rₙ n x) ∧
      (∀ n, ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ x, rₙ n x ∈ Set.Icc a b) ∧
      Tendsto (fun n ↦ ∫ x, |g (rₙ n x) - g (r x)| ∂μ) atTop (𝓝 0) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ g (rₙ n x)) atTop (𝓝 (g (r x)))) := by
  have hne_X : Nonempty X := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    exact NeZero.ne μ (Measure.eq_zero_of_isEmpty μ)
  let r' : X → ℝ := fun x ↦ if 0 < r x then r x else 1
  have hr'_meas : Measurable r' :=
    Measurable.ite (measurableSet_lt measurable_const hr_meas) hr_meas measurable_const
  have hr'_pos : ∀ x, 0 < r' x := fun x ↦ by
    dsimp [r']; split_ifs with h
    · exact h
    · exact one_pos
  have hr'_ae : r' =ᵐ[μ] r := hr_pos.mono fun x hx ↦ by
    dsimp [r']; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
  let r'_sub : X → Set.Ioi (0 : ℝ) := fun x ↦ ⟨r' x, hr'_pos x⟩
  have hr'_sub_meas : Measurable r'_sub := hr'_meas.subtype_mk
  have hg_sub_cont : Continuous ((Set.Ioi (0 : ℝ)).domRestrict g) :=
    continuousOn_iff_continuous_domRestrict.mp hg_cont
  let Y : X → ℝ := fun x ↦ g (r' x)
  have hY_meas : Measurable Y := hg_sub_cont.measurable.comp hr'_sub_meas
  let s : Set ℝ := g '' Set.Ioi 0
  have hy₀ : g 1 ∈ s := ⟨1, one_pos, rfl⟩
  let Yₙ : ℕ → SimpleFunc X ℝ := SimpleFunc.approxOn Y hY_meas s (g 1) hy₀
  let rₙ : ℕ → SimpleFunc X ℝ := fun n ↦ (Yₙ n).map (Real.invOnSet g (Set.Ioi 0))
  have hrₙ_pos : ∀ n x, 0 < rₙ n x := fun n x ↦ by
    change Real.invOnSet g (Set.Ioi 0) (Yₙ n x) ∈ Set.Ioi 0
    exact Real.invOnSet_mem_of_mem_image (SimpleFunc.approxOn_mem hY_meas hy₀ n x)
  have hg_rn : ∀ n x, g (rₙ n x) = Yₙ n x := fun n x ↦
    Real.apply_invOnSet_of_mem_image (SimpleFunc.approxOn_mem hY_meas hy₀ n x)
  have h_pt : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g (rₙ n x)) atTop (𝓝 (g (r x))) := by
    filter_upwards [hr'_ae] with x hx
    have hY_mem : Y x ∈ closure s := subset_closure ⟨r' x, hr'_pos x, rfl⟩
    have ht := SimpleFunc.tendsto_approxOn hY_meas hy₀ hY_mem
    have h_lim : Y x = g (r x) := by dsimp [Y]; rw [hx]
    rw [h_lim] at ht
    simpa only [hg_rn] using ht
  have h_l1 : Tendsto (fun n ↦ ∫ x, |g (rₙ n x) - g (r x)| ∂μ) atTop (𝓝 0) := by
    let F : ℕ → X → ℝ := fun n x ↦ |g (rₙ n x) - g (r x)|
    let bound : X → ℝ := fun x ↦ |g 1| + |g (r x)|
    have hF_meas : ∀ n, AEStronglyMeasurable (F n) μ := fun n ↦ by
      have h1 : AEStronglyMeasurable (fun x ↦ g (rₙ n x)) μ := by
        simpa only [hg_rn] using (Yₙ n).aestronglyMeasurable
      exact continuous_abs.comp_aestronglyMeasurable (h1.sub hgr_int.aestronglyMeasurable)
    have h_bound_int : Integrable bound μ := (integrable_const |g 1|).add hgr_int.abs
    have h_bound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x := fun n ↦ by
      filter_upwards [hr'_ae] with x hx
      have h_ed := SimpleFunc.edist_approxOn_le hY_meas hy₀ x n
      rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg,
        Real.dist_eq, Real.dist_eq] at h_ed
      have hY_eq : Y x = g (r x) := by dsimp [Y]; rw [hx]
      have h_abs : |g (rₙ n x) - g (r x)| ≤ |g 1 - g (r x)| := by
        simpa only [hg_rn, hY_eq] using h_ed
      have h_tri : |g 1 - g (r x)| ≤ |g 1| + |g (r x)| := abs_sub _ _
      dsimp only [F, bound]
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact h_abs.trans h_tri
    have h_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (0 : ℝ)) :=
      h_pt.mono fun x hx ↦ by
        have ht : Tendsto (fun n ↦ |g (rₙ n x) - g (r x)|) atTop (𝓝 |g (r x) - g (r x)|) :=
          (hx.sub tendsto_const_nhds).abs
        simpa only [sub_self, abs_zero] using ht
    have h_dct := tendsto_integral_of_dominated_convergence bound hF_meas h_bound_int h_bound h_lim
    simpa only [integral_zero] using h_dct
  refine ⟨rₙ, hrₙ_pos, fun n ↦ ?_, h_l1, h_pt⟩
  have hne_Y : (Yₙ n).range.Nonempty := ⟨Yₙ n hne_X.some, SimpleFunc.mem_range_self _ _⟩
  let y_min : ℝ := (Yₙ n).range.min' hne_Y
  let y_max : ℝ := (Yₙ n).range.max' hne_Y
  have hy_mem : ∀ x, Yₙ n x ∈ s := fun x ↦ SimpleFunc.approxOn_mem hY_meas hy₀ n x
  have hy_min_mem : y_min ∈ s := by
    obtain ⟨x₀, hx₀⟩ := SimpleFunc.mem_range.mp ((Yₙ n).range.min'_mem hne_Y)
    dsimp only [y_min]
    rw [← hx₀]
    exact hy_mem x₀
  have hy_max_mem : y_max ∈ s := by
    obtain ⟨x₀, hx₀⟩ := SimpleFunc.mem_range.mp ((Yₙ n).range.max'_mem hne_Y)
    dsimp only [y_max]
    rw [← hx₀]
    exact hy_mem x₀
  have hy_le : y_min ≤ y_max := Finset.min'_le _ _ (Finset.max'_mem _ _)
  rcases hg_mono with h_mono | h_anti
  · have h_inv : MonotoneOn (Real.invOnSet g (Set.Ioi 0)) s :=
      (Real.strictMonoOn_invOnSet h_mono).monotoneOn
    refine ⟨Real.invOnSet g (Set.Ioi 0) y_min, Real.invOnSet g (Set.Ioi 0) y_max,
      Real.invOnSet_mem_of_mem_image hy_min_mem, h_inv hy_min_mem hy_max_mem hy_le, fun x ↦ ?_⟩
    exact ⟨h_inv hy_min_mem (hy_mem x) (Finset.min'_le _ _ (SimpleFunc.mem_range_self _ x)),
      h_inv (hy_mem x) hy_max_mem (Finset.le_max' _ _ (SimpleFunc.mem_range_self _ x))⟩
  · have h_inv : AntitoneOn (Real.invOnSet g (Set.Ioi 0)) s :=
      (Real.strictAntiOn_invOnSet h_anti).antitoneOn
    refine ⟨Real.invOnSet g (Set.Ioi 0) y_max, Real.invOnSet g (Set.Ioi 0) y_min,
      Real.invOnSet_mem_of_mem_image hy_max_mem, h_inv hy_min_mem hy_max_mem hy_le, fun x ↦ ?_⟩
    exact ⟨h_inv (hy_mem x) hy_max_mem (Finset.le_max' _ _ (SimpleFunc.mem_range_self _ x)),
      h_inv hy_min_mem (hy_mem x) (Finset.min'_le _ _ (SimpleFunc.mem_range_self _ x))⟩

end Papers.arxiv_2608_13917
