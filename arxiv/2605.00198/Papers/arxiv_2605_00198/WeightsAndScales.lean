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

public import Papers.arxiv_2605_00198.Defs
public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import Mathlib.Probability.CDF
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Probability.Distributions.Weibull.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Cdf
import TauCeti.Probability.Independence.InfinitePi

/-!
# Weight CDF, Quantile Scaling Sequences, Stable Subordinator Law, and Weibull Witness

This module develops the weight cumulative distribution function `G(u)` (`ProbabilityTheory.cdf`
of `weightMeasure gW`), its quantile inverse `H(y)` (`Measure.quantile` / `genInvCdf`), the
normalizing sequences `B(t)` and `A(t)`, the extended-real inverse weight expectation `E[1/W]`,
the `β`-stable subordinator law `U_β`, and an explicit Weibull-Gaussian intended-domain witness
via `TauCeti.Probability.weibullMeasure` for `arXiv:2605.00198` ("Fast Convergence for Weighted
Least Squares Estimates" by Andrey Sarantsev).

## Main declarations

- `Papers.arxiv_2605_00198.weightMeasure`, `Papers.arxiv_2605_00198.cdfW`,
  `Papers.arxiv_2605_00198.invCdfW`: canonical probability measure induced by `gW` on
  `(0, ∞)`, its `ProbabilityTheory.cdf`, and its `Measure.quantile` (= `genInvCdf`).
- `Papers.arxiv_2605_00198.scaleB`, `Papers.arxiv_2605_00198.truncIntegralW`,
  `Papers.arxiv_2605_00198.scaleA`: scaling functions `B(t) = 1 / H(1/t)` and
  `A(t) = t ∫_0^{B(t)} G(1/u) du`.
- `Papers.arxiv_2605_00198.expInvWENN`,
  `Papers.arxiv_2605_00198.expInvWENN_eq_lintegral_cdfW`: extended expectation `E[1/W]` and
  the layer-cake formula `eq:expectation`.
- `Papers.arxiv_2605_00198.stableSubLaw`,
  `Papers.arxiv_2605_00198.laplaceTransform_stableSubLaw`: stable subordinator `U_β` with
  Laplace transform `exp(-Γ(1 - β) λ^β)`, `E[U_β^{-1}] < ∞`, and `E[U_β] = ∞`.
- `Papers.arxiv_2605_00198.exists_weibull_iid_witness`: intended-domain Weibull-Gaussian
  i.i.d. witness built on `TauCeti.Probability.weibullMeasure` / `weibullPDFReal` for every
  `β > 0`.

## Source correspondence

Corresponds to `sts-review.tex` (`arXiv:2605.00198`), Section 3.4
(`G(u)`, `H(y)`, `B(t)`, `eq:expectation`, `eq:A-def`, Assumption 4 `\label{asmp:infty}`,
and `U_β`).

## Formalization Notes

None in the core definitions of this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_00198

/-! ### 1. Weight Measure, CDF `G(u)`, and Quantile Inverse `H(y)` -/

/-- Weight distribution on `ℝ` induced by a density `gW` supported on `(0, ∞)`. -/
noncomputable def weightMeasure (gW : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun w ↦ if 0 < w then ENNReal.ofReal (gW w) else 0)

/-- Definitional unfolding of `weightMeasure`. -/
lemma weightMeasure_def (gW : ℝ → ℝ) :
    weightMeasure gW = volume.withDensity (fun w ↦ if 0 < w then ENNReal.ofReal (gW w) else 0) :=
  by rfl

lemma nullSingletonClass_weightMeasure (gW : ℝ → ℝ) : NullSingletonClass (weightMeasure gW) := by
  refine ⟨fun x ↦ ?_⟩
  rw [weightMeasure_def, withDensity_apply _ (measurableSet_singleton x),
    setLIntegral_measure_zero _ _ (by simp)]

lemma weightMeasure_Iic_zero (gW : ℝ → ℝ) : weightMeasure gW (Iic 0) = 0 := by
  rw [weightMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun w hw ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hw)]
  simp

lemma isProbabilityMeasure_weightMeasure {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 ≤ gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1) :
    IsProbabilityMeasure (weightMeasure gW) := by
  refine ⟨?_⟩
  rw [weightMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have heq : (∫⁻ w, if 0 < w then ENNReal.ofReal (gW w) else 0) =
      ∫⁻ w in Ioi 0, ENNReal.ofReal (gW w) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    exact lintegral_congr fun w ↦ by by_cases hw : 0 < w <;> simp [hw]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw ↦ hgW w hw), h1, ENNReal.ofReal_one]

/-- Cumulative distribution function `G(u) = ProbabilityTheory.cdf (weightMeasure gW) u`. -/
noncomputable def cdfW (gW : ℝ → ℝ) (u : ℝ) : ℝ :=
  ProbabilityTheory.cdf (weightMeasure gW) u

/-- Bridge between `cdfW` and `ProbabilityTheory.cdf`. -/
lemma cdfW_eq_cdf (gW : ℝ → ℝ) (u : ℝ) :
    cdfW gW u = ProbabilityTheory.cdf (weightMeasure gW) u := by rfl

/-- `cdfW gW` satisfies `ProbabilityTheory.IsCdf`. -/
lemma isCdf_cdfW (gW : ℝ → ℝ) : ProbabilityTheory.IsCdf (cdfW gW) :=
  ProbabilityTheory.isCdf_cdf (weightMeasure gW)

/-- Nonnegativity of `cdfW`. -/
lemma cdfW_nonneg (gW : ℝ → ℝ) (u : ℝ) : 0 ≤ cdfW gW u :=
  ProbabilityTheory.cdf_nonneg (weightMeasure gW) u

/-- Upper bound `cdfW gW u ≤ 1`. -/
lemma cdfW_le_one (gW : ℝ → ℝ) (u : ℝ) : cdfW gW u ≤ 1 :=
  ProbabilityTheory.cdf_le_one (weightMeasure gW) u

/-- Monotonicity of `cdfW`. -/
lemma cdfW_mono (gW : ℝ → ℝ) : Monotone (cdfW gW) :=
  ProbabilityTheory.monotone_cdf (weightMeasure gW)

/-- Limit `cdfW gW u → 1` as `u → ∞`. -/
lemma tendsto_cdfW_atTop (gW : ℝ → ℝ) : Tendsto (cdfW gW) atTop (𝓝 1) :=
  ProbabilityTheory.tendsto_cdf_atTop (weightMeasure gW)

/-- Measurability of `cdfW gW`. -/
lemma measurable_cdfW (gW : ℝ → ℝ) : Measurable (cdfW gW) :=
  (cdfW_mono gW).measurable

/-- Continuity of `cdfW gW` via `TauCeti.Probability.continuous_cdf_of_noAtoms`. -/
lemma continuous_cdfW {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 ≤ gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1) :
    Continuous (cdfW gW) := by
  have : IsProbabilityMeasure (weightMeasure gW) := isProbabilityMeasure_weightMeasure hgW hint h1
  have : NullSingletonClass (weightMeasure gW) := nullSingletonClass_weightMeasure gW
  exact Measure.continuous_cdf_of_noAtoms (weightMeasure gW)

/-- `cdfW gW u = 0` for `u ≤ 0`. -/
lemma cdfW_of_nonpos {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 ≤ gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1)
    {u : ℝ} (hu : u ≤ 0) : cdfW gW u = 0 := by
  have : IsProbabilityMeasure (weightMeasure gW) := isProbabilityMeasure_weightMeasure hgW hint h1
  have hIio : weightMeasure gW (Iio 0) = 0 :=
    le_antisymm ((measure_mono Iio_subset_Iic_self).trans_eq (weightMeasure_Iic_zero gW)) zero_le
  rcases eq_or_lt_of_le hu with rfl | hlt
  · have : NullSingletonClass (weightMeasure gW) := nullSingletonClass_weightMeasure gW
    exact Measure.cdf_eq_zero_of_measure_Iio_eq_zero (weightMeasure gW) hIio
  · exact Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero (weightMeasure gW) hIio hlt

lemma cdfW_zero {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 ≤ gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1) :
    cdfW gW 0 = 0 :=
  cdfW_of_nonpos hgW hint h1 le_rfl

/-- Integral representation `cdfW gW u = ∫ w in Ioc 0 u, gW w`. -/
lemma cdfW_eq_setIntegral {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 ≤ gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1) (u : ℝ) :
    cdfW gW u = ∫ w in Ioc 0 u, gW w := by
  have : IsProbabilityMeasure (weightMeasure gW) := isProbabilityMeasure_weightMeasure hgW hint h1
  rw [cdfW_eq_cdf, ProbabilityTheory.cdf_eq_real, Measure.real, weightMeasure_def,
    withDensity_apply _ measurableSet_Iic]
  have hIic : (∫⁻ w in Iic u, if 0 < w then ENNReal.ofReal (gW w) else 0) =
      ∫⁻ w in Ioc 0 u, ENNReal.ofReal (gW w) := by
    rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun w ↦ ?_
    by_cases hw0 : 0 < w <;> by_cases hwu : w ≤ u <;> simp [hw0, hwu, Ioc, Iic]
  rw [hIic, ← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioc_subset_Ioi_self)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw ↦ hgW w hw.1),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun w hw ↦ hgW w hw.1)]

/-- On `[0, ∞)`, `cdfW gW u` coincides with the interval integral `∫_0^u gW(w) dw`. -/
lemma cdfW_eq_intervalIntegral {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 ≤ gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1)
    {u : ℝ} (hu : 0 ≤ u) : cdfW gW u = ∫ w in (0 : ℝ)..u, gW w := by
  rw [cdfW_eq_setIntegral hgW hint h1, intervalIntegral.integral_of_le hu]

/-- Strict monotonicity of `cdfW gW` on `[0, ∞)` when `gW > 0` on `(0, ∞)`. -/
lemma cdfW_strictMonoOn {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1) :
    StrictMonoOn (cdfW gW) (Ici 0) := by
  have : IsProbabilityMeasure (weightMeasure gW) :=
    isProbabilityMeasure_weightMeasure (fun w hw ↦ (hgW w hw).le) hint h1
  intro u hu v _ huv
  rw [cdfW_eq_cdf, cdfW_eq_cdf, ← Measure.measure_Ioc_pos_iff_cdf_lt]
  have hsub : Ioc u v ⊆ Ioi 0 := fun _ hw ↦ lt_of_le_of_lt hu hw.1
  have hpos : 0 < ∫ w in Ioc u v, gW w := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw ↦ (hgW w (hsub hw)).le)
      (hint.mono_set hsub)]
    refine lt_of_lt_of_le (by rw [Real.volume_Ioc, ENNReal.ofReal_pos]; exact sub_pos.mpr huv)
      (measure_mono fun w hw ↦ ⟨(hgW w (hsub hw)).ne', hw⟩)
  rw [weightMeasure_def, withDensity_apply _ measurableSet_Ioc]
  have hcongr : (∫⁻ w in Ioc u v, if 0 < w then ENNReal.ofReal (gW w) else 0) =
      ∫⁻ w in Ioc u v, ENNReal.ofReal (gW w) :=
    setLIntegral_congr_fun measurableSet_Ioc fun w hw ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (hsub hw) h
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hint.mono_set hsub)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw ↦ (hgW w (hsub hw)).le),
    ENNReal.ofReal_pos]
  exact hpos

/-- Strict bound `cdfW gW u < 1` when `gW > 0` on `(0, ∞)` and `∫_{(0, ∞)} gW = 1`. -/
lemma cdfW_lt_one {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1) (u : ℝ) :
    cdfW gW u < 1 :=
  Measure.cdf_lt_one_of_strictMonoOn_Ici (weightMeasure gW) (cdfW_strictMonoOn hgW hint h1) u

/-- `cdfW gW u = P.real {ω | W ω ≤ u}` for all `u` under `HasLaw W (weightMeasure gW) P`. -/
lemma cdfW_eq_measureReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} {gW : ℝ → ℝ}
    (hW : HasLaw W (weightMeasure gW) P) (u : ℝ) :
    cdfW gW u = P.real {ω | W ω ≤ u} := by
  have : IsProbabilityMeasure (weightMeasure gW) :=
    hW.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr inferInstance
  rw [cdfW_eq_cdf, ProbabilityTheory.cdf_eq_real, ← hW.map_eq,
    MeasureTheory.map_measureReal_apply_of_aemeasurable hW.aemeasurable measurableSet_Iic]
  rfl

/-- Tail formula `cdfW gW u⁻¹ = P.real {ω | u ≤ (W ω)⁻¹}` for `u > 0` and `W > 0`. -/
lemma cdfW_inv_eq_measureReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} {gW : ℝ → ℝ} (hpos : ∀ ω, 0 < W ω)
    (hW : HasLaw W (weightMeasure gW) P) {u : ℝ} (hu : 0 < u) :
    cdfW gW u⁻¹ = P.real {ω | u ≤ (W ω)⁻¹} := by
  rw [cdfW_eq_measureReal hW u⁻¹]
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  exact ⟨fun h ↦ (le_inv_comm₀ (hpos ω) hu).mp h, fun h ↦ (le_inv_comm₀ hu (hpos ω)).mp h⟩

/-- Atomless tail formula `cdfW gW u⁻¹ = P.real {ω | u < (W ω)⁻¹}` for `u > 0` and `W > 0`. -/
lemma cdfW_inv_eq_measureReal_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} {gW : ℝ → ℝ} (hpos : ∀ ω, 0 < W ω)
    (hW : HasLaw W (weightMeasure gW) P) {u : ℝ} (hu : 0 < u) :
    cdfW gW u⁻¹ = P.real {ω | u < (W ω)⁻¹} := by
  have h0 : P {ω | W ω = u⁻¹} = 0 := by
    have hm : MeasurableSet ({u⁻¹} : Set ℝ) := measurableSet_singleton _
    have hP : P {ω | W ω = u⁻¹} = weightMeasure gW {u⁻¹} := by
      rw [← hW.map_eq, Measure.map_apply_of_aemeasurable hW.aemeasurable hm]; rfl
    rw [hP]
    exact (nullSingletonClass_weightMeasure gW).measure_singleton _
  have hsub : {ω | u < (W ω)⁻¹} ⊆ {ω | u ≤ (W ω)⁻¹} := fun ω h ↦ by
    simp only [mem_ofPred_eq] at h ⊢
    exact h.le
  have hcov : {ω | u ≤ (W ω)⁻¹} ⊆ {ω | u < (W ω)⁻¹} ∪ {ω | W ω = u⁻¹} := fun ω hle ↦ by
    simp only [mem_ofPred_eq, mem_union] at hle ⊢
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (by rw [heq, inv_inv])
  have heq_set : P {ω | u < (W ω)⁻¹} = P {ω | u ≤ (W ω)⁻¹} :=
    le_antisymm (measure_mono hsub)
      ((measure_mono hcov).trans ((measure_union_le _ _).trans (by rw [h0, add_zero])))
  rw [cdfW_inv_eq_measureReal hpos hW hu, Measure.real_def, Measure.real_def, heq_set]

/-- Derivative `deriv (cdfW gW) u = gW u` at `u > 0` when `gW` is continuous on `(0, ∞)`. -/
lemma hasDerivAt_cdfW {gW : ℝ → ℝ} (hcont : ContinuousOn gW (Ioi 0))
    (hgW : ∀ w > 0, 0 ≤ gW w) (hint : IntegrableOn gW (Ioi 0) volume)
    (h1 : ∫ w in Ioi 0, gW w = 1) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (cdfW gW) (gW u) u := by
  have hev : (fun v ↦ (∫ w in (u / 2)..v, gW w) + cdfW gW (u / 2)) =ᶠ[𝓝 u] cdfW gW := by
    filter_upwards [eventually_gt_nhds (half_lt_self hu)] with v hv
    have hu2 : 0 ≤ u / 2 := (half_pos hu).le
    have hdisj : Disjoint (Ioc 0 (u / 2)) (Ioc (u / 2) v) :=
      disjoint_left.mpr fun _ h1' h2' ↦ not_le_of_gt h2'.1 h1'.2
    have hsplit : Ioc 0 v = Ioc 0 (u / 2) ∪ Ioc (u / 2) v := (Ioc_union_Ioc_eq_Ioc hu2 hv.le).symm
    rw [cdfW_eq_setIntegral hgW hint h1 v, hsplit, setIntegral_union hdisj measurableSet_Ioc
      (hint.mono_set Ioc_subset_Ioi_self)
      (hint.mono_set fun _ hw ↦ lt_of_le_of_lt hu2 hw.1),
      intervalIntegral.integral_of_le hv.le, add_comm, cdfW_eq_setIntegral hgW hint h1]
  have hf_int : IntervalIntegrable gW volume (u / 2) u := by
    refine ContinuousOn.intervalIntegrable (hcont.mono fun w hw ↦ ?_)
    rw [Set.uIcc_of_le (by linarith)] at hw
    exact lt_of_lt_of_le (half_pos hu) hw.1
  have hmeas : StronglyMeasurableAtFilter gW (𝓝 u) :=
    ⟨Ioi 0, isOpen_Ioi.mem_nhds hu, hcont.aestronglyMeasurable measurableSet_Ioi⟩
  have hcontAt : ContinuousAt gW u := hcont.continuousAt (isOpen_Ioi.mem_nhds hu)
  exact ((intervalIntegral.integral_hasDerivAt_right hf_int hmeas hcontAt).add_const
    (cdfW gW (u / 2))).congr_of_eventuallyEq hev.symm

/-- Inverse CDF `H(y) = (weightMeasure gW).quantile y` (= `genInvCdf (cdfW gW) y`). -/
noncomputable def invCdfW (gW : ℝ → ℝ) (y : ℝ) : ℝ :=
  (weightMeasure gW).quantile y

/-- Bridge between `invCdfW` and `MeasureTheory.Measure.quantile`. -/
lemma invCdfW_eq_quantile (gW : ℝ → ℝ) (y : ℝ) :
    invCdfW gW y = (weightMeasure gW).quantile y := by rfl

/-- Bridge between `invCdfW` and `ProbabilityTheory.genInvCdf`. -/
lemma invCdfW_eq_genInvCdf (gW : ℝ → ℝ) (y : ℝ) :
    invCdfW gW y = ProbabilityTheory.genInvCdf (cdfW gW) y :=
  (ProbabilityTheory.genInvCdf_cdf (weightMeasure gW) y).symm

@[simp]
lemma invCdfW_zero (gW : ℝ → ℝ) : invCdfW gW 0 = 0 :=
  Measure.quantile_of_nonpos (weightMeasure gW) le_rfl

lemma invCdfW_nonneg {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 ≤ gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1) (y : ℝ) :
    0 ≤ invCdfW gW y := by
  have : IsProbabilityMeasure (weightMeasure gW) := isProbabilityMeasure_weightMeasure hgW hint h1
  rcases le_or_gt y 0 with hy0 | hy0
  · rw [invCdfW_eq_quantile, Measure.quantile_of_nonpos _ hy0]
  · rcases lt_trichotomy y 1 with hy1 | rfl | hy1
    · have hae : ∀ᵐ w ∂(weightMeasure gW), w ∈ Ici (0 : ℝ) := by
        rw [ae_iff]
        refine measure_mono_null (fun w hw ↦ ?_) (weightMeasure_Iic_zero gW)
        simp only [mem_ofPred_eq, mem_Ici, not_le] at hw
        exact hw.le
      exact ordConnected_Ici.quantile_mem hae hy0 hy1
    · rw [invCdfW_eq_quantile, Measure.quantile_def]
      refine Real.sInf_nonneg fun x hx ↦ by_contra fun hneg ↦ ?_
      have h0 : cdf (weightMeasure gW) x = 0 := by
        rw [← cdfW_eq_cdf]
        exact cdfW_of_nonpos hgW hint h1 (not_le.mp hneg).le
      simp only [mem_ofPred_eq] at hx
      linarith
    · rw [invCdfW_eq_quantile, Measure.quantile_of_one_lt _ hy1]

/-- Left inverse property `H(G(u)) = u` for `u ≥ 0`. -/
lemma invCdfW_cdfW {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1)
    {u : ℝ} (hu : 0 ≤ u) : invCdfW gW (cdfW gW u) = u := by
  have hgW0 : ∀ w > 0, 0 ≤ gW w := fun w hw ↦ (hgW w hw).le
  rcases eq_or_lt_of_le hu with rfl | hupos
  · rw [cdfW_zero hgW0 hint h1, invCdfW_zero]
  · have hpos : 0 < cdfW gW u := by
      simpa [cdfW_zero hgW0 hint h1] using cdfW_strictMonoOn hgW hint h1 le_rfl hu hupos
    have hlt1 : cdfW gW u < 1 := cdfW_lt_one hgW hint h1 u
    have hmono : StrictMonoOn (cdf (weightMeasure gW)) (cdf (weightMeasure gW) ⁻¹' Ioo 0 1) := by
      refine (cdfW_strictMonoOn hgW hint h1).mono fun x hx ↦ ?_
      by_contra hneg
      have h0 := cdfW_of_nonpos hgW0 hint h1 (not_le.mp hneg).le
      rw [cdfW_eq_cdf] at h0
      linarith [hx.1]
    exact Measure.quantile_cdf (weightMeasure gW) hmono ⟨hpos, hlt1⟩

/-- Right inverse property `G(H(y)) = y` for `y ∈ [0, 1)`. -/
lemma cdfW_invCdfW {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) : cdfW gW (invCdfW gW y) = y := by
  have hgW0 : ∀ w > 0, 0 ≤ gW w := fun w hw ↦ (hgW w hw).le
  rcases eq_or_lt_of_le hy0 with rfl | hypos
  · rw [invCdfW_zero, cdfW_zero hgW0 hint h1]
  · have : IsProbabilityMeasure (weightMeasure gW) :=
      isProbabilityMeasure_weightMeasure hgW0 hint h1
    have : NullSingletonClass (weightMeasure gW) := nullSingletonClass_weightMeasure gW
    exact Measure.cdf_quantile_of_noAtoms (weightMeasure gW) hypos hy1

/-- Strict positivity `0 < H(y)` for `y ∈ (0, 1)`. -/
lemma invCdfW_pos {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) : 0 < invCdfW gW y := by
  have hgW0 : ∀ w > 0, 0 ≤ gW w := fun w hw ↦ (hgW w hw).le
  have : IsProbabilityMeasure (weightMeasure gW) := isProbabilityMeasure_weightMeasure hgW0 hint h1
  have hae : ∀ᵐ w ∂(weightMeasure gW), w ∈ Ioi (0 : ℝ) := by
    rw [ae_iff]
    refine measure_mono_null (fun w hw ↦ ?_) (weightMeasure_Iic_zero gW)
    simp only [mem_ofPred_eq, mem_Ioi, not_lt] at hw
    exact hw
  exact ordConnected_Ioi.quantile_mem hae hy0 hy1

/-- Strict monotonicity of `invCdfW gW` on `[0, 1)`. -/
lemma strictMonoOn_invCdfW {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1) :
    StrictMonoOn (invCdfW gW) (Ico 0 1) := by
  have hgW0 : ∀ w > 0, 0 ≤ gW w := fun w hw ↦ (hgW w hw).le
  have : IsProbabilityMeasure (weightMeasure gW) := isProbabilityMeasure_weightMeasure hgW0 hint h1
  have : NullSingletonClass (weightMeasure gW) := nullSingletonClass_weightMeasure gW
  have hIoo := Measure.strictMonoOn_quantile_of_noAtoms (weightMeasure gW)
  intro y₁ hy₁ y₂ hy₂ hy12
  rcases eq_or_lt_of_le hy₁.1 with rfl | hy₁_pos
  · rw [invCdfW_zero]
    exact invCdfW_pos hgW hint h1 hy12 hy₂.2
  · exact hIoo ⟨hy₁_pos, hy₁.2⟩ ⟨hy₁_pos.trans hy12, hy₂.2⟩ hy12

/-- Continuity of `invCdfW gW` on `(0, 1)`. -/
lemma continuousOn_invCdfW {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1) :
    ContinuousOn (invCdfW gW) (Ioo 0 1) := by
  have hgW0 : ∀ w > 0, 0 ≤ gW w := fun w hw ↦ (hgW w hw).le
  have hmono : StrictMonoOn (cdf (weightMeasure gW)) (cdf (weightMeasure gW) ⁻¹' Ioo 0 1) := by
    refine (cdfW_strictMonoOn hgW hint h1).mono fun x hx ↦ ?_
    by_contra hneg
    have h0 := cdfW_of_nonpos hgW0 hint h1 (not_le.mp hneg).le
    rw [cdfW_eq_cdf] at h0
    linarith [hx.1]
  exact Measure.continuousOn_quantile (weightMeasure gW) hmono

/-- `invCdfW gW y → 0` in `𝓝[>] 0` as `y → 0⁺`. -/
lemma tendsto_invCdfW_nhdsGT_zero {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1) :
    Tendsto (invCdfW gW) (𝓝[>] 0) (𝓝[>] 0) := by
  have hgW0 : ∀ w > 0, 0 ≤ gW w := fun w hw ↦ (hgW w hw).le
  have : IsProbabilityMeasure (weightMeasure gW) := isProbabilityMeasure_weightMeasure hgW0 hint h1
  have hbound : ∀ᵐ x ∂(weightMeasure gW), (0 : ℝ) ≤ x := by
    rw [ae_iff]
    refine measure_mono_null (fun w hw ↦ ?_) (weightMeasure_Iic_zero gW)
    exact (not_le.mp hw).le
  have hpos : ∀ x : ℝ, 0 < x → 0 < cdf (weightMeasure gW) x := fun x hx ↦ by
    rw [← cdfW_eq_cdf, ← cdfW_zero hgW0 hint h1]
    exact cdfW_strictMonoOn hgW hint h1 le_rfl hx.le hx
  have hlim := EReal.tendsto_coe.mp
    (Measure.tendsto_quantile_nhdsGT_zero_of_ae_le_of_cdf_pos (weightMeasure gW) hbound hpos)
  rw [tendsto_nhdsWithin_iff]
  refine ⟨hlim, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
  exact invCdfW_pos hgW hint h1 hy.1 hy.2

/-- `invCdfW gW y → ∞` as `y → 1⁻`. -/
lemma tendsto_invCdfW_nhdsLT_one {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1) :
    Tendsto (invCdfW gW) (𝓝[<] 1) atTop :=
  EReal.tendsto_coe_nhds_top_iff.mp
    (Measure.tendsto_quantile_nhdsLT_one_of_cdf_lt_one (weightMeasure gW)
      fun x ↦ cdfW_lt_one hgW hint h1 x)

/-! ### 2. Scaling Functions `B(t)`, `K(t)`, `A(t)`, and Extended Expectation `E[1/W]` -/

/-- Quantile scaling sequence `B(t) = 1 / H(1/t)` (`Section 3.4`). -/
noncomputable def scaleB (gW : ℝ → ℝ) (t : ℝ) : ℝ :=
  (invCdfW gW t⁻¹)⁻¹

/-- Definitional unfolding of `scaleB`. -/
lemma scaleB_def (gW : ℝ → ℝ) (t : ℝ) : scaleB gW t = (invCdfW gW t⁻¹)⁻¹ := by rfl

lemma scaleB_nonneg {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 ≤ gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1) (t : ℝ) :
    0 ≤ scaleB gW t := by
  rw [scaleB_def]
  exact inv_nonneg.mpr (invCdfW_nonneg hgW hint h1 t⁻¹)

lemma scaleB_pos {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1)
    {t : ℝ} (ht : 1 < t) : 0 < scaleB gW t := by
  rw [scaleB_def, inv_pos]
  exact invCdfW_pos hgW hint h1 (inv_pos.mpr (zero_lt_one.trans ht)) (inv_lt_one_of_one_lt₀ ht)

lemma cdfW_inv_scaleB {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1)
    {t : ℝ} (ht : 1 < t) : cdfW gW (scaleB gW t)⁻¹ = t⁻¹ := by
  rw [scaleB_def, inv_inv]
  exact cdfW_invCdfW hgW hint h1 (inv_pos.mpr (zero_lt_one.trans ht)).le
    (inv_lt_one_of_one_lt₀ ht)

lemma strictMonoOn_scaleB {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1) :
    StrictMonoOn (scaleB gW) (Ioi 1) := by
  intro t₁ ht₁ t₂ ht₂ ht12
  rw [scaleB_def, scaleB_def]
  have hp1 : 0 < t₁ := zero_lt_one.trans ht₁
  have hp2 : 0 < t₂ := zero_lt_one.trans ht₂
  have hinv_lt : t₂⁻¹ < t₁⁻¹ := (inv_lt_inv₀ hp2 hp1).mpr ht12
  have hH_lt : invCdfW gW t₂⁻¹ < invCdfW gW t₁⁻¹ :=
    strictMonoOn_invCdfW hgW hint h1 ⟨(inv_pos.mpr hp2).le, inv_lt_one_of_one_lt₀ ht₂⟩
      ⟨(inv_pos.mpr hp1).le, inv_lt_one_of_one_lt₀ ht₁⟩ hinv_lt
  exact (inv_lt_inv₀ (invCdfW_pos hgW hint h1 (inv_pos.mpr hp1) (inv_lt_one_of_one_lt₀ ht₁))
    (invCdfW_pos hgW hint h1 (inv_pos.mpr hp2) (inv_lt_one_of_one_lt₀ ht₂))).mpr hH_lt

lemma scaleB_of_le_one {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1)
    {t : ℝ} (ht : t ≤ 1) : scaleB gW t = 0 := by
  rw [scaleB_def, invCdfW_eq_quantile]
  by_cases ht0 : t ≤ 0
  · rw [Measure.quantile_of_nonpos _ (inv_nonpos.mpr ht0), inv_zero]
  · have htpos : 0 < t := lt_of_not_ge ht0
    have h1le : 1 ≤ t⁻¹ := (one_le_inv₀ htpos).mpr ht
    have hempty : {u : ℝ | t⁻¹ ≤ cdf (weightMeasure gW) u} = ∅ := by
      ext u
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (cdfW_lt_one hgW hint h1 u) h1le
    rw [Measure.quantile_def, hempty, Real.sInf_empty, inv_zero]

lemma continuousOn_scaleB {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1) :
    ContinuousOn (scaleB gW) (Ioi 1) := by
  have heq : EqOn (scaleB gW) (fun t ↦ (invCdfW gW t⁻¹)⁻¹) (Ioi 1) :=
    fun t _ ↦ scaleB_def gW t
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.inv₀ ?_ fun t ht ↦ ?_
  · refine (continuousOn_invCdfW hgW hint h1).comp (continuousOn_inv₀.mono fun t ht ↦ ?_)
      fun t ht ↦ ?_
    · exact (zero_lt_one.trans (mem_Ioi.mp ht)).ne'
    · have ht1 : 1 < t := mem_Ioi.mp ht
      exact ⟨inv_pos.mpr (zero_lt_one.trans ht1), inv_lt_one_of_one_lt₀ ht1⟩
  · have ht1 : 1 < t := mem_Ioi.mp ht
    exact (invCdfW_pos hgW hint h1 (inv_pos.mpr (zero_lt_one.trans ht1))
      (inv_lt_one_of_one_lt₀ ht1)).ne'

lemma measurable_scaleB {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1) :
    Measurable (scaleB gW) := by
  have heq : scaleB gW = (Ioi 1).piecewise (scaleB gW) 0 := by
    ext t
    by_cases ht : 1 < t
    · simp [Set.piecewise, ht]
    · simp [Set.piecewise, ht, scaleB_of_le_one hgW hint h1 (not_lt.mp ht)]
  rw [heq]
  exact (continuousOn_scaleB hgW hint h1).measurable_piecewise continuousOn_const measurableSet_Ioi

lemma tendsto_scaleB_atTop {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1) :
    Tendsto (scaleB gW) atTop atTop := by
  have heq : scaleB gW = fun t ↦ (invCdfW gW t⁻¹)⁻¹ := funext (scaleB_def gW)
  rw [heq]
  refine tendsto_inv_nhdsGT_zero.comp ?_
  exact (tendsto_invCdfW_nhdsGT_zero hgW hint h1).comp tendsto_inv_atTop_nhdsGT_zero

lemma tendsto_scaleB_nhdsGT_one {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1) :
    Tendsto (scaleB gW) (𝓝[>] 1) (𝓝 0) := by
  have heq : scaleB gW = fun t ↦ (invCdfW gW t⁻¹)⁻¹ := funext (scaleB_def gW)
  rw [heq]
  refine tendsto_inv_atTop_zero.comp ?_
  refine (tendsto_invCdfW_nhdsLT_one hgW hint h1).comp ?_
  rw [tendsto_nhdsWithin_iff]
  refine ⟨(tendsto_inv₀ one_ne_zero).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact inv_lt_one_of_one_lt₀ ht

/-- Truncated tail integral `K(t) = ∫_0^t G(1/u) du`. -/
noncomputable def truncIntegralW (gW : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Ioc 0 t, cdfW gW u⁻¹

/-- Definitional unfolding of `truncIntegralW`. -/
lemma truncIntegralW_def (gW : ℝ → ℝ) (t : ℝ) :
    truncIntegralW gW t = ∫ u in Ioc 0 t, cdfW gW u⁻¹ := by rfl

@[simp]
lemma truncIntegralW_of_nonpos (gW : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) : truncIntegralW gW t = 0 := by
  rw [truncIntegralW_def, Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty]

lemma truncIntegralW_nonneg (gW : ℝ → ℝ) (t : ℝ) :
    0 ≤ truncIntegralW gW t := by
  rw [truncIntegralW_def]
  exact setIntegral_nonneg measurableSet_Ioc fun u _ ↦ cdfW_nonneg gW u⁻¹

lemma integrableOn_cdfW_inv_Ioc (gW : ℝ → ℝ) (t : ℝ) :
    IntegrableOn (fun u ↦ cdfW gW u⁻¹) (Ioc 0 t) volume := by
  refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
    ((measurable_cdfW gW).comp measurable_inv).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (cdfW_nonneg gW u⁻¹)]
  exact cdfW_le_one gW u⁻¹

lemma truncIntegralW_pos {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1)
    {t : ℝ} (ht : 0 < t) : 0 < truncIntegralW gW t := by
  have hgW0 : ∀ w > 0, 0 ≤ gW w := fun w hw ↦ (hgW w hw).le
  rw [truncIntegralW_def, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun u ↦ cdfW_nonneg gW u⁻¹) (integrableOn_cdfW_inv_Ioc gW t)]
  have hsub : Ioc 0 t ⊆ Function.support (fun u ↦ cdfW gW u⁻¹) ∩ Ioc 0 t := fun u hu ↦ by
    refine ⟨ne_of_gt ?_, hu⟩
    have hlt := cdfW_strictMonoOn hgW hint h1 le_rfl (inv_pos.mpr hu.1).le (inv_pos.mpr hu.1)
    rwa [cdfW_zero hgW0 hint h1] at hlt
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioc, ENNReal.ofReal_pos]
  linarith

lemma mono_truncIntegralW (gW : ℝ → ℝ) : Monotone (truncIntegralW gW) := by
  intro s t hst
  rw [truncIntegralW_def, truncIntegralW_def]
  exact setIntegral_mono_set (integrableOn_cdfW_inv_Ioc gW t)
    (ae_of_all _ fun u ↦ cdfW_nonneg gW u⁻¹)
    (Eventually.of_forall fun _ h ↦ Ioc_subset_Ioc_right hst h)

lemma truncIntegralW_eq_expectation_min {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} {gW : ℝ → ℝ} (hpos : ∀ ω, 0 < W ω)
    (hmW : Measurable W) (hW : HasLaw W (weightMeasure gW) P) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, min (W ω)⁻¹ t ∂P = truncIntegralW gW t := by
  let f : Ω → ℝ := fun ω ↦ min (W ω)⁻¹ t
  have hf_int : Integrable f P := by
    refine Integrable.of_bound (hmW.inv.min measurable_const).aestronglyMeasurable t ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (le_min (inv_pos.mpr (hpos ω)).le ht)]
    exact min_le_right _ _
  have hf_nn : 0 ≤ᵐ[P] f := ae_of_all _ fun ω ↦ le_min (inv_pos.mpr (hpos ω)).le ht
  have hf_bdd : f ≤ᵐ[P] fun _ ↦ t := ae_of_all _ fun ω ↦ min_le_right _ _
  rw [hf_int.integral_eq_integral_Ioc_meas_le hf_nn hf_bdd, truncIntegralW_def]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  have hset : {a | u ≤ f a} = {ω | u ≤ (W ω)⁻¹} := by
    ext ω
    simp [f, hu.2]
  rw [hset, ← cdfW_inv_eq_measureReal hpos hW hu.1]

/-- Normalizing scale `A(t) = t * ∫_0^{B(t)} G(1/u) du` (`eq:A-def`). -/
noncomputable def scaleA (gW : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * truncIntegralW gW (scaleB gW t)

/-- Definitional unfolding of `scaleA`. -/
lemma scaleA_def (gW : ℝ → ℝ) (t : ℝ) :
    scaleA gW t = t * truncIntegralW gW (scaleB gW t) := by rfl

lemma scaleA_nonneg (gW : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ scaleA gW t := by
  rw [scaleA_def]
  exact mul_nonneg ht (truncIntegralW_nonneg gW _)

lemma scaleA_pos {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1)
    {t : ℝ} (ht : 1 < t) : 0 < scaleA gW t := by
  rw [scaleA_def]
  exact mul_pos (zero_lt_one.trans ht) (truncIntegralW_pos hgW hint h1 (scaleB_pos hgW hint h1 ht))

lemma monoOn_scaleA {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1) :
    MonotoneOn (scaleA gW) (Ioi 1) := by
  intro t₁ ht₁ t₂ ht₂ ht12
  rw [scaleA_def, scaleA_def]
  refine mul_le_mul ht12
    (mono_truncIntegralW gW ((strictMonoOn_scaleB hgW hint h1).monotoneOn ht₁ ht₂ ht12))
    (truncIntegralW_nonneg gW _) (zero_lt_one.trans ht₂).le

lemma tendsto_scaleA_atTop {gW : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hint : IntegrableOn gW (Ioi 0) volume) (h1 : ∫ w in Ioi 0, gW w = 1) :
    Tendsto (scaleA gW) atTop atTop := by
  have h2pos : 0 < truncIntegralW gW (scaleB gW 2) :=
    truncIntegralW_pos hgW hint h1 (scaleB_pos hgW hint h1 (by norm_num))
  have hge : ∀ᶠ t in atTop, t * truncIntegralW gW (scaleB gW 2) ≤ scaleA gW t := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    have hK : truncIntegralW gW (scaleB gW 2) ≤ truncIntegralW gW (scaleB gW t) :=
      mono_truncIntegralW gW ((strictMonoOn_scaleB hgW hint h1).monotoneOn
        (mem_Ioi.mpr (by norm_num)) (mem_Ioi.mpr (by linarith)) ht)
    rw [scaleA_def]
    exact mul_le_mul_of_nonneg_left hK (by linarith)
  exact tendsto_atTop_mono' atTop hge (tendsto_id.atTop_mul_const h2pos)

/-- Extended-real inverse expectation `E[1/W] = ∫⁻ ω, ENNReal.ofReal (W ω)⁻¹ ∂P` (`asmp:infty`). -/
noncomputable def expInvWENN {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (W ω)⁻¹ ∂P

/-- Definitional unfolding of `expInvWENN`. -/
lemma expInvWENN_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Ω → ℝ) :
    expInvWENN P W = ∫⁻ ω, ENNReal.ofReal (W ω)⁻¹ ∂P := by rfl

/-- Equation `(6)` (`eq:expectation`): `E[1/W] = ∫_0^∞ G(1/u) du` in `[0, ∞]`. -/
theorem expInvWENN_eq_lintegral_cdfW {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} {gW : ℝ → ℝ}
    (hpos : ∀ ω, 0 < W ω) (hmW : Measurable W) (hW : HasLaw W (weightMeasure gW) P) :
    expInvWENN P W = ∫⁻ u in Ioi 0, ENNReal.ofReal (cdfW gW u⁻¹) := by
  rw [expInvWENN_def, lintegral_eq_lintegral_meas_le P
    (ae_of_all _ fun ω ↦ (inv_pos.mpr (hpos ω)).le) hmW.inv.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [cdfW_inv_eq_measureReal hpos hW hu, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma integrable_inv_W_iff_expInvWENN_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} (hpos : ∀ ω, 0 < W ω) (hmW : Measurable W) :
    Integrable (fun ω ↦ (W ω)⁻¹) P ↔ expInvWENN P W ≠ ⊤ := by
  have heq : ∫⁻ ω, ‖(W ω)⁻¹‖ₑ ∂P = expInvWENN P W := by
    rw [expInvWENN_def]
    refine lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (inv_pos.mpr (hpos ω)).le
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hmW.inv.aestronglyMeasurable, ?_⟩⟩
  · rw [← heq]
    exact h.hasFiniteIntegral.ne
  · rw [HasFiniteIntegral, heq]
    exact lt_top_iff_ne_top.mpr h

lemma integrable_inv_W_iff_integrableOn_cdfW_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} {gW : ℝ → ℝ}
    (hpos : ∀ ω, 0 < W ω) (hmW : Measurable W) (hW : HasLaw W (weightMeasure gW) P) :
    Integrable (fun ω ↦ (W ω)⁻¹) P ↔ IntegrableOn (fun u ↦ cdfW gW u⁻¹) (Ioi 0) volume := by
  rw [integrable_inv_W_iff_expInvWENN_ne_top hpos hmW, expInvWENN_eq_lintegral_cdfW hpos hmW hW]
  refine ⟨fun hne ↦ ⟨((measurable_cdfW gW).comp measurable_inv).aestronglyMeasurable, ?_⟩,
    fun hfin ↦ ?_⟩
  · rw [HasFiniteIntegral]
    have heq : ∫⁻ u in Ioi 0, ‖cdfW gW u⁻¹‖ₑ = ∫⁻ u in Ioi 0, ENNReal.ofReal (cdfW gW u⁻¹) :=
      setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦
        Real.eNorm_eq_ofReal (cdfW_nonneg gW u⁻¹)
    rw [heq]; exact lt_top_iff_ne_top.mpr hne
  · have hlt := hfin.2
    rw [HasFiniteIntegral] at hlt
    have heq : ∫⁻ u in Ioi 0, ‖cdfW gW u⁻¹‖ₑ = ∫⁻ u in Ioi 0, ENNReal.ofReal (cdfW gW u⁻¹) :=
      setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦
        Real.eNorm_eq_ofReal (cdfW_nonneg gW u⁻¹)
    rw [heq] at hlt
    exact hlt.ne

lemma integral_inv_W_eq_setIntegral_cdfW_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} {gW : ℝ → ℝ}
    (hpos : ∀ ω, 0 < W ω) (hmW : Measurable W) (hW : HasLaw W (weightMeasure gW) P)
    (hintW : Integrable (fun ω ↦ (W ω)⁻¹) P) :
    ∫ ω, (W ω)⁻¹ ∂P = ∫ u in Ioi 0, cdfW gW u⁻¹ := by
  have hint_cdf := (integrable_inv_W_iff_integrableOn_cdfW_inv hpos hmW hW).mp hintW
  have hnn : 0 ≤ ∫ u in Ioi 0, cdfW gW u⁻¹ :=
    setIntegral_nonneg measurableSet_Ioi fun u _ ↦ cdfW_nonneg gW u⁻¹
  have h1 := congrArg ENNReal.toReal (expInvWENN_eq_lintegral_cdfW hpos hmW hW)
  rw [expInvWENN_def,
    ← ofReal_integral_eq_lintegral_ofReal hintW (ae_of_all _ fun ω ↦ (inv_pos.mpr (hpos ω)).le),
    ← ofReal_integral_eq_lintegral_ofReal hint_cdf
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ cdfW_nonneg gW u⁻¹),
    ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ (inv_pos.mpr (hpos ω)).le),
    ENNReal.toReal_ofReal hnn] at h1
  exact h1

lemma expInvWENN_eq_top_iff_tendsto_truncIntegralW {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} {gW : ℝ → ℝ}
    (hpos : ∀ ω, 0 < W ω) (hmW : Measurable W) (hW : HasLaw W (weightMeasure gW) P) :
    expInvWENN P W = ⊤ ↔ Tendsto (truncIntegralW gW) atTop atTop := by
  have hsub : ∫⁻ u in Ioi 0, ENNReal.ofReal (cdfW gW u⁻¹) =
      ⨆ (n : ℕ), ∫⁻ u in Ioc 0 (n : ℝ), ENNReal.ofReal (cdfW gW u⁻¹) := by
    have hunion : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc 0 (n : ℝ) := by
      ext u; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      exact ⟨fun hu ↦ ⟨⌈u⌉₊, hu, Nat.le_ceil u⟩, fun ⟨_, hu, _⟩ ↦ hu⟩
    have hmono : Monotone fun n : ℕ ↦ Ioc (0 : ℝ) (n : ℝ) :=
      fun _ _ h ↦ Ioc_subset_Ioc_right (Nat.cast_le.mpr h)
    rw [hunion, setLIntegral_iUnion_of_directed (fun u ↦ ENNReal.ofReal (cdfW gW u⁻¹))
      hmono.directed_le]
  have hK_nat : ∀ n : ℕ, ∫⁻ u in Ioc 0 (n : ℝ), ENNReal.ofReal (cdfW gW u⁻¹) =
      ENNReal.ofReal (truncIntegralW gW n) := fun n ↦ by
    rw [truncIntegralW_def, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_cdfW_inv_Ioc gW n) (ae_of_all _ fun u ↦ cdfW_nonneg gW u⁻¹)]
  constructor
  · intro htop
    rw [expInvWENN_eq_lintegral_cdfW hpos hmW hW, hsub] at htop
    rw [tendsto_atTop]
    intro M
    by_cases hM : ∃ n : ℕ, M ≤ truncIntegralW gW n
    · obtain ⟨N, hN⟩ := hM
      filter_upwards [eventually_ge_atTop (N : ℝ)] with t ht
      exact hN.trans (mono_truncIntegralW gW ht)
    · exfalso
      push Not at hM
      have hbd : ∀ n : ℕ, ∫⁻ u in Ioc 0 (n : ℝ), ENNReal.ofReal (cdfW gW u⁻¹) ≤ ENNReal.ofReal M :=
        fun n ↦ by rw [hK_nat n]; exact ENNReal.ofReal_le_ofReal (hM n).le
      have hsup : ⨆ n : ℕ, ∫⁻ u in Ioc 0 (n : ℝ), ENNReal.ofReal (cdfW gW u⁻¹) ≤ ENNReal.ofReal M :=
        iSup_le hbd
      rw [htop] at hsup
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hsup)
  · intro htend
    rw [expInvWENN_eq_lintegral_cdfW hpos hmW hW, hsub, iSup_eq_top]
    intro b hb
    obtain ⟨n, hn⟩ :=
      (tendsto_atTop.mp htend (b.toReal + 1) |>.and (eventually_ge_atTop (0 : ℝ))).exists
    refine ⟨⌈max n 0⌉₊, ?_⟩
    have hle_n : n ≤ (⌈max n 0⌉₊ : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    have hle_K := mono_truncIntegralW gW hle_n
    rw [hK_nat]
    have hb_lt : b < ENNReal.ofReal (b.toReal + 1) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hb.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
    exact lt_of_lt_of_le hb_lt (ENNReal.ofReal_le_ofReal (hn.1.trans hle_K))

lemma integrable_inv_sqrt_W_of_integrable_inv_W {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} (hpos : ∀ ω, 0 < W ω) (hmW : Measurable W)
    (hint : Integrable (fun ω ↦ (W ω)⁻¹) P) :
    Integrable (fun ω ↦ (√(W ω))⁻¹) P := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hint)
    hmW.sqrt.inv.aestronglyMeasurable ?_
  filter_upwards with ω
  have hs : 0 < √(W ω) := Real.sqrt_pos.mpr (hpos ω)
  rw [Real.norm_of_nonneg (inv_pos.mpr hs).le]
  simp only [Pi.add_apply]
  by_cases h1 : (√(W ω))⁻¹ ≤ 1
  · linarith [(inv_pos.mpr (hpos ω)).le]
  · have hlt : 1 < (√(W ω))⁻¹ := not_le.mp h1
    have hsq : (√(W ω))⁻¹ ≤ ((√(W ω))⁻¹) ^ 2 := by nlinarith
    rw [inv_pow, Real.sq_sqrt (hpos ω).le] at hsq
    linarith

/-! ### 3. Stable Subordinator Law `U_β` -/

/-- Stable subordinator distribution `U_β` of index `β ∈ (0, 1)` normalized so that
`E[exp(-λ U_β)] = exp(-Γ(1 - β) λ^β)` for `λ ≥ 0`. -/
noncomputable def stableSubLaw (β : ℝ) : Measure ℝ :=
  ProbabilityTheory.stableSubMeasure (2 * β) (Real.Gamma (1 - β))

/-- Definitional unfolding of `stableSubLaw`. -/
lemma stableSubLaw_def (β : ℝ) :
    stableSubLaw β = ProbabilityTheory.stableSubMeasure (2 * β) (Real.Gamma (1 - β)) := by rfl

lemma isProbabilityMeasure_stableSubLaw {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsProbabilityMeasure (stableSubLaw β) := by
  rw [stableSubLaw_def]
  exact isProbabilityMeasure_stableSubMeasure (α := 2 * β) (by linarith) (by linarith)
    (Real.Gamma (1 - β))

lemma stableSubLaw_Iio_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    stableSubLaw β (Iio 0) = 0 := by
  rw [stableSubLaw_def]
  exact stableSubMeasure_Iio_zero (α := 2 * β) (by linarith) (by linarith) (Real.Gamma (1 - β))

lemma stableSubLaw_Iic_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    stableSubLaw β (Iic 0) = 0 := by
  have ht : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
  have hsing : stableSubLaw β ({0} : Set ℝ) = 0 := by
    rw [stableSubLaw_def,
      stableSubMeasure_eq_withDensity (α := 2 * β) (t := Real.Gamma (1 - β))
        (by linarith) (by linarith) ht,
      withDensity_apply _ (measurableSet_singleton 0), setLIntegral_measure_zero _ _ (by simp)]
  have hsplit : Iic (0 : ℝ) = Iio 0 ∪ {0} := Iio_union_right.symm
  rw [hsplit]
  exact le_antisymm
    ((measure_union_le _ _).trans (by rw [stableSubLaw_Iio_zero hβ0 hβ1, hsing, add_zero]))
    zero_le

/-- Laplace transform `E[exp(-λ U_β)] = exp(-Γ(1 - β) λ^β)` for `β ∈ (0, 1)` and `λ ≥ 0`. -/
theorem laplace_stableSubLaw {β lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 ≤ lam) :
    ∫ s, Real.exp (-(lam * s)) ∂(stableSubLaw β) =
      Real.exp (-(Real.Gamma (1 - β) * lam ^ β)) := by
  have ht : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
  rw [stableSubLaw_def,
    integral_stableSubMeasure_eq_setIntegral (α := 2 * β) (t := Real.Gamma (1 - β))
      (by linarith) (by linarith) ht]
  simpa [show (2 * β) / 2 = β by ring] using
    laplace_stableSubDensity (α := 2 * β) (t := Real.Gamma (1 - β)) (u := lam)
      (by linarith) (by linarith) ht hlam

/-- `TauCeti.laplaceTransform` form for the `ℝ≥0`-valued projection of `stableSubLaw β`. -/
theorem laplaceTransform_stableSubLaw {β lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 ≤ lam) :
    TauCeti.laplaceTransform ((stableSubLaw β).map Real.toNNReal) lam =
      Real.exp (-(Real.Gamma (1 - β) * lam ^ β)) := by
  rw [TauCeti.laplaceTransform_apply, integral_map measurable_real_toNNReal.aemeasurable]
  · have ht : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
    rw [stableSubLaw_def,
      integral_stableSubMeasure_eq_setIntegral (α := 2 * β) (t := Real.Gamma (1 - β))
        (by linarith) (by linarith) ht]
    have hcongr : ∫ s in Ioi 0, Real.exp (-(lam * (s.toNNReal : ℝ))) *
          stableSubDensity (2 * β) (Real.Gamma (1 - β)) s =
        ∫ s in Ioi 0, Real.exp (-(lam * s)) *
          stableSubDensity (2 * β) (Real.Gamma (1 - β)) s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [Real.coe_toNNReal s (mem_Ioi.mp hs).le]
    rw [hcongr]
    simpa [show (2 * β) / 2 = β by ring] using
      laplace_stableSubDensity (α := 2 * β) (t := Real.Gamma (1 - β)) (u := lam)
        (by linarith) (by linarith) ht hlam
  · refine Continuous.aestronglyMeasurable ?_
    exact Real.continuous_exp.comp ((continuous_const.mul NNReal.continuous_coe).neg)

/-- Finite inverse moment `E[U_β^{-1}] < ∞` for every `β ∈ (0, 1)`. -/
theorem integrable_inv_stableSubLaw {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Integrable (fun s : ℝ ↦ s⁻¹) (stableSubLaw β) := by
  have ht : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (-1 : ℝ) *
      stableSubDensity (2 * β) (Real.Gamma (1 - β)) s) (Ioi 0) volume :=
    integrableOn_rpow_neg_mul_stableSubDensity (α := 2 * β) (t := Real.Gamma (1 - β))
      (r := 1) (by linarith) (by linarith) ht one_pos
  have heq_on : Integrable (fun s : ℝ ↦ s⁻¹ *
      stableSubDensity (2 * β) (Real.Gamma (1 - β)) s) volume := by
    rw [← integrableOn_univ]
    have hsplit : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := Iic_union_Ioi.symm
    rw [hsplit, integrableOn_union]
    refine ⟨?_, ?_⟩
    · refine integrableOn_zero.congr_fun (fun s hs ↦ ?_) measurableSet_Iic
      dsimp only
      rw [stableSubDensity_of_nonpos_right (α := 2 * β) (by linarith) (by linarith)
        (Real.Gamma (1 - β)) hs, mul_zero]
    · exact hint.congr_fun (fun s _ ↦ by simp [Real.rpow_neg_one s]) measurableSet_Ioi
  rw [stableSubLaw_def,
    stableSubMeasure_eq_withDensity (α := 2 * β) (t := Real.Gamma (1 - β))
      (by linarith) (by linarith) ht,
    integrable_withDensity_iff (measurable_stableSubDensity _ _).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine heq_on.congr (ae_of_all _ fun s ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (stableSubDensity_nonneg _ _ _)]

/-- Infinite first moment `E[U_β] = ∞` for every `β ∈ (0, 1)`. -/
theorem not_integrable_id_stableSubLaw {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ¬ Integrable (fun s : ℝ ↦ s) (stableSubLaw β) := by
  intro hint
  have ht : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
  rw [stableSubLaw_def,
    stableSubMeasure_eq_withDensity (α := 2 * β) (t := Real.Gamma (1 - β))
      (by linarith) (by linarith) ht,
    integrable_withDensity_iff (measurable_stableSubDensity _ _).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  have hint_pos : IntegrableOn (fun s : ℝ ↦ s *
      stableSubDensity (2 * β) (Real.Gamma (1 - β)) s) (Ioi 0) volume := by
    refine hint.integrableOn.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [ENNReal.toReal_ofReal (stableSubDensity_nonneg _ _ _)]
  let I : ℝ := ∫ s in Ioi 0, s * stableSubDensity (2 * β) (Real.Gamma (1 - β)) s
  have hbd : ∀ lam : ℝ, 0 < lam →
      (1 - Real.exp (-(Real.Gamma (1 - β) * lam ^ β))) / lam ≤ I := by
    intro lam hlam
    have htot := setIntegral_stableSubDensity_Ioi (α := 2 * β) (t := Real.Gamma (1 - β))
      (by linarith) (by linarith) ht
    have hlap := laplace_stableSubDensity (α := 2 * β) (t := Real.Gamma (1 - β))
      (u := lam) (by linarith) (by linarith) ht hlam.le
    rw [show (2 * β) / 2 = β by ring] at hlap
    have hint1 := integrableOn_stableSubDensity (2 * β) (Real.Gamma (1 - β))
    have hint2 : IntegrableOn (fun s ↦ Real.exp (-(lam * s)) *
        stableSubDensity (2 * β) (Real.Gamma (1 - β)) s) (Ioi 0) volume := by
      refine hint1.bdd_mul (c := 1) (Measurable.aestronglyMeasurable
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with s hs
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [(mem_Ioi.mp hs).le]
    have h1 : 1 - Real.exp (-(Real.Gamma (1 - β) * lam ^ β)) =
        ∫ s in Ioi 0, (1 - Real.exp (-(lam * s))) *
          stableSubDensity (2 * β) (Real.Gamma (1 - β)) s := by
      calc 1 - Real.exp (-(Real.Gamma (1 - β) * lam ^ β))
          = (∫ s in Ioi 0, stableSubDensity (2 * β) (Real.Gamma (1 - β)) s) -
              ∫ s in Ioi 0, Real.exp (-(lam * s)) *
                stableSubDensity (2 * β) (Real.Gamma (1 - β)) s := by rw [htot, hlap]
        _ = ∫ s in Ioi 0, (stableSubDensity (2 * β) (Real.Gamma (1 - β)) s -
              Real.exp (-(lam * s)) * stableSubDensity (2 * β) (Real.Gamma (1 - β)) s) :=
            (integral_sub hint1 hint2).symm
        _ = ∫ s in Ioi 0, (1 - Real.exp (-(lam * s))) *
              stableSubDensity (2 * β) (Real.Gamma (1 - β)) s :=
            setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
    rw [h1, div_le_iff₀ hlam, mul_comm I lam, ← integral_const_mul]
    refine setIntegral_mono_on ?_ (hint_pos.const_mul lam) measurableSet_Ioi fun s _ ↦ ?_
    · refine hint1.bdd_mul (c := 1) ?_ ?_
      · exact (continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg)).measurable.aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with s hs
        rw [Real.norm_of_nonneg (sub_nonneg.mpr
          (Real.exp_le_one_iff.mpr (by nlinarith [(mem_Ioi.mp hs).le])))]
        linarith [Real.exp_pos (-(lam * s))]
    · have hle : 1 - Real.exp (-(lam * s)) ≤ lam * s := by
        linarith [Real.add_one_le_exp (-(lam * s))]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hle (stableSubDensity_nonneg _ _ _)
  have hdiv : Tendsto (fun lam : ℝ ↦ (1 - Real.exp (-(Real.Gamma (1 - β) * lam ^ β))) / lam)
      (𝓝[>] 0) atTop := by
    have ht0 : Tendsto (fun lam : ℝ ↦ Real.Gamma (1 - β) * lam ^ β) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun lam : ℝ ↦ Real.Gamma (1 - β) * lam ^ β) :=
        continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hβ0.le)
      have h0 : Tendsto (fun lam : ℝ ↦ Real.Gamma (1 - β) * lam ^ β) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow hβ0.ne'] using (hc.continuousAt (x := (0 : ℝ))).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    have hsmall : ∀ᶠ lam in 𝓝[>] (0 : ℝ), Real.Gamma (1 - β) * lam ^ β ≤ 1 :=
      ht0.eventually (eventually_le_nhds zero_lt_one)
    have hlow : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
        (Real.Gamma (1 - β) / 2) * lam ^ (β - 1) ≤
          (1 - Real.exp (-(Real.Gamma (1 - β) * lam ^ β))) / lam := by
      filter_upwards [hsmall, self_mem_nhdsWithin] with lam hlam_le hlam_pos
      have hx0 : 0 ≤ Real.Gamma (1 - β) * lam ^ β :=
        mul_nonneg ht.le (Real.rpow_nonneg hlam_pos.le _)
      have hexp_le : Real.exp (-(Real.Gamma (1 - β) * lam ^ β)) ≤
          (1 + Real.Gamma (1 - β) * lam ^ β)⁻¹ := by
        rw [Real.exp_neg]
        refine inv_anti₀ (by linarith) ?_
        linarith [Real.add_one_le_exp (Real.Gamma (1 - β) * lam ^ β)]
      have h1sub : (Real.Gamma (1 - β) * lam ^ β) / 2 ≤
          1 - Real.exp (-(Real.Gamma (1 - β) * lam ^ β)) := by
        have hstep : (Real.Gamma (1 - β) * lam ^ β) / (1 + Real.Gamma (1 - β) * lam ^ β) =
            1 - (1 + Real.Gamma (1 - β) * lam ^ β)⁻¹ := by
          field_simp [show 1 + Real.Gamma (1 - β) * lam ^ β ≠ 0 by linarith]
          ring
        have hhalf : (Real.Gamma (1 - β) * lam ^ β) / 2 ≤
            (Real.Gamma (1 - β) * lam ^ β) / (1 + Real.Gamma (1 - β) * lam ^ β) :=
          div_le_div_of_nonneg_left hx0 (by linarith) (by linarith)
        linarith
      have hpow : lam ^ (β - 1) = lam ^ β / lam := by
        rw [Real.rpow_sub hlam_pos, Real.rpow_one]
      rw [hpow]
      calc (Real.Gamma (1 - β) / 2) * (lam ^ β / lam)
          = ((Real.Gamma (1 - β) * lam ^ β) / 2) / lam := by ring
        _ ≤ (1 - Real.exp (-(Real.Gamma (1 - β) * lam ^ β))) / lam :=
            div_le_div_of_nonneg_right h1sub hlam_pos.le
    have hpow_div : Tendsto (fun lam : ℝ ↦ (Real.Gamma (1 - β) / 2) * lam ^ (β - 1))
        (𝓝[>] 0) atTop := by
      have hc0 : Tendsto (fun lam : ℝ ↦ lam ^ (1 - β)) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : Continuous (fun lam : ℝ ↦ lam ^ (1 - β)) :=
            continuous_id.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hβ1).le
          have h0 : Tendsto (fun lam : ℝ ↦ lam ^ (1 - β)) (𝓝 0) (𝓝 0) := by
            simpa [Real.zero_rpow (sub_pos.mpr hβ1).ne'] using
              (hc.continuousAt (x := (0 : ℝ))).tendsto
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with lam hlam_pos
          exact Real.rpow_pos_of_pos hlam_pos _
      have hinv : Tendsto (fun lam : ℝ ↦ (lam ^ (1 - β))⁻¹) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.comp hc0
      have hmul : Tendsto (fun lam : ℝ ↦ (Real.Gamma (1 - β) / 2) * (lam ^ (1 - β))⁻¹)
          (𝓝[>] 0) atTop := Tendsto.const_mul_atTop (half_pos ht) hinv
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with lam hlam_pos
      rw [← Real.rpow_neg hlam_pos.le, neg_sub]
    exact tendsto_atTop_mono' (𝓝[>] 0) hlow hpow_div
  obtain ⟨lam, hlam_gt, hlam_pos⟩ :=
    ((hdiv.eventually_gt_atTop I).and self_mem_nhdsWithin).exists
  exact not_lt_of_ge (hbd lam hlam_pos) hlam_gt

/-! ### 4. Concrete Intended-Domain Weibull-Gaussian I.I.D. Witness -/

lemma continuousOn_weibullPDFReal_one {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (TauCeti.Probability.weibullPDFReal β 1) (Ioi 0) := by
  have heq : EqOn (TauCeti.Probability.weibullPDFReal β 1)
      (fun w ↦ (β / 1) * (w / 1) ^ (β - 1) * Real.exp (-((w / 1) ^ β))) (Ioi 0) :=
    fun _ hw ↦ TauCeti.Probability.weibullPDFReal_of_pos hβ one_pos (mem_Ioi.mp hw)
  refine ContinuousOn.congr ?_ heq
  refine (continuousOn_const.mul ((continuousOn_id.div_const 1).rpow_const
    fun _ hw ↦ Or.inl (div_pos (mem_Ioi.mp hw) one_pos).ne')).mul
    (Real.continuous_exp.comp_continuousOn (((continuousOn_id.div_const 1).rpow_const
      fun _ hw ↦ Or.inl (div_pos (mem_Ioi.mp hw) one_pos).ne').neg))

lemma weightMeasure_weibullPDFReal (β : ℝ) :
    weightMeasure (TauCeti.Probability.weibullPDFReal β 1) =
      TauCeti.Probability.weibullMeasure β 1 := by
  rw [weightMeasure_def, TauCeti.Probability.weibullMeasure_def]
  congr 1
  ext w
  by_cases hw : 0 < w
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h, TauCeti.Probability.weibullPDF_eq_ofReal]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw,
      TauCeti.Probability.weibullPDF_of_nonpos (not_lt.mp hw) β 1]

lemma weibull_cdfW_eq {β u : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) :
    cdfW (TauCeti.Probability.weibullPDFReal β 1) u = 1 - Real.exp (-(u ^ β)) := by
  rw [cdfW_eq_cdf, weightMeasure_weibullPDFReal β,
    TauCeti.Probability.cdf_weibullMeasure_eq hβ one_pos]
  by_cases hu0 : u = 0
  · subst hu0; simp [Real.zero_rpow hβ.ne']
  · simp [not_le.mpr (lt_of_le_of_ne hu (Ne.symm hu0))]

/-- Intended-domain inhabitation: for every `β > 0` and `μ : ℝ`, there exists an i.i.d.
Gaussian-Weibull variance-mixture sample built on `TauCeti.Probability.weibullMeasure β 1`
satisfying `HasLaw (Z 0) (gaussianReal 0 1) P`, `IsBasicAssumption`, and `IsIidSample`,
with `cdfW gW u = 1 - exp(-(u^β))` for `u ≥ 0`. -/
theorem exists_weibull_iid_witness (β μ : ℝ) (hβ : 0 < β) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X W Z : ℕ → Ω → ℝ) (gZ gW : ℝ → ℝ),
      HasLaw (Z 0) (gaussianReal 0 1) P ∧
      IsBasicAssumption P (Z 0) (W 0) gZ gW ∧
      IsIidSample P X W Z μ ∧
      gW = TauCeti.Probability.weibullPDFReal β 1 ∧
      (∀ u ≥ 0, cdfW gW u = 1 - Real.exp (-(u ^ β))) := by
  let gZ : ℝ → ℝ := gaussianPDFReal 0 1
  let gW : ℝ → ℝ := TauCeti.Probability.weibullPDFReal β 1
  let μZ : Measure ℝ := volume.withDensity (fun z ↦ ENNReal.ofReal (gZ z))
  let μW : Measure ℝ := TauCeti.Probability.weibullMeasure β 1
  have hμZ_eq : μZ = gaussianReal 0 1 := by
    refine Measure.ext fun s hs ↦ ?_
    rw [gaussianReal_apply 0 one_ne_zero s, withDensity_apply _ hs]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    rw [gaussianPDF_def]
  have hμZ_prob : IsProbabilityMeasure μZ := by
    rw [hμZ_eq]; infer_instance
  have hμW_prob : IsProbabilityMeasure μW :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hβ one_pos
  have hμW_Iic : μW (Iic 0) = 0 := TauCeti.Probability.weibullMeasure_Iic_zero β 1
  let Ω := ℕ → ℝ × ℝ
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ μZ.prod μW)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let Z : ℕ → Ω → ℝ := fun i ω ↦ (ω i).1
  let W : ℕ → Ω → ℝ := fun i ω ↦ if 0 < (ω i).2 then (ω i).2 else 1
  let X : ℕ → Ω → ℝ := fun i ω ↦ μ + √(W i ω) * Z i ω
  have hmZ : ∀ i, Measurable (Z i) := fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hmW : ∀ i, Measurable (W i) := fun i ↦
    Measurable.ite (measurableSet_lt measurable_const (measurable_snd.comp (measurable_pi_apply i)))
      (measurable_snd.comp (measurable_pi_apply i)) measurable_const
  have hWpos : ∀ i ω, 0 < W i ω := fun i ω ↦ by
    dsimp only [W]; split_ifs with hw
    · exact hw
    · exact one_pos
  have hπ0 : HasLaw (fun ω : Ω ↦ ω 0) (μZ.prod μW) P :=
    (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ μZ.prod μW) 0).hasLaw
  have hm0 : Measurable (fun ω : Ω ↦ ω 0) := measurable_pi_apply 0
  have hZ0 : HasLaw (Z 0) μZ P := by
    refine ⟨(hmZ 0).aemeasurable, ?_⟩
    change P.map (Prod.fst ∘ fun ω : Ω ↦ ω 0) = μZ
    rw [← Measure.map_map measurable_fst hm0, hπ0.map_eq, Measure.map_fst_prod]
    simp
  have hW0_raw : HasLaw (fun ω : Ω ↦ (ω 0).2) μW P := by
    have hm_raw : Measurable (fun ω : Ω ↦ (ω 0).2) := measurable_snd.comp hm0
    refine ⟨hm_raw.aemeasurable, ?_⟩
    change P.map (Prod.snd ∘ fun ω : Ω ↦ ω 0) = μW
    rw [← Measure.map_map measurable_snd hm0, hπ0.map_eq, Measure.map_snd_prod]
    simp
  have hW0_ae : W 0 =ᵐ[P] fun ω : Ω ↦ (ω 0).2 := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {ω : Ω | ¬ W 0 ω = (ω 0).2} ⊆ (fun ω : Ω ↦ (ω 0).2) ⁻¹' Iic 0 := by
      intro ω hω
      simp only [mem_ofPred_eq, mem_preimage, mem_Iic, W] at hω ⊢
      by_contra hpos
      exact hω (ite_eq_left_iff.mpr fun h ↦ absurd (not_le.mp hpos) h)
    refine measure_mono_null hsub ?_
    have hm_raw : Measurable (fun ω : Ω ↦ (ω 0).2) := measurable_snd.comp hm0
    rw [← Measure.map_apply hm_raw measurableSet_Iic, hW0_raw.map_eq, hμW_Iic]
  have hW0 : HasLaw (W 0) (weightMeasure gW) P := by
    rw [weightMeasure_weibullPDFReal β]
    refine ⟨(hmW 0).aemeasurable, ?_⟩
    rw [Measure.map_congr hW0_ae, hW0_raw.map_eq]
  have hZW0_ae : (fun ω : Ω ↦ (Z 0 ω, W 0 ω)) =ᵐ[P] fun ω : Ω ↦ ω 0 := by
    filter_upwards [hW0_ae] with ω hω
    ext <;> simp [Z, hω]
  have hZW0_law : HasLaw (fun ω : Ω ↦ (Z 0 ω, W 0 ω)) (μZ.prod μW) P := by
    refine ⟨((hmZ 0).prodMk (hmW 0)).aemeasurable, ?_⟩
    rw [Measure.map_congr hZW0_ae, hπ0.map_eq]
  have hindep0 : IndepFun (Z 0) (W 0) P := by
    refine (indepFun_iff_hasLaw_prodMk_prod hZ0 hW0).mpr ?_
    rwa [weightMeasure_weibullPDFReal β]
  have hZ0_gauss : HasLaw (Z 0) (gaussianReal 0 1) P := by rwa [← hμZ_eq]
  have hZ0_int : Integrable (Z 0) P := by
    have hmap : Integrable id (P.map (Z 0)) := by
      rw [hZ0_gauss.map_eq]
      exact (memLp_id_gaussianReal 1).integrable le_rfl
    exact hmap.comp_measurable (hmZ 0)
  have hZ0_mean : ∫ ω, Z 0 ω ∂P = 0 := by
    rw [hZ0_gauss.integral_eq]
    exact integral_id_gaussianReal
  have hZ0_sq_int : Integrable (fun ω ↦ (Z 0 ω) ^ 2) P := by
    have hmap : Integrable (fun x : ℝ ↦ x ^ 2) (P.map (Z 0)) := by
      rw [hZ0_gauss.map_eq]
      exact (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
    exact hmap.comp_measurable (hmZ 0)
  have hZ0_sq_mean : ∫ ω, (Z 0 ω) ^ 2 ∂P = 1 := by
    have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    change Var[id; gaussianReal 0 1] = (1 : ℝ≥0) at hvar
    rw [variance_eq_integral measurable_id.aemeasurable] at hvar
    simp only [id, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hvar
    rw [← integral_map (hmZ 0).aemeasurable (continuous_pow 2).aestronglyMeasurable,
      hZ0_gauss.map_eq]
    exact hvar
  have hgZ_cont : Continuous gZ := by
    dsimp only [gZ]
    rw [gaussianPDFReal_def]
    fun_prop
  refine ⟨Ω, inferInstance, P, hP_prob, X, W, Z, gZ, gW, hZ0_gauss, ?_, ?_, rfl,
    fun u hu ↦ weibull_cdfW_eq hβ hu⟩
  · rw [isBasicAssumption_def]
    refine ⟨hmZ 0, hmW 0, hWpos 0, hindep0, hgZ_cont, ?_, hZ0,
      continuousOn_weibullPDFReal_one hβ,
      fun w hw ↦ (TauCeti.Probability.weibullPDFReal_pos_iff hβ one_pos).mpr (mem_Ioi.mp hw),
      hW0, hZ0_int, hZ0_mean, hZ0_sq_int, hZ0_sq_mean⟩
    intro z
    exact gaussianPDFReal_pos 0 1 z one_ne_zero
  · rw [isIidSample_def]
    refine ⟨fun i ↦ ⟨hmZ i, hmW i⟩, hWpos, fun _ _ ↦ rfl, ?_, ?_⟩
    · refine (TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : ℕ ↦ μZ.prod μW)).comp (fun _ p ↦ (p.1, if 0 < p.2 then p.2 else 1)) ?_
      intro _
      exact measurable_fst.prodMk
        (Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_snd
          measurable_const)
    · intro i
      have hid := Measure.identDistrib_eval_infinitePi (μZ.prod μW) i 0
      exact hid.comp (measurable_fst.prodMk
        (Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_snd
          measurable_const))

end Papers.arxiv_2605_00198
