module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Argyrios Gerogiannis,
   Subhonmesh Bose, Venugopal V. Veeravalli, "Learning Where to Look: UCB-Driven Controlled
   Sensing for Quickest Change Detection", arXiv:2603.28563 (v1),
   https://arxiv.org/abs/2603.28563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Density

/-!
# Multichannel Bandit Quickest Change Detection: Model and LLR Regularity

This module formalizes the $K$-channel bandit quickest change detection model, per-arm pre- and
post-change probability measures, log-likelihood ratios, forward and reverse Kullback–Leibler
divergences, and sub-Gaussian log-likelihood ratio regularity from Section 2 of *Learning Where
to Look: UCB-Driven Controlled Sensing for Quickest Change Detection* (`arXiv:2603.28563v1`).

## Main declarations

* `Papers.arxiv_2603_28563.BanditQCDModel`, `Papers.arxiv_2603_28563.instSigmaFiniteDomMeasure`:
  $K$-channel quickest change detection model with pre- and post-change densities with respect to
  a common $\sigma$-finite dominating measure.
* `Papers.arxiv_2603_28563.BanditQCDModel.preMeasure`,
  `Papers.arxiv_2603_28563.BanditQCDModel.postMeasure`,
  `Papers.arxiv_2603_28563.BanditQCDModel.llr`,
  `Papers.arxiv_2603_28563.BanditQCDModel.klDiv`,
  `Papers.arxiv_2603_28563.BanditQCDModel.revKlDiv`: per-channel pre- and post-change probability
  measures, log-likelihood ratio, forward and reverse Kullback–Leibler divergences, and bridges to
  `MeasureTheory.llr` and `InformationTheory.klDiv`.
* `Papers.arxiv_2603_28563.HasSubgaussianLLR`,
  `Papers.arxiv_2603_28563.HasTwoSidedSubgaussianLLR`: one-sided and two-sided $v$-sub-Gaussian
  log-likelihood ratio assumptions, second-moment bounds, strict positivity of reverse KL
  divergence, and the change-of-measure construction of a two-sided sub-Gaussian constant.

## Source correspondence

From `arxiv.tex` (`arXiv:2603.28563v1`, Section 2):

*  & : `BanditQCDModel`,
  `BanditQCDModel.preMeasure`, `BanditQCDModel.postMeasure`, `BanditQCDModel.llr`,
  `BanditQCDModel.klDiv`.
* : `HasSubgaussianLLR`, `HasTwoSidedSubgaussianLLR`,
  `HasSubgaussianLLR.integral_sq_postMeasure_le`, `HasSubgaussianLLR.revKlDiv_pos`,
  `HasSubgaussianLLR.exists_twoSidedSubgaussianLLR`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_28563

/-! ### Bandit Quickest Change Detection Model and Per-Arm Measures -/

/-- A $K$-channel bandit quickest change detection model on measurable observation space `α` with
pre- and post-change densities relative to a common $\sigma$-finite dominating measure. -/
structure BanditQCDModel (α : Type*) [MeasurableSpace α] (K : ℕ) where
  /-- Common dominating measure on the observation space. -/
  domMeasure : Measure α
  /-- $\sigma$-finiteness of the dominating measure. -/
  sigmaFinite_domMeasure : SigmaFinite domMeasure
  /-- Pre-change probability density $f_{a,0}$ for each arm `a`. -/
  preDensity : Fin K → α → ℝ
  /-- Post-change probability density $f_{a,1}$ for each arm `a`. -/
  postDensity : Fin K → α → ℝ
  /-- Measurability of each pre-change density. -/
  measurable_preDensity : ∀ a, Measurable (preDensity a)
  /-- Measurability of each post-change density. -/
  measurable_postDensity : ∀ a, Measurable (postDensity a)
  /-- Nonnegativity of each pre-change density. -/
  nonneg_preDensity : ∀ a x, 0 ≤ preDensity a x
  /-- Nonnegativity of each post-change density. -/
  nonneg_postDensity : ∀ a x, 0 ≤ postDensity a x
  /-- Unit integral normalization of each pre-change density. -/
  integral_preDensity : ∀ a, ∫ x, preDensity a x ∂domMeasure = 1
  /-- Unit integral normalization of each post-change density. -/
  integral_postDensity : ∀ a, ∫ x, postDensity a x ∂domMeasure = 1
  /-- Mutual equivalence of pre- and post-change density supports. -/
  support_equiv : ∀ a x, preDensity a x = 0 ↔ postDensity a x = 0

attribute [fun_prop] BanditQCDModel.measurable_preDensity BanditQCDModel.measurable_postDensity

/-- Typeclass instance exposing $\sigma$-finiteness of `M.domMeasure`. -/
instance instSigmaFiniteDomMeasure {α : Type*} [MeasurableSpace α] {K : ℕ}
    (M : BanditQCDModel α K) : SigmaFinite M.domMeasure :=
  M.sigmaFinite_domMeasure

section ModelMeasures

variable {α : Type*} [MeasurableSpace α] {K : ℕ} (M : BanditQCDModel α K)

/-- Integrability of `M.preDensity a` with respect to `M.domMeasure`. -/
theorem BanditQCDModel.integrable_preDensity (a : Fin K) :
    Integrable (M.preDensity a) M.domMeasure := by
  by_contra h; have h0 := integral_undef h; rw [M.integral_preDensity a] at h0; exact one_ne_zero h0

/-- Integrability of `M.postDensity a` with respect to `M.domMeasure`. -/
theorem BanditQCDModel.integrable_postDensity (a : Fin K) :
    Integrable (M.postDensity a) M.domMeasure := by
  by_contra h
  have h0 := integral_undef h; rw [M.integral_postDensity a] at h0; exact one_ne_zero h0

/-- Pre-change probability measure on `α` for arm `a`. -/
noncomputable def BanditQCDModel.preMeasure (a : Fin K) : Measure α :=
  M.domMeasure.withDensity (fun x ↦ ENNReal.ofReal (M.preDensity a x))

/-- Definitional equation for `BanditQCDModel.preMeasure`. -/
theorem BanditQCDModel.preMeasure_def (a : Fin K) :
    M.preMeasure a = M.domMeasure.withDensity (fun x ↦ ENNReal.ofReal (M.preDensity a x)) := rfl

/-- Post-change probability measure on `α` for arm `a`. -/
noncomputable def BanditQCDModel.postMeasure (a : Fin K) : Measure α :=
  M.domMeasure.withDensity (fun x ↦ ENNReal.ofReal (M.postDensity a x))

/-- Definitional equation for `BanditQCDModel.postMeasure`. -/
theorem BanditQCDModel.postMeasure_def (a : Fin K) :
    M.postMeasure a = M.domMeasure.withDensity (fun x ↦ ENNReal.ofReal (M.postDensity a x)) := rfl

/-- Each pre-change arm measure `M.preMeasure a` is a probability measure. -/
instance instIsProbabilityMeasurePreMeasure (a : Fin K) :
    IsProbabilityMeasure (M.preMeasure a) where
  measure_univ := by
    rw [M.preMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (M.integrable_preDensity a)
        (ae_of_all _ (M.nonneg_preDensity a)), M.integral_preDensity a, ENNReal.ofReal_one]

/-- Each post-change arm measure `M.postMeasure a` is a probability measure. -/
instance instIsProbabilityMeasurePostMeasure (a : Fin K) :
    IsProbabilityMeasure (M.postMeasure a) where
  measure_univ := by
    rw [M.postMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (M.integrable_postDensity a)
        (ae_of_all _ (M.nonneg_postDensity a)), M.integral_postDensity a, ENNReal.ofReal_one]

/-- `M.preMeasure a` is absolutely continuous with respect to `M.domMeasure`. -/
theorem BanditQCDModel.preMeasure_absolutelyContinuous_domMeasure (a : Fin K) :
    M.preMeasure a ≪ M.domMeasure := by
  rw [M.preMeasure_def]; exact withDensity_absolutelyContinuous _ _

/-- `M.postMeasure a` is absolutely continuous with respect to `M.domMeasure`. -/
theorem BanditQCDModel.postMeasure_absolutelyContinuous_domMeasure (a : Fin K) :
    M.postMeasure a ≪ M.domMeasure := by
  rw [M.postMeasure_def]; exact withDensity_absolutelyContinuous _ _

/-- `M.postMeasure a` is absolutely continuous with respect to `M.preMeasure a`. -/
theorem BanditQCDModel.postMeasure_absolutelyContinuous_preMeasure (a : Fin K) :
    M.postMeasure a ≪ M.preMeasure a := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hpre ↦ ?_
  rw [M.preMeasure_def, withDensity_apply _ hs,
    lintegral_eq_zero_iff (M.measurable_preDensity a).ennreal_ofReal] at hpre
  rw [M.postMeasure_def, withDensity_apply _ hs,
    lintegral_eq_zero_iff (M.measurable_postDensity a).ennreal_ofReal]
  filter_upwards [hpre] with x hx
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx ⊢
  exact ((M.support_equiv a x).mp (le_antisymm hx (M.nonneg_preDensity a x))).le

/-- `M.preMeasure a` is absolutely continuous with respect to `M.postMeasure a`. -/
theorem BanditQCDModel.preMeasure_absolutelyContinuous_postMeasure (a : Fin K) :
    M.preMeasure a ≪ M.postMeasure a := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hpost ↦ ?_
  rw [M.postMeasure_def, withDensity_apply _ hs,
    lintegral_eq_zero_iff (M.measurable_postDensity a).ennreal_ofReal] at hpost
  rw [M.preMeasure_def, withDensity_apply _ hs,
    lintegral_eq_zero_iff (M.measurable_preDensity a).ennreal_ofReal]
  filter_upwards [hpost] with x hx
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx ⊢
  exact ((M.support_equiv a x).mpr (le_antisymm hx (M.nonneg_postDensity a x))).le

/-! ### Log-Likelihood Ratio and Kullback–Leibler Divergences -/

/-- Log-likelihood ratio $\log(f_{a,1}(x)/f_{a,0}(x))$ for arm `a` at observation `x`. -/
noncomputable def BanditQCDModel.llr (a : Fin K) (x : α) : ℝ :=
  Real.log (M.postDensity a x / M.preDensity a x)

/-- Definitional equation for `BanditQCDModel.llr`. -/
theorem BanditQCDModel.llr_def (a : Fin K) (x : α) :
    M.llr a x = Real.log (M.postDensity a x / M.preDensity a x) := rfl

/-- Measurability of the log-likelihood ratio `M.llr a`. -/
@[fun_prop]
theorem BanditQCDModel.measurable_llr (a : Fin K) : Measurable (M.llr a) :=
  ((M.measurable_postDensity a).div (M.measurable_preDensity a)).log

/-- Strong measurability of the log-likelihood ratio `M.llr a`. -/
@[fun_prop]
theorem BanditQCDModel.stronglyMeasurable_llr (a : Fin K) : StronglyMeasurable (M.llr a) :=
  (M.measurable_llr a).stronglyMeasurable

/-- Joint measurability of `(a, x) ↦ M.llr a x` on `Fin K × α`. -/
theorem BanditQCDModel.measurable_uncurry_llr :
    Measurable (fun p : Fin K × α ↦ M.llr p.1 p.2) := by
  intro (s : Set ℝ) hs
  have heq : (fun p : Fin K × α ↦ M.llr p.1 p.2) ⁻¹' s =
      ⋃ a : Fin K, ({a} : Set (Fin K)) ×ˢ (M.llr a ⁻¹' s) := by ext ⟨a, x⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun a ↦ (MeasurableSet.singleton a).prod (M.measurable_llr a hs)

/-- Pointwise likelihood-ratio identity $\exp(\mathrm{LLR}(a, x)) f_{a,0}(x) = f_{a,1}(x)$. -/
theorem BanditQCDModel.exp_llr_mul_preDensity (a : Fin K) (x : α) :
    Real.exp (M.llr a x) * M.preDensity a x = M.postDensity a x := by
  by_cases h0 : M.preDensity a x = 0
  · rw [h0, mul_zero, ((M.support_equiv a x).mp h0).symm]
  · have hpos0 : 0 < M.preDensity a x := lt_of_le_of_ne (M.nonneg_preDensity a x) (Ne.symm h0)
    have hpos1 : 0 < M.postDensity a x :=
      lt_of_le_of_ne (M.nonneg_postDensity a x) (Ne.symm (mt (M.support_equiv a x).mpr h0))
    rw [M.llr_def, Real.exp_log (div_pos hpos1 hpos0), div_mul_cancel₀ _ h0]

/-- Under `M.preMeasure a`, $\exp(\mathrm{LLR}(a, \cdot))$ integrates to `1`. -/
theorem BanditQCDModel.integral_exp_llr_preMeasure (a : Fin K) :
    ∫ x, Real.exp (M.llr a x) ∂(M.preMeasure a) = 1 := by
  rw [M.preMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal (M.measurable_preDensity a).aemeasurable
      (ae_of_all _ (M.nonneg_preDensity a))]
  simp_rw [smul_eq_mul, mul_comm (M.preDensity a _), M.exp_llr_mul_preDensity a]
  exact M.integral_postDensity a

/-- Change-of-measure formula between `M.postMeasure a` and `M.preMeasure a`. -/
theorem BanditQCDModel.integral_postMeasure_eq_integral_mul_exp_llr (a : Fin K) (g : α → ℝ) :
    ∫ x, g x ∂(M.postMeasure a) = ∫ x, g x * Real.exp (M.llr a x) ∂(M.preMeasure a) := by
  rw [M.postMeasure_def, M.preMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal (M.measurable_postDensity a).aemeasurable
      (ae_of_all _ (M.nonneg_postDensity a)),
    TauCeti.Probability.integral_withDensity_ofReal (M.measurable_preDensity a).aemeasurable
      (ae_of_all _ (M.nonneg_preDensity a))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, smul_eq_mul, ← M.exp_llr_mul_preDensity a x]; ring

private lemma rnDeriv_postMeasure_preMeasure_ae (a : Fin K) :
    (M.postMeasure a).rnDeriv (M.preMeasure a) =ᵐ[M.preMeasure a]
      fun x ↦ ENNReal.ofReal (M.postDensity a x / M.preDensity a x) := by
  let g : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (M.postDensity a x / M.preDensity a x)
  have hg_meas : Measurable g :=
    ((M.measurable_postDensity a).div (M.measurable_preDensity a)).ennreal_ofReal
  have hwith : (M.preMeasure a).withDensity g = M.postMeasure a := by
    rw [M.preMeasure_def, M.postMeasure_def,
      ← withDensity_mul _ (M.measurable_preDensity a).ennreal_ofReal hg_meas]
    congr 1 with x
    by_cases h0 : M.preDensity a x = 0
    · simp [g, h0, (M.support_equiv a x).mp h0]
    · simp only [g, Pi.mul_apply, ← ENNReal.ofReal_mul (M.nonneg_preDensity a x),
        mul_div_cancel₀ _ h0]
  rw [← hwith]; exact Measure.rnDeriv_withDensity (M.preMeasure a) hg_meas

/-- `M.llr a` agrees `M.preMeasure a`-almost everywhere with `MeasureTheory.llr`. -/
theorem BanditQCDModel.llr_ae_eq_measureTheory_llr_preMeasure (a : Fin K) :
    M.llr a =ᵐ[M.preMeasure a] MeasureTheory.llr (M.postMeasure a) (M.preMeasure a) := by
  filter_upwards [rnDeriv_postMeasure_preMeasure_ae M a] with x hx
  simp only [M.llr_def, MeasureTheory.llr_def, hx,
    ENNReal.toReal_ofReal (div_nonneg (M.nonneg_postDensity a x) (M.nonneg_preDensity a x))]

/-- `M.llr a` agrees `M.postMeasure a`-almost everywhere with `MeasureTheory.llr`. -/
theorem BanditQCDModel.llr_ae_eq_measureTheory_llr_postMeasure (a : Fin K) :
    M.llr a =ᵐ[M.postMeasure a] MeasureTheory.llr (M.postMeasure a) (M.preMeasure a) :=
  (M.postMeasure_absolutelyContinuous_preMeasure a).ae_eq
    (M.llr_ae_eq_measureTheory_llr_preMeasure a)

/-- When `M.preDensity a` is positive `M.domMeasure`-almost everywhere, `M.llr a` agrees
`M.domMeasure`-almost everywhere with `MeasureTheory.llr`. -/
theorem BanditQCDModel.llr_ae_eq_measureTheory_llr (a : Fin K)
    (hpos : ∀ᵐ x ∂M.domMeasure, 0 < M.preDensity a x) :
    M.llr a =ᵐ[M.domMeasure] MeasureTheory.llr (M.postMeasure a) (M.preMeasure a) := by
  have hmeas : Measurable (fun x ↦ ENNReal.ofReal (M.preDensity a x)) :=
    (M.measurable_preDensity a).ennreal_ofReal
  have hae : M.llr a =ᵐ[M.domMeasure.withDensity (fun x ↦ ENNReal.ofReal (M.preDensity a x))]
      MeasureTheory.llr (M.postMeasure a) (M.preMeasure a) :=
    M.llr_ae_eq_measureTheory_llr_preMeasure a
  rw [Filter.EventuallyEq, ae_withDensity_iff hmeas] at hae
  filter_upwards [hpos, hae] with x hx_pos hx_eq
  exact hx_eq (ENNReal.ofReal_pos.mpr hx_pos).ne'

/-- Forward Kullback–Leibler divergence $D(f_{a,1} \,\|\, f_{a,0})$ for arm `a`. -/
noncomputable def BanditQCDModel.klDiv (a : Fin K) : ℝ :=
  ∫ x, M.llr a x * M.postDensity a x ∂M.domMeasure

/-- Definitional equation for `BanditQCDModel.klDiv`. -/
theorem BanditQCDModel.klDiv_def (a : Fin K) :
    M.klDiv a = ∫ x, M.llr a x * M.postDensity a x ∂M.domMeasure := rfl

/-- Reverse Kullback–Leibler divergence $D(f_{a,0} \,\|\, f_{a,1})$ for arm `a`. -/
noncomputable def BanditQCDModel.revKlDiv (a : Fin K) : ℝ :=
  ∫ x, (-M.llr a x) * M.preDensity a x ∂M.domMeasure

/-- Definitional equation for `BanditQCDModel.revKlDiv`. -/
theorem BanditQCDModel.revKlDiv_def (a : Fin K) :
    M.revKlDiv a = ∫ x, (-M.llr a x) * M.preDensity a x ∂M.domMeasure := rfl

/-- Expresses `M.klDiv a` as the expectation of `M.llr a` under `M.postMeasure a`. -/
theorem BanditQCDModel.klDiv_eq_integral_postMeasure (a : Fin K) :
    M.klDiv a = ∫ x, M.llr a x ∂(M.postMeasure a) := by
  rw [M.klDiv_def, M.postMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal (M.measurable_postDensity a).aemeasurable
      (ae_of_all _ (M.nonneg_postDensity a))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm]

/-- Expresses `M.revKlDiv a` as the expectation of `-M.llr a` under `M.preMeasure a`. -/
theorem BanditQCDModel.revKlDiv_eq_integral_preMeasure (a : Fin K) :
    M.revKlDiv a = ∫ x, (-M.llr a x) ∂(M.preMeasure a) := by
  rw [M.revKlDiv_def, M.preMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal (M.measurable_preDensity a).aemeasurable
      (ae_of_all _ (M.nonneg_preDensity a))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm]

/-- Connects `M.klDiv a` to `InformationTheory.klDiv (M.postMeasure a) (M.preMeasure a)`. -/
theorem BanditQCDModel.klDiv_eq_toReal_klDiv (a : Fin K) :
    M.klDiv a = (InformationTheory.klDiv (M.postMeasure a) (M.preMeasure a)).toReal := by
  rw [InformationTheory.toReal_klDiv_of_measure_eq
    (M.postMeasure_absolutelyContinuous_preMeasure a) (by simp),
    M.klDiv_eq_integral_postMeasure a]
  exact integral_congr_ae (M.llr_ae_eq_measureTheory_llr_postMeasure a)

/-- Connects `M.revKlDiv a` to `InformationTheory.klDiv (M.preMeasure a) (M.postMeasure a)`. -/
theorem BanditQCDModel.revKlDiv_eq_toReal_klDiv (a : Fin K) :
    M.revKlDiv a = (InformationTheory.klDiv (M.preMeasure a) (M.postMeasure a)).toReal := by
  rw [InformationTheory.toReal_klDiv_of_measure_eq
    (M.preMeasure_absolutelyContinuous_postMeasure a) (by simp),
    M.revKlDiv_eq_integral_preMeasure a]
  have hneg : MeasureTheory.llr (M.preMeasure a) (M.postMeasure a) =ᵐ[M.preMeasure a]
      fun x ↦ -M.llr a x := by
    filter_upwards [MeasureTheory.neg_llr (M.preMeasure_absolutelyContinuous_postMeasure a),
      M.llr_ae_eq_measureTheory_llr_preMeasure a] with x h1 h2
    rw [Pi.neg_apply] at h1
    exact neg_eq_iff_eq_neg.mp (h1.trans h2.symm)
  exact integral_congr_ae hneg.symm

end ModelMeasures

/-! ### Sub-Gaussian Log-Likelihood Ratio Regularity -/

/-- One-sided $v$-sub-Gaussian log-likelihood ratio regularity under the post-change densities,
together with positivity of the per-arm Kullback–Leibler divergences. -/
structure HasSubgaussianLLR {α : Type*} [MeasurableSpace α] {K : ℕ}
    (M : BanditQCDModel α K) (v : ℝ) : Prop where
  /-- Nonnegativity of the sub-Gaussian variance proxy `v`. -/
  nonneg_v : 0 ≤ v
  /-- Strict positivity of the forward KL divergence on every arm. -/
  klDiv_pos : ∀ a, 0 < M.klDiv a
  /-- Integrability of `M.llr a * M.postDensity a` with respect to `M.domMeasure`. -/
  integrable_llr_mul_postDensity :
    ∀ a, Integrable (fun x ↦ M.llr a x * M.postDensity a x) M.domMeasure
  /-- Integrability of the tilted post-change exponential for every `θ : ℝ`. -/
  integrable_exp_mul_postDensity :
    ∀ a θ, Integrable (fun x ↦ Real.exp (θ * (M.llr a x - M.klDiv a)) * M.postDensity a x)
      M.domMeasure
  /-- Cumulant generating function bound under the post-change measure. -/
  log_mgf_le :
    ∀ a θ, Real.log (∫ x, Real.exp (θ * (M.llr a x - M.klDiv a)) * M.postDensity a x
      ∂M.domMeasure) ≤ v / 2 * θ ^ 2

/-- Two-sided $v$-sub-Gaussian log-likelihood ratio regularity under both post-change and
pre-change densities. -/
structure HasTwoSidedSubgaussianLLR {α : Type*} [MeasurableSpace α] {K : ℕ}
    (M : BanditQCDModel α K) (v : ℝ) : Prop extends HasSubgaussianLLR M v where
  /-- Integrability of `M.llr a * M.preDensity a` with respect to `M.domMeasure`. -/
  integrable_llr_mul_preDensity :
    ∀ a, Integrable (fun x ↦ M.llr a x * M.preDensity a x) M.domMeasure
  /-- Integrability of the tilted pre-change exponential for every `θ : ℝ`. -/
  integrable_exp_mul_preDensity :
    ∀ a θ, Integrable (fun x ↦ Real.exp (θ * (M.llr a x - (-M.revKlDiv a))) * M.preDensity a x)
      M.domMeasure
  /-- Cumulant generating function bound under the pre-change measure. -/
  log_mgf_pre_le :
    ∀ a θ, Real.log (∫ x, Real.exp (θ * (M.llr a x - (-M.revKlDiv a))) * M.preDensity a x
      ∂M.domMeasure) ≤ v / 2 * θ ^ 2

section SubgaussianLemmas

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
  simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)

private lemma one_add_sq_div_two_le_exp_avg (u : ℝ) :
    1 + u ^ 2 / 2 ≤ (Real.exp u + Real.exp (-u)) / 2 := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → 1 + t ^ 2 / 2 ≤ (Real.exp t + Real.exp (-t)) / 2 by
    rcases le_total 0 u with hu | hu
    · exact hnonneg u hu
    · simpa [add_comm] using hnonneg (-u) (neg_nonneg.mpr hu)
  let g : ℝ → ℝ := fun t ↦ (Real.exp t - Real.exp (-t)) / 2 - t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ((Real.exp t + Real.exp (-t)) / 2 - 1) t := fun t ↦
    (((Real.hasDerivAt_exp t).sub (hasDerivAt_exp_neg t)).div_const 2 |>.sub
      (hasDerivAt_id t)).congr_deriv (by ring)
  have hg_mono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hg_deriv t).differentiableAt) fun t ↦ ?_
    rw [(hg_deriv t).deriv]
    have hsq : 0 ≤ (Real.exp (t / 2) - Real.exp (-t / 2)) ^ 2 := sq_nonneg _
    have hsum : t / 2 + -t / 2 = 0 := by ring
    have hexp : Real.exp (t / 2) * Real.exp (-t / 2) = 1 := by
      rw [← Real.exp_add, hsum, Real.exp_zero]
    have hpow1 : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add, add_halves]
    have hpow2 : Real.exp (-t / 2) ^ 2 = Real.exp (-t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linarith
  let h : ℝ → ℝ := fun t ↦ (Real.exp t + Real.exp (-t)) / 2 - (1 + t ^ 2 / 2)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (g t) t := fun t ↦
    (((Real.hasDerivAt_exp t).add (hasDerivAt_exp_neg t)).div_const 2 |>.sub
      ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv
      (by dsimp only [g]; ring)
  have hh_mono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh_deriv t).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    simpa [g] using hg_mono ht.le
  intro t ht
  have hle : h 0 ≤ h t := hh_mono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [h, neg_zero, Real.exp_zero] at hle
  linarith

private lemma exp_le_one_add_id_add_sq_mul_one_add_exp (y : ℝ) :
    Real.exp y ≤ 1 + y + y ^ 2 * (1 + Real.exp y) := by
  by_cases hy : y ≤ 1
  · by_cases hy1 : -1 ≤ y
    · have hquad := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨hy1, hy⟩))).2
      have hnn : 0 ≤ y ^ 2 * Real.exp y := by positivity
      linarith
    · push Not at hy1
      have hexp : Real.exp y ≤ 1 / 2 :=
        (Real.exp_le_exp.mpr hy1.le).trans Real.exp_neg_one_lt_half.le
      have hpoly : (3 : ℝ) / 4 ≤ 1 + y + y ^ 2 := by nlinarith
      have hnn : 0 ≤ y ^ 2 * Real.exp y := by positivity
      linarith
  · push Not at hy
    have hy2 : 1 ≤ y ^ 2 := by nlinarith
    have hmul : Real.exp y ≤ y ^ 2 * Real.exp y := by nlinarith [Real.exp_nonneg y]
    have hnn : 0 ≤ y ^ 2 := sq_nonneg y
    linarith

variable {α : Type*} [MeasurableSpace α] {K : ℕ} {M : BanditQCDModel α K} {v : ℝ}

/-- Moment-generating function bound for the centered log-likelihood ratio under
`M.postMeasure a`. -/
theorem HasSubgaussianLLR.exp_mgf_postMeasure_le (h : HasSubgaussianLLR M v) (a : Fin K)
    (θ : ℝ) :
    ∫ x, Real.exp (θ * (M.llr a x - M.klDiv a)) ∂(M.postMeasure a) ≤
      Real.exp (v / 2 * θ ^ 2) := by
  have hint_post :
      Integrable (fun x ↦ Real.exp (θ * (M.llr a x - M.klDiv a))) (M.postMeasure a) := by
    rw [M.postMeasure_def,
      TauCeti.Probability.integrable_withDensity_ofReal_iff
        (M.measurable_postDensity a).aemeasurable (ae_of_all _ (M.nonneg_postDensity a))]
    convert h.integrable_exp_mul_postDensity a θ using 2 with x
    rw [smul_eq_mul, mul_comm]
  have heq : ∫ x, Real.exp (θ * (M.llr a x - M.klDiv a)) ∂(M.postMeasure a) =
      ∫ x, Real.exp (θ * (M.llr a x - M.klDiv a)) * M.postDensity a x ∂M.domMeasure := by
    rw [M.postMeasure_def,
      TauCeti.Probability.integral_withDensity_ofReal (M.measurable_postDensity a).aemeasurable
        (ae_of_all _ (M.nonneg_postDensity a))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [smul_eq_mul, mul_comm]
  have hpos : 0 < ∫ x, Real.exp (θ * (M.llr a x - M.klDiv a)) ∂(M.postMeasure a) :=
    integral_exp_pos hint_post
  rw [heq] at hpos ⊢; rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (h.log_mgf_le a θ)

/-- Bridge from `HasSubgaussianLLR` to Mathlib's `ProbabilityTheory.HasSubgaussianMGF`. -/
theorem HasSubgaussianLLR.hasSubgaussianMGF_postMeasure (h : HasSubgaussianLLR M v) (a : Fin K) :
    ProbabilityTheory.HasSubgaussianMGF (fun x ↦ M.llr a x - M.klDiv a) ⟨v, h.nonneg_v⟩
      (M.postMeasure a) where
  integrable_exp_mul θ := by
    rw [M.postMeasure_def,
      TauCeti.Probability.integrable_withDensity_ofReal_iff
        (M.measurable_postDensity a).aemeasurable (ae_of_all _ (M.nonneg_postDensity a))]
    convert h.integrable_exp_mul_postDensity a θ using 2 with x
    rw [smul_eq_mul, mul_comm]
  mgf_le θ := by
    change ∫ x, Real.exp (θ * (M.llr a x - M.klDiv a)) ∂M.postMeasure a ≤
      Real.exp (v * θ ^ 2 / 2)
    exact (h.exp_mgf_postMeasure_le a θ).trans_eq (congrArg Real.exp (by ring))

/-- Square-integrability of `M.llr a` under `M.postMeasure a`. -/
theorem HasSubgaussianLLR.integrable_sq_postMeasure (h : HasSubgaussianLLR M v) (a : Fin K) :
    Integrable (fun x ↦ (M.llr a x) ^ 2) (M.postMeasure a) := by
  have hmem : MemLp (fun x ↦ M.llr a x - M.klDiv a) 2 (M.postMeasure a) :=
    (h.hasSubgaussianMGF_postMeasure a).memLp 2
  have heq : (fun x ↦ M.llr a x - M.klDiv a) + (fun _ ↦ M.klDiv a) = M.llr a := by ext x; simp
  have hmem_llr : MemLp (M.llr a) 2 (M.postMeasure a) := heq ▸ hmem.add (memLp_const _)
  exact (memLp_two_iff_integrable_sq hmem_llr.aestronglyMeasurable).mp hmem_llr

/-- Centered second-moment bound
$\mathbb{E}_{a,1}[(\mathrm{LLR}(a, X) - D(f_{a,1}\,\|\,f_{a,0}))^2] \le v$. -/
theorem HasSubgaussianLLR.integral_llr_sub_klDiv_sq_postMeasure_le (h : HasSubgaussianLLR M v)
    (a : Fin K) :
    ∫ x, (M.llr a x - M.klDiv a) ^ 2 ∂(M.postMeasure a) ≤ v := by
  let P₁ := M.postMeasure a
  let Z : α → ℝ := fun x ↦ M.llr a x - M.klDiv a
  have hZ_subG := h.hasSubgaussianMGF_postMeasure a
  have hZ_sq_int : Integrable (fun x ↦ (Z x) ^ 2) P₁ :=
    (memLp_two_iff_integrable_sq (hZ_subG.memLp 2).aestronglyMeasurable).mp (hZ_subG.memLp 2)
  have hbound : ∀ t : ℝ, 0 < t →
      ∫ x, (Z x) ^ 2 ∂P₁ ≤ 2 * (t⁻¹ • (Real.exp (v / 2 * (0 + t)) - Real.exp (v / 2 * 0))) := by
    intro t ht
    let s := Real.sqrt t
    have hs_sq : s ^ 2 = t := Real.sq_sqrt ht.le
    have hpt : ∀ x, 1 + t / 2 * (Z x) ^ 2 ≤
        (Real.exp (s * Z x) + Real.exp ((-s) * Z x)) / 2 := by
      intro x
      have hsq : (s * Z x) ^ 2 / 2 = t / 2 * (Z x) ^ 2 := by
        calc (s * Z x) ^ 2 / 2 = s ^ 2 * (Z x) ^ 2 / 2 := by ring
          _ = t * (Z x) ^ 2 / 2 := by rw [hs_sq]
          _ = t / 2 * (Z x) ^ 2 := by ring
      simpa [hsq, neg_mul] using one_add_sq_div_two_le_exp_avg (s * Z x)
    have hint_le := integral_mono ((integrable_const 1).add (hZ_sq_int.const_mul (t / 2)))
      (((hZ_subG.integrable_exp_mul s).add (hZ_subG.integrable_exp_mul (-s))).div_const 2) hpt
    have hlhs : ∫ x, (1 + t / 2 * (Z x) ^ 2) ∂P₁ = 1 + t / 2 * ∫ x, (Z x) ^ 2 ∂P₁ := by
      rw [integral_add (integrable_const 1) (hZ_sq_int.const_mul (t / 2)),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    have hrhs : ∫ x, (Real.exp (s * Z x) + Real.exp ((-s) * Z x)) / 2 ∂P₁ ≤
        Real.exp (v / 2 * t) := by
      rw [integral_div, integral_add (hZ_subG.integrable_exp_mul s)
        (hZ_subG.integrable_exp_mul (-s))]
      have hm1 := h.exp_mgf_postMeasure_le a s
      have hm2 := h.exp_mgf_postMeasure_le a (-s)
      rw [show v / 2 * s ^ 2 = v / 2 * t by rw [hs_sq]] at hm1
      rw [show v / 2 * (-s) ^ 2 = v / 2 * t by rw [neg_sq, hs_sq]] at hm2
      linarith
    have hcomb : 1 + t / 2 * ∫ x, (Z x) ^ 2 ∂P₁ ≤ Real.exp (v / 2 * t) :=
      hlhs.symm.trans_le (hint_le.trans hrhs)
    rw [smul_eq_mul, zero_add, mul_zero, Real.exp_zero]
    have hmul : t * ∫ x, (Z x) ^ 2 ∂P₁ ≤ 2 * (Real.exp (v / 2 * t) - 1) := by linarith
    calc ∫ x, (Z x) ^ 2 ∂P₁ = t⁻¹ * (t * ∫ x, (Z x) ^ 2 ∂P₁) := by
          rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
      _ ≤ t⁻¹ * (2 * (Real.exp (v / 2 * t) - 1)) := by gcongr
      _ = 2 * (t⁻¹ * (Real.exp (v / 2 * t) - 1)) := by ring
  have hderiv : HasDerivAt (fun u : ℝ ↦ Real.exp (v / 2 * u)) (v / 2) 0 := by
    have hlin : HasDerivAt (fun u : ℝ ↦ v / 2 * u) (v / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (v / 2)
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (v / 2 * 0)).comp (0 : ℝ) hlin
  have htend : Tendsto
      (fun t : ℝ ↦ 2 * (t⁻¹ • (Real.exp (v / 2 * (0 + t)) - Real.exp (v / 2 * 0))))
      (𝓝[>] (0 : ℝ)) (𝓝 v) := by
    simpa [two_mul] using hderiv.tendsto_slope_zero_right.const_mul 2
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ hbound t ht)

/-- Second-moment bound
$\mathbb{E}_{a,1}[\mathrm{LLR}(a, X)^2] \le v + D(f_{a,1}\,\|\,f_{a,0})^2$. -/
theorem HasSubgaussianLLR.integral_sq_postMeasure_le (h : HasSubgaussianLLR M v) (a : Fin K) :
    ∫ x, (M.llr a x) ^ 2 ∂(M.postMeasure a) ≤ v + (M.klDiv a) ^ 2 := by
  let P₁ := M.postMeasure a
  let μ₁ := M.klDiv a
  let Z : α → ℝ := fun x ↦ M.llr a x - μ₁
  have hZ_subG := h.hasSubgaussianMGF_postMeasure a
  have hZ_int : Integrable Z P₁ := hZ_subG.integrable
  have hZ_sq_int : Integrable (fun x ↦ (Z x) ^ 2) P₁ :=
    (memLp_two_iff_integrable_sq (hZ_subG.memLp 2).aestronglyMeasurable).mp (hZ_subG.memLp 2)
  have hllr_int : Integrable (M.llr a) P₁ := by
    dsimp only [P₁]
    rw [M.postMeasure_def,
      TauCeti.Probability.integrable_withDensity_ofReal_iff
        (M.measurable_postDensity a).aemeasurable (ae_of_all _ (M.nonneg_postDensity a))]
    convert h.integrable_llr_mul_postDensity a using 2 with x
    rw [smul_eq_mul, mul_comm]
  have hZ_mean : ∫ x, Z x ∂P₁ = 0 := by
    dsimp only [Z, μ₁, P₁]
    rw [integral_sub hllr_int (integrable_const (M.klDiv a)), ← M.klDiv_eq_integral_postMeasure a,
      integral_const, probReal_univ, one_smul, sub_self]
  have hexpand : (fun x ↦ (M.llr a x) ^ 2) =
      fun x ↦ ((Z x) ^ 2 + 2 * μ₁ * Z x) + μ₁ ^ 2 := by
    ext x; dsimp only [Z]; ring
  have heq : (∫ x, (M.llr a x) ^ 2 ∂P₁) = (∫ x, (Z x) ^ 2 ∂P₁) + μ₁ ^ 2 := by
    rw [hexpand,
      integral_add (f := fun x ↦ (Z x) ^ 2 + 2 * μ₁ * Z x) (g := fun _ ↦ μ₁ ^ 2)
        (hZ_sq_int.add (hZ_int.const_mul (2 * μ₁))) (integrable_const (μ₁ ^ 2)),
      integral_add (f := fun x ↦ (Z x) ^ 2) (g := fun x ↦ 2 * μ₁ * Z x)
        hZ_sq_int (hZ_int.const_mul (2 * μ₁)),
      integral_const_mul, hZ_mean, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  have hvar := h.integral_llr_sub_klDiv_sq_postMeasure_le a
  change (∫ x, (M.llr a x) ^ 2 ∂P₁) ≤ v + μ₁ ^ 2
  linarith

private lemma integrable_llr_mul_preDensity_of_hasSubgaussianLLR (h : HasSubgaussianLLR M v)
    (a : Fin K) :
    Integrable (fun x ↦ M.llr a x * M.preDensity a x) M.domMeasure := by
  refine ((M.integrable_postDensity a).add
    ((h.integrable_exp_mul_postDensity a (-2)).const_mul (Real.exp (-2 * M.klDiv a)))).mono'
    ((M.measurable_llr a).mul (M.measurable_preDensity a)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (M.nonneg_preDensity a x)]
  have habs : |M.llr a x| ≤ Real.exp (M.llr a x) + Real.exp (-M.llr a x) := by
    rcases le_total 0 (M.llr a x) with hl | hl
    · rw [abs_of_nonneg hl]
      linarith [Real.add_one_le_exp (M.llr a x), Real.exp_nonneg (-M.llr a x)]
    · rw [abs_of_nonpos hl]
      linarith [Real.add_one_le_exp (-M.llr a x), Real.exp_nonneg (M.llr a x)]
  have hexp_eq : Real.exp (-2 * M.klDiv a) *
      (Real.exp ((-2) * (M.llr a x - M.klDiv a)) * M.postDensity a x) =
      Real.exp (-M.llr a x) * M.preDensity a x := by
    rw [← M.exp_llr_mul_preDensity a x]
    calc Real.exp (-2 * M.klDiv a) *
          (Real.exp ((-2) * (M.llr a x - M.klDiv a)) * (Real.exp (M.llr a x) * M.preDensity a x))
        = (Real.exp (-2 * M.klDiv a) * Real.exp ((-2) * (M.llr a x - M.klDiv a)) *
            Real.exp (M.llr a x)) * M.preDensity a x := by ring
      _ = Real.exp (-M.llr a x) * M.preDensity a x := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  calc |M.llr a x| * M.preDensity a x
      ≤ (Real.exp (M.llr a x) + Real.exp (-M.llr a x)) * M.preDensity a x :=
        mul_le_mul_of_nonneg_right habs (M.nonneg_preDensity a x)
    _ = M.postDensity a x + Real.exp (-2 * M.klDiv a) *
          (Real.exp ((-2) * (M.llr a x - M.klDiv a)) * M.postDensity a x) := by
        rw [add_mul, M.exp_llr_mul_preDensity a x, hexp_eq]

/-- Under `HasSubgaussianLLR M v`, the reverse KL divergence `M.revKlDiv a` is strictly positive. -/
theorem HasSubgaussianLLR.revKlDiv_pos (h : HasSubgaussianLLR M v) (a : Fin K) :
    0 < M.revKlDiv a := by
  have hint_pre_mul := integrable_llr_mul_preDensity_of_hasSubgaussianLLR h a
  have hint_pre_llr : Integrable (MeasureTheory.llr (M.preMeasure a) (M.postMeasure a))
      (M.preMeasure a) := by
    have hneg : MeasureTheory.llr (M.preMeasure a) (M.postMeasure a) =ᵐ[M.preMeasure a]
        fun x ↦ -M.llr a x := by
      filter_upwards [MeasureTheory.neg_llr (M.preMeasure_absolutelyContinuous_postMeasure a),
        M.llr_ae_eq_measureTheory_llr_preMeasure a] with x h1 h2
      rw [Pi.neg_apply] at h1
      exact neg_eq_iff_eq_neg.mp (h1.trans h2.symm)
    rw [integrable_congr hneg, M.preMeasure_def,
      TauCeti.Probability.integrable_withDensity_ofReal_iff
        (M.measurable_preDensity a).aemeasurable (ae_of_all _ (M.nonneg_preDensity a))]
    exact hint_pre_mul.neg.congr (ae_of_all _ fun x ↦ by
      dsimp only [Pi.neg_apply]; rw [smul_eq_mul]; ring)
  have hne : M.preMeasure a ≠ M.postMeasure a := by
    intro heq
    have hkl0 : M.klDiv a = 0 := by
      rw [M.klDiv_eq_toReal_klDiv a, heq, InformationTheory.klDiv_self, ENNReal.toReal_zero]
    exact (h.klDiv_pos a).ne' hkl0
  have hkl_ne_zero : InformationTheory.klDiv (M.preMeasure a) (M.postMeasure a) ≠ 0 := by
    rwa [ne_eq, InformationTheory.klDiv_eq_zero_iff]
  have hkl_ne_top : InformationTheory.klDiv (M.preMeasure a) (M.postMeasure a) ≠ ⊤ :=
    InformationTheory.klDiv_ne_top (M.preMeasure_absolutelyContinuous_postMeasure a) hint_pre_llr
  rw [M.revKlDiv_eq_toReal_klDiv a]
  exact ENNReal.toReal_pos hkl_ne_zero hkl_ne_top

private lemma integrable_exp_preDensity_of_hasSubgaussianLLR (h : HasSubgaussianLLR M v)
    (a : Fin K) (s : ℝ) :
    Integrable (fun x ↦ Real.exp (s * (M.llr a x - (-M.revKlDiv a))) * M.preDensity a x)
      M.domMeasure := by
  have hpt : (fun x ↦ Real.exp (s * (M.llr a x - (-M.revKlDiv a))) * M.preDensity a x) =
      fun x ↦ Real.exp ((s - 1) * M.klDiv a + s * M.revKlDiv a) *
        (Real.exp ((s - 1) * (M.llr a x - M.klDiv a)) * M.postDensity a x) := by
    ext x
    rw [← M.exp_llr_mul_preDensity a x]
    calc Real.exp (s * (M.llr a x - (-M.revKlDiv a))) * M.preDensity a x
        = (Real.exp ((s - 1) * M.klDiv a + s * M.revKlDiv a) *
            Real.exp ((s - 1) * (M.llr a x - M.klDiv a)) * Real.exp (M.llr a x)) *
            M.preDensity a x := by
          congr 1; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ = Real.exp ((s - 1) * M.klDiv a + s * M.revKlDiv a) *
            (Real.exp ((s - 1) * (M.llr a x - M.klDiv a)) *
              (Real.exp (M.llr a x) * M.preDensity a x)) := by ring
  rw [hpt]
  exact (h.integrable_exp_mul_postDensity a (s - 1)).const_mul _

private lemma integrable_exp_preMeasure_of_hasSubgaussianLLR (h : HasSubgaussianLLR M v)
    (a : Fin K) (s : ℝ) :
    Integrable (fun x ↦ Real.exp (s * (M.llr a x - (-M.revKlDiv a)))) (M.preMeasure a) := by
  rw [M.preMeasure_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (M.measurable_preDensity a).aemeasurable (ae_of_all _ (M.nonneg_preDensity a))]
  convert integrable_exp_preDensity_of_hasSubgaussianLLR h a s using 2 with x
  rw [smul_eq_mul, mul_comm]

private lemma integral_exp_preMeasure_eq_dom (M : BanditQCDModel α K) (a : Fin K) (s : ℝ) :
    ∫ x, Real.exp (s * (M.llr a x - (-M.revKlDiv a))) ∂(M.preMeasure a) =
      ∫ x, Real.exp (s * (M.llr a x - (-M.revKlDiv a))) * M.preDensity a x ∂M.domMeasure := by
  rw [M.preMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal (M.measurable_preDensity a).aemeasurable
      (ae_of_all _ (M.nonneg_preDensity a))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm]

private lemma integral_exp_preMeasure_le_of_hasSubgaussianLLR (h : HasSubgaussianLLR M v)
    (a : Fin K) (s : ℝ) :
    ∫ x, Real.exp (s * (M.llr a x - (-M.revKlDiv a))) ∂(M.preMeasure a) ≤
      Real.exp ((s - 1) * M.klDiv a + s * M.revKlDiv a + v / 2 * (s - 1) ^ 2) := by
  rw [integral_exp_preMeasure_eq_dom M a s]
  have hpt : (fun x ↦ Real.exp (s * (M.llr a x - (-M.revKlDiv a))) * M.preDensity a x) =
      fun x ↦ Real.exp ((s - 1) * M.klDiv a + s * M.revKlDiv a) *
        (Real.exp ((s - 1) * (M.llr a x - M.klDiv a)) * M.postDensity a x) := by
    ext x
    rw [← M.exp_llr_mul_preDensity a x]
    calc Real.exp (s * (M.llr a x - (-M.revKlDiv a))) * M.preDensity a x
        = (Real.exp ((s - 1) * M.klDiv a + s * M.revKlDiv a) *
            Real.exp ((s - 1) * (M.llr a x - M.klDiv a)) * Real.exp (M.llr a x)) *
            M.preDensity a x := by
          congr 1; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ = Real.exp ((s - 1) * M.klDiv a + s * M.revKlDiv a) *
            (Real.exp ((s - 1) * (M.llr a x - M.klDiv a)) *
              (Real.exp (M.llr a x) * M.preDensity a x)) := by ring
  rw [hpt, integral_const_mul]
  have hpost_eq : ∫ x, Real.exp ((s - 1) * (M.llr a x - M.klDiv a)) * M.postDensity a x
      ∂M.domMeasure = ∫ x, Real.exp ((s - 1) * (M.llr a x - M.klDiv a)) ∂(M.postMeasure a) := by
    rw [M.postMeasure_def,
      TauCeti.Probability.integral_withDensity_ofReal (M.measurable_postDensity a).aemeasurable
        (ae_of_all _ (M.nonneg_postDensity a))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [smul_eq_mul, mul_comm]
  rw [hpost_eq, Real.exp_add ((s - 1) * M.klDiv a + s * M.revKlDiv a)]
  exact mul_le_mul_of_nonneg_left (h.exp_mgf_postMeasure_le a (s - 1)) (Real.exp_nonneg _)

/-- Change-of-measure construction showing that one-sided sub-Gaussian LLR regularity implies
two-sided sub-Gaussian LLR regularity for an explicit enlarged variance proxy `v' ≥ v`. -/
theorem HasSubgaussianLLR.exists_twoSidedSubgaussianLLR (h : HasSubgaussianLLR M v) :
    ∃ v' ≥ v, HasTwoSidedSubgaussianLLR M v' := by
  let B : Fin K → ℝ := fun a ↦
    Real.exp ((1 / 2) * M.klDiv a + (3 / 2) * M.revKlDiv a + v / 2 * (25 / 4))
  let term : Fin K → ℝ := fun a ↦ 8 * B a + 12 * M.klDiv a + 4 * M.revKlDiv a + 9 * v
  let v' : ℝ := v + ∑ a : Fin K, term a
  have hterm_nn : ∀ a : Fin K, 0 ≤ term a := fun a ↦ by
    have := (h.klDiv_pos a).le; have := (h.revKlDiv_pos a).le; have := h.nonneg_v
    have : 0 ≤ B a := Real.exp_nonneg _; dsimp only [term]; positivity
  have hv'_ge : v ≤ v' := le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ hterm_nn a)
  have hterm_le : ∀ a : Fin K, term a ≤ v' := fun a ↦ by
    have := Finset.single_le_sum (fun b _ ↦ hterm_nn b) (Finset.mem_univ a)
    linarith [h.nonneg_v]
  refine ⟨v', hv'_ge, {
    toHasSubgaussianLLR := {
      nonneg_v := h.nonneg_v.trans hv'_ge, klDiv_pos := h.klDiv_pos,
      integrable_llr_mul_postDensity := h.integrable_llr_mul_postDensity,
      integrable_exp_mul_postDensity := h.integrable_exp_mul_postDensity,
      log_mgf_le := fun a θ ↦ (h.log_mgf_le a θ).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv'_ge (by norm_num))
          (sq_nonneg θ)) },
    integrable_llr_mul_preDensity := integrable_llr_mul_preDensity_of_hasSubgaussianLLR h,
    integrable_exp_mul_preDensity := integrable_exp_preDensity_of_hasSubgaussianLLR h,
    log_mgf_pre_le := ?_ }⟩
  intro a θ
  let P₀ := M.preMeasure a
  let W : α → ℝ := fun x ↦ M.llr a x - (-M.revKlDiv a)
  have hint_pre_exp := integrable_exp_preMeasure_of_hasSubgaussianLLR h a θ
  have hpos_int : 0 < ∫ x, Real.exp (θ * W x) * M.preDensity a x ∂M.domMeasure := by
    rw [← integral_exp_preMeasure_eq_dom M a θ]; exact integral_exp_pos hint_pre_exp
  by_cases hθ : |θ| ≤ 1 / 2
  · have hs_bound : ∀ s : ℝ, -3 / 2 ≤ s → s ≤ 3 / 2 → ∫ x, Real.exp (s * W x) ∂P₀ ≤ B a := by
      intro s hs1 hs2
      refine (integral_exp_preMeasure_le_of_hasSubgaussianLLR h a s).trans (Real.exp_le_exp.mpr ?_)
      have hkl := (h.klDiv_pos a).le; have hrev := (h.revKlDiv_pos a).le; have hv := h.nonneg_v
      have h1 : (s - 1) * M.klDiv a ≤ (1 / 2) * M.klDiv a :=
        mul_le_mul_of_nonneg_right (by linarith) hkl
      have h2 : s * M.revKlDiv a ≤ (3 / 2) * M.revKlDiv a :=
        mul_le_mul_of_nonneg_right hs2 hrev
      have h3 : v / 2 * (s - 1) ^ 2 ≤ v / 2 * (25 / 4) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith
    have hθ_lo : -(1 / 2) ≤ θ := (abs_le.mp hθ).1
    have hθ_hi : θ ≤ 1 / 2 := (abs_le.mp hθ).2
    have hB1 := hs_bound 1 (by norm_num) (by norm_num)
    have hB2 := hs_bound (-1) (by norm_num) (by norm_num)
    have hB3 := hs_bound (θ + 1) (by linarith) (by linarith)
    have hB4 := hs_bound (θ - 1) (by linarith) (by linarith)
    have hint_s : ∀ s : ℝ, Integrable (fun x ↦ Real.exp (s * W x)) P₀ :=
      integrable_exp_preMeasure_of_hasSubgaussianLLR h a
    have hW_int_P₀ : Integrable W P₀ := by
      refine ((hint_s 1).add (hint_s (-1))).mono'
        ((M.measurable_llr a).add measurable_const).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
      rcases le_total 0 (W x) with hw | hw
      · rw [abs_of_nonneg hw]; have h1 := Real.add_one_le_exp (W x)
        have h2 : 0 ≤ Real.exp ((-1) * W x) := Real.exp_nonneg _; rw [one_mul]; linarith
      · rw [abs_of_nonpos hw]; have h1 := Real.add_one_le_exp (-W x)
        have h2 : 0 ≤ Real.exp (1 * W x) := Real.exp_nonneg _; rw [neg_one_mul]; linarith
    have hW_mean : ∫ x, W x ∂P₀ = 0 := by
      have hllr_int_P₀ : Integrable (M.llr a) P₀ := by
        have heq : (fun x ↦ W x - M.revKlDiv a) = M.llr a := by ext x; dsimp only [W]; ring
        exact heq ▸ hW_int_P₀.sub (integrable_const (M.revKlDiv a))
      dsimp only [W, P₀]; simp_rw [sub_neg_eq_add]
      rw [integral_add hllr_int_P₀ (integrable_const (M.revKlDiv a)), integral_const,
        probReal_univ, one_smul, M.revKlDiv_eq_integral_preMeasure a, integral_neg, add_neg_cancel]
    have hquad_dom : ∀ x, (W x) ^ 2 * (1 + Real.exp (θ * W x)) ≤
        Real.exp (1 * W x) + Real.exp ((-1) * W x) +
          Real.exp ((θ + 1) * W x) + Real.exp ((θ - 1) * W x) := by
      intro x
      have hsq : (W x) ^ 2 ≤ Real.exp (1 * W x) + Real.exp ((-1) * W x) := by
        have := one_add_sq_div_two_le_exp_avg (W x); rw [one_mul, neg_one_mul]; linarith
      calc (W x) ^ 2 * (1 + Real.exp (θ * W x))
          ≤ (Real.exp (1 * W x) + Real.exp ((-1) * W x)) * (1 + Real.exp (θ * W x)) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = Real.exp (1 * W x) + Real.exp ((-1) * W x) +
              Real.exp (1 * W x) * Real.exp (θ * W x) +
              Real.exp ((-1) * W x) * Real.exp (θ * W x) := by ring
        _ = Real.exp (1 * W x) + Real.exp ((-1) * W x) +
              Real.exp ((θ + 1) * W x) + Real.exp ((θ - 1) * W x) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2 <;> ring_nf
    have hquad_int : Integrable (fun x ↦ (W x) ^ 2 * (1 + Real.exp (θ * W x))) P₀ := by
      refine (((hint_s 1).add (hint_s (-1))).add (hint_s (θ + 1))).add (hint_s (θ - 1)) |>.mono'
        (((M.measurable_llr a).add measurable_const).pow_const 2 |>.mul
          (measurable_const.add ((measurable_const.mul ((M.measurable_llr a).add
            measurable_const)).exp))).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simpa only [Pi.add_apply, add_assoc] using hquad_dom x
    have hquad_int_le : ∫ x, (W x) ^ 2 * (1 + Real.exp (θ * W x)) ∂P₀ ≤ 4 * B a := by
      have hint_sum := integral_mono hquad_int
        ((((hint_s 1).add (hint_s (-1))).add (hint_s (θ + 1))).add (hint_s (θ - 1)))
        (fun x ↦ by simpa only [Pi.add_apply, add_assoc] using hquad_dom x)
      have hadd := integral_add
        (f := fun x ↦ Real.exp (1 * W x) + Real.exp ((-1) * W x) + Real.exp ((θ + 1) * W x))
        (g := fun x ↦ Real.exp ((θ - 1) * W x))
        (((hint_s 1).add (hint_s (-1))).add (hint_s (θ + 1))) (hint_s (θ - 1))
      rw [integral_add
          (f := fun x ↦ Real.exp (1 * W x) + Real.exp ((-1) * W x))
          (g := fun x ↦ Real.exp ((θ + 1) * W x))
          ((hint_s 1).add (hint_s (-1))) (hint_s (θ + 1)),
        integral_add (f := fun x ↦ Real.exp (1 * W x)) (g := fun x ↦ Real.exp ((-1) * W x))
          (hint_s 1) (hint_s (-1))] at hadd
      change ∫ x, (W x) ^ 2 * (1 + Real.exp (θ * W x)) ∂P₀ ≤
        ∫ x, (Real.exp (1 * W x) + Real.exp ((-1) * W x) + Real.exp ((θ + 1) * W x)) +
          Real.exp ((θ - 1) * W x) ∂P₀ at hint_sum
      rw [hadd] at hint_sum; linarith
    have hint_exp_le : ∫ x, Real.exp (θ * W x) ∂P₀ ≤ 1 + 4 * B a * θ ^ 2 := by
      have hm := integral_mono hint_pre_exp
        (((integrable_const 1).add (hW_int_P₀.const_mul θ)).add (hquad_int.const_mul (θ ^ 2)))
        (fun x ↦ by simpa only [Pi.add_apply, mul_pow, mul_assoc] using
          exp_le_one_add_id_add_sq_mul_one_add_exp (θ * W x))
      have hadd := integral_add
        (f := fun x ↦ (1 : ℝ) + θ * W x)
        (g := fun x ↦ θ ^ 2 * ((W x) ^ 2 * (1 + Real.exp (θ * W x))))
        ((integrable_const 1).add (hW_int_P₀.const_mul θ)) (hquad_int.const_mul (θ ^ 2))
      rw [integral_add (f := fun _ : α ↦ (1 : ℝ)) (g := fun x ↦ θ * W x)
          (integrable_const 1) (hW_int_P₀.const_mul θ),
        integral_const, probReal_univ, one_smul, integral_const_mul, hW_mean, mul_zero, add_zero,
        integral_const_mul] at hadd
      change ∫ x, Real.exp (θ * W x) ∂P₀ ≤
        ∫ x, ((1 : ℝ) + θ * W x) + θ ^ 2 * ((W x) ^ 2 * (1 + Real.exp (θ * W x))) ∂P₀ at hm
      rw [hadd] at hm; nlinarith [sq_nonneg θ]
    have hlog_le : Real.log (∫ x, Real.exp (θ * W x) * M.preDensity a x ∂M.domMeasure) ≤
        4 * B a * θ ^ 2 := by
      rw [← integral_exp_preMeasure_eq_dom M a θ]
      exact (Real.log_le_log (integral_exp_pos hint_pre_exp) hint_exp_le).trans
        ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
    have hBa_le : 8 * B a ≤ v' := by
      have := hterm_le a; dsimp only [term] at this
      have := (h.klDiv_pos a).le; have := (h.revKlDiv_pos a).le; have := h.nonneg_v; linarith
    calc Real.log (∫ x, Real.exp (θ * W x) * M.preDensity a x ∂M.domMeasure)
        ≤ 4 * B a * θ ^ 2 := hlog_le
      _ = (8 * B a) / 2 * θ ^ 2 := by ring
      _ ≤ v' / 2 * θ ^ 2 := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hBa_le (by norm_num)) (sq_nonneg θ)
  · push Not at hθ
    have hlog_pre : Real.log (∫ x, Real.exp (θ * W x) * M.preDensity a x ∂M.domMeasure) ≤
        (θ - 1) * M.klDiv a + θ * M.revKlDiv a + v / 2 * (θ - 1) ^ 2 := by
      rw [← integral_exp_preMeasure_eq_dom M a θ]
      exact (Real.log_le_log (integral_exp_pos hint_pre_exp)
        (integral_exp_preMeasure_le_of_hasSubgaussianLLR h a θ)).trans_eq (Real.log_exp _)
    have habs_le_sq : |θ| ≤ 2 * θ ^ 2 := by
      have : |θ| ^ 2 = θ ^ 2 := sq_abs θ; nlinarith [lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hθ]
    have hθ1_le : θ - 1 ≤ 6 * θ ^ 2 := by linarith [le_abs_self θ]
    have hθ_le : θ ≤ 2 * θ ^ 2 := (le_abs_self θ).trans habs_le_sq
    have hθ1_sq : (θ - 1) ^ 2 ≤ 9 * θ ^ 2 := by
      have habs1 : |θ - 1| ≤ 3 * |θ| := by
        calc |θ - 1| ≤ |θ| + |1| := abs_sub θ 1
          _ = |θ| + 1 := by norm_num
          _ ≤ 3 * |θ| := by linarith
      calc (θ - 1) ^ 2 = |θ - 1| ^ 2 := (sq_abs _).symm
        _ ≤ (3 * |θ|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs1 2
        _ = 9 * |θ| ^ 2 := by ring
        _ = 9 * θ ^ 2 := by rw [sq_abs]
    have hkl := (h.klDiv_pos a).le; have hrev := (h.revKlDiv_pos a).le; have hv := h.nonneg_v
    have hcoeff_le : 12 * M.klDiv a + 4 * M.revKlDiv a + 9 * v ≤ v' := by
      have := hterm_le a; dsimp only [term] at this; have : 0 ≤ B a := Real.exp_nonneg _; linarith
    calc Real.log (∫ x, Real.exp (θ * W x) * M.preDensity a x ∂M.domMeasure)
        ≤ (θ - 1) * M.klDiv a + θ * M.revKlDiv a + v / 2 * (θ - 1) ^ 2 := hlog_pre
      _ ≤ (6 * θ ^ 2) * M.klDiv a + (2 * θ ^ 2) * M.revKlDiv a + v / 2 * (9 * θ ^ 2) := by gcongr
      _ = (12 * M.klDiv a + 4 * M.revKlDiv a + 9 * v) / 2 * θ ^ 2 := by ring
      _ ≤ v' / 2 * θ ^ 2 := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hcoeff_le (by norm_num)) (sq_nonneg θ)

/-- Moment-generating function bound for the centered log-likelihood ratio under
`M.preMeasure a`. -/
theorem HasTwoSidedSubgaussianLLR.exp_mgf_preMeasure_le (h : HasTwoSidedSubgaussianLLR M v)
    (a : Fin K) (θ : ℝ) :
    ∫ x, Real.exp (θ * (M.llr a x - (-M.revKlDiv a))) ∂(M.preMeasure a) ≤
      Real.exp (v / 2 * θ ^ 2) := by
  have hint_pre := integrable_exp_preMeasure_of_hasSubgaussianLLR h.toHasSubgaussianLLR a θ
  have hpos : 0 < ∫ x, Real.exp (θ * (M.llr a x - (-M.revKlDiv a))) ∂(M.preMeasure a) :=
    integral_exp_pos hint_pre
  rw [integral_exp_preMeasure_eq_dom M a θ] at hpos ⊢; rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (h.log_mgf_pre_le a θ)

/-- Bridge from `HasTwoSidedSubgaussianLLR` to `ProbabilityTheory.HasSubgaussianMGF` under
`M.preMeasure a`. -/
theorem HasTwoSidedSubgaussianLLR.hasSubgaussianMGF_preMeasure (h : HasTwoSidedSubgaussianLLR M v)
    (a : Fin K) :
    ProbabilityTheory.HasSubgaussianMGF (fun x ↦ M.llr a x - (-M.revKlDiv a)) ⟨v, h.nonneg_v⟩
      (M.preMeasure a) where
  integrable_exp_mul θ := integrable_exp_preMeasure_of_hasSubgaussianLLR h.toHasSubgaussianLLR a θ
  mgf_le θ := by
    change ∫ x, Real.exp (θ * (M.llr a x - -M.revKlDiv a)) ∂M.preMeasure a ≤
      Real.exp (v * θ ^ 2 / 2)
    exact (h.exp_mgf_preMeasure_le a θ).trans_eq (congrArg Real.exp (by ring))

end SubgaussianLemmas

end Papers.arxiv_2603_28563
