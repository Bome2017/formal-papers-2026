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

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Core Model Assumptions, Joint Density, Scores, and WLS Estimator

This module sets up the variance-mixture model, i.i.d. sampling structure, joint density (Eq. (2)),
Gaussian and general score functions, Fisher information, Gaussian log-likelihood, weighted least
squares (WLS) objective, and explicit WLS/MLE estimator for `arXiv:2605.00198` ("Fast Convergence
for Weighted Least Squares Estimates" by Andrey Sarantsev).

## Main declarations

- `Papers.arxiv_2605_00198.IsBasicAssumption`, `Papers.arxiv_2605_00198.IsIidSample`:
  Assumption 1 (continuous positive densities `g_Z`, `g_W` on `ℝ` and `(0, ∞)`, independence,
  mean `0` and second moment `1` for `Z`) and Assumption 2 / Definition 1 (`X_i = μ + √W_i Z_i`).
- `Papers.arxiv_2605_00198.jointDensity`,
  `Papers.arxiv_2605_00198.hasLaw_prodMk_varianceMixture`: joint density `g(x, w; μ)` and its
  pushforward characterization.
- `Papers.arxiv_2605_00198.scoreGaussian`, `Papers.arxiv_2605_00198.scoreGeneral`,
  `Papers.arxiv_2605_00198.fisherInfoENN`: score functions and extended Fisher information.
- `Papers.arxiv_2605_00198.gaussianLogLikelihood`,
  `Papers.arxiv_2605_00198.wlsObjective`, `Papers.arxiv_2605_00198.wlsEstimate`,
  `Papers.arxiv_2605_00198.invWeightSum`: Gaussian log-likelihood, WLS objective, explicit
  WLS/MLE estimator `μ̂_n`, and precision sum `S(n)`.

## Source correspondence

Corresponds to `sts-review.tex` (`arXiv:2605.00198`):
- Assumption 1: `IsBasicAssumption`.
- Definition 1 (Eqs. (1)–(2)): `jointDensity`, `hasLaw_prodMk_varianceMixture`.
- Assumption 2: `IsIidSample`.
- Section 3, Section 4, and Section 6.1 (Eqs. (4)–(6), (16), (21), (26)): `scoreGaussian`,
  `scoreGeneral`, `fisherInfoENN`, `gaussianLogLikelihood`, `wlsObjective`, `wlsEstimate`,
  `invWeightSum`.

See `README.md#formalization-notes` for the sign discrepancy in `sts-review.tex:146`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_00198

/-! ### 1. Standing Assumptions and I.I.D. Sample Structure -/

/-- Assumption 1 (together with independence of `Z` and `W` used in Eq. (2)):
independent real random variables `Z` and `W > 0` with continuous positive densities `gZ` on `ℝ`
and `gW` on `(0, ∞)`, satisfying `E[Z] = 0` and `E[Z^2] = 1`. -/
def IsBasicAssumption {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z W : Ω → ℝ) (gZ gW : ℝ → ℝ) : Prop :=
  Measurable Z ∧ Measurable W ∧ (∀ ω, 0 < W ω) ∧ IndepFun Z W P ∧
    Continuous gZ ∧ (∀ z, 0 < gZ z) ∧
    HasLaw Z (volume.withDensity (fun z ↦ ENNReal.ofReal (gZ z))) P ∧
    ContinuousOn gW (Ioi 0) ∧ (∀ w ∈ Ioi (0 : ℝ), 0 < gW w) ∧
    HasLaw W (volume.withDensity (fun w ↦ if 0 < w then ENNReal.ofReal (gW w) else 0)) P ∧
    Integrable Z P ∧ ∫ ω, Z ω ∂P = 0 ∧
    Integrable (fun ω ↦ (Z ω) ^ 2) P ∧ ∫ ω, (Z ω) ^ 2 ∂P = 1

/-- Definitional unfolding of `IsBasicAssumption`. -/
lemma isBasicAssumption_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z W : Ω → ℝ) (gZ gW : ℝ → ℝ) :
    IsBasicAssumption P Z W gZ gW =
      (Measurable Z ∧ Measurable W ∧ (∀ ω, 0 < W ω) ∧ IndepFun Z W P ∧
        Continuous gZ ∧ (∀ z, 0 < gZ z) ∧
        HasLaw Z (volume.withDensity (fun z ↦ ENNReal.ofReal (gZ z))) P ∧
        ContinuousOn gW (Ioi 0) ∧ (∀ w ∈ Ioi (0 : ℝ), 0 < gW w) ∧
        HasLaw W (volume.withDensity (fun w ↦ if 0 < w then ENNReal.ofReal (gW w) else 0)) P ∧
        Integrable Z P ∧ ∫ ω, Z ω ∂P = 0 ∧
        Integrable (fun ω ↦ (Z ω) ^ 2) P ∧ ∫ ω, (Z ω) ^ 2 ∂P = 1) := by rfl

section BasicProjections
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}

/-- Measurability of `Z` from `IsBasicAssumption`. -/
lemma IsBasicAssumption.measurable_Z (h : IsBasicAssumption P Z W gZ gW) : Measurable Z := by
  exact h.1

/-- Measurability of `W` from `IsBasicAssumption`. -/
lemma IsBasicAssumption.measurable_W (h : IsBasicAssumption P Z W gZ gW) : Measurable W := by
  exact h.2.1

/-- Strict positivity of `W` from `IsBasicAssumption`. -/
lemma IsBasicAssumption.pos_W (h : IsBasicAssumption P Z W gZ gW) (ω : Ω) : 0 < W ω := by
  exact h.2.2.1 ω

/-- Independence of `Z` and `W` from `IsBasicAssumption`. -/
lemma IsBasicAssumption.indepFun (h : IsBasicAssumption P Z W gZ gW) : IndepFun Z W P := by
  exact h.2.2.2.1

/-- Continuity of `gZ` from `IsBasicAssumption`. -/
lemma IsBasicAssumption.continuous_gZ (h : IsBasicAssumption P Z W gZ gW) : Continuous gZ := by
  exact h.2.2.2.2.1

/-- Strict positivity of `gZ` from `IsBasicAssumption`. -/
lemma IsBasicAssumption.pos_gZ (h : IsBasicAssumption P Z W gZ gW) (z : ℝ) : 0 < gZ z := by
  exact h.2.2.2.2.2.1 z

/-- Law of `Z` in `IsBasicAssumption`. -/
lemma IsBasicAssumption.hasLaw_Z (h : IsBasicAssumption P Z W gZ gW) :
    HasLaw Z (volume.withDensity (fun z ↦ ENNReal.ofReal (gZ z))) P := by
  exact h.2.2.2.2.2.2.1

/-- Continuity of `gW` on `(0, ∞)` from `IsBasicAssumption`. -/
lemma IsBasicAssumption.continuousOn_gW (h : IsBasicAssumption P Z W gZ gW) :
    ContinuousOn gW (Ioi 0) := by
  exact h.2.2.2.2.2.2.2.1

/-- Strict positivity of `gW` on `(0, ∞)` from `IsBasicAssumption`. -/
lemma IsBasicAssumption.pos_gW (h : IsBasicAssumption P Z W gZ gW) {w : ℝ} (hw : 0 < w) :
    0 < gW w := by
  exact h.2.2.2.2.2.2.2.2.1 w hw

/-- Law of `W` in `IsBasicAssumption`. -/
lemma IsBasicAssumption.hasLaw_W (h : IsBasicAssumption P Z W gZ gW) :
    HasLaw W (volume.withDensity (fun w ↦ if 0 < w then ENNReal.ofReal (gW w) else 0)) P := by
  exact h.2.2.2.2.2.2.2.2.2.1

/-- Integrability of `Z` from `IsBasicAssumption`. -/
lemma IsBasicAssumption.integrable_Z (h : IsBasicAssumption P Z W gZ gW) : Integrable Z P := by
  exact h.2.2.2.2.2.2.2.2.2.2.1

/-- Zero mean `E[Z] = 0` from `IsBasicAssumption`. -/
lemma IsBasicAssumption.integral_Z (h : IsBasicAssumption P Z W gZ gW) : ∫ ω, Z ω ∂P = 0 := by
  exact h.2.2.2.2.2.2.2.2.2.2.2.1

/-- Integrability of `Z^2` from `IsBasicAssumption`. -/
lemma IsBasicAssumption.integrable_Z_sq (h : IsBasicAssumption P Z W gZ gW) :
    Integrable (fun ω ↦ (Z ω) ^ 2) P := by
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Unit second moment `E[Z^2] = 1` from `IsBasicAssumption`. -/
lemma IsBasicAssumption.integral_Z_sq (h : IsBasicAssumption P Z W gZ gW) :
    ∫ ω, (Z ω) ^ 2 ∂P = 1 := by
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Lebesgue integrability of the density `gZ` on `ℝ`. -/
lemma IsBasicAssumption.integrable_gZ [IsProbabilityMeasure P]
    (h : IsBasicAssumption P Z W gZ gW) : Integrable gZ volume := by
  have h1 : (volume.withDensity (fun z ↦ ENNReal.ofReal (gZ z))) univ = 1 := by
    rw [← h.hasLaw_Z.map_eq, Measure.map_apply h.measurable_Z MeasurableSet.univ, preimage_univ,
      measure_univ]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
  refine ⟨h.continuous_gZ.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∫⁻ z, ‖gZ z‖ₑ = 1 := by
    refine (lintegral_congr fun z ↦ ?_).trans h1
    rw [Real.eNorm_eq_ofReal (h.pos_gZ z).le]
  rw [heq]; exact ENNReal.one_lt_top

/-- Normalization `∫ z, gZ z = 1`. -/
lemma IsBasicAssumption.integral_gZ [IsProbabilityMeasure P]
    (h : IsBasicAssumption P Z W gZ gW) : ∫ z, gZ z = 1 := by
  have h1 : (volume.withDensity (fun z ↦ ENNReal.ofReal (gZ z))) univ = 1 := by
    rw [← h.hasLaw_Z.map_eq, Measure.map_apply h.measurable_Z MeasurableSet.univ, preimage_univ,
      measure_univ]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable_gZ (ae_of_all _ fun z ↦ (h.pos_gZ z).le)]
    at h1
  exact ENNReal.ofReal_eq_one.mp h1

/-- Lebesgue integrability of `gW` on `(0, ∞)`. -/
lemma IsBasicAssumption.integrableOn_gW [IsProbabilityMeasure P]
    (h : IsBasicAssumption P Z W gZ gW) : IntegrableOn gW (Ioi 0) volume := by
  have h1 : (volume.withDensity (fun w ↦ if 0 < w then ENNReal.ofReal (gW w) else 0)) univ = 1 := by
    rw [← h.hasLaw_W.map_eq, Measure.map_apply h.measurable_W MeasurableSet.univ, preimage_univ,
      measure_univ]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
  refine ⟨h.continuousOn_gW.aestronglyMeasurable measurableSet_Ioi, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∫⁻ w in Ioi 0, ‖gW w‖ₑ =
      ∫⁻ w, (if 0 < w then ENNReal.ofReal (gW w) else 0) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun w ↦ ?_
    by_cases hw : 0 < w
    · simp only [hw, ↓reduceIte, indicator_of_mem (mem_Ioi.mpr hw),
        Real.eNorm_eq_ofReal (h.pos_gW hw).le]
    · simp [hw]
  rw [heq, h1]; exact ENNReal.one_lt_top

/-- Normalization `∫ w in Ioi 0, gW w = 1`. -/
lemma IsBasicAssumption.integral_gW [IsProbabilityMeasure P]
    (h : IsBasicAssumption P Z W gZ gW) : ∫ w in Ioi 0, gW w = 1 := by
  have h1 : (volume.withDensity (fun w ↦ if 0 < w then ENNReal.ofReal (gW w) else 0)) univ = 1 := by
    rw [← h.hasLaw_W.map_eq, Measure.map_apply h.measurable_W MeasurableSet.univ, preimage_univ,
      measure_univ]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
  have hint : IntegrableOn gW (Ioi 0) volume := h.integrableOn_gW
  have heq : ∫⁻ w in Ioi 0, ENNReal.ofReal (gW w) = 1 := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine (lintegral_congr fun w ↦ ?_).trans h1
    by_cases hw : 0 < w <;> simp [hw]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw ↦ (h.pos_gW hw).le)] at heq
  exact ENNReal.ofReal_eq_one.mp heq

end BasicProjections

/-- Assumption 2 & Definition 1 (Eq. (1)): `(X_i, W_i)` are i.i.d. variance-mixture
pairs `X_i = μ + √(W_i) * Z_i` driven by i.i.d. copies `(Z_i, W_i)` with `W_i > 0`. -/
def IsIidSample {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X W Z : ℕ → Ω → ℝ) (μ : ℝ) : Prop :=
  (∀ i, Measurable (Z i) ∧ Measurable (W i)) ∧
    (∀ i ω, 0 < W i ω) ∧
    (∀ i ω, X i ω = μ + √(W i ω) * Z i ω) ∧
    iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P ∧
    (∀ i, IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P)

/-- Definitional unfolding of `IsIidSample`. -/
lemma isIidSample_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X W Z : ℕ → Ω → ℝ) (μ : ℝ) :
    IsIidSample P X W Z μ =
      ((∀ i, Measurable (Z i) ∧ Measurable (W i)) ∧
        (∀ i ω, 0 < W i ω) ∧
        (∀ i ω, X i ω = μ + √(W i ω) * Z i ω) ∧
        iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P ∧
        (∀ i, IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P)) := by rfl

section SampleProjections
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X W Z : ℕ → Ω → ℝ} {μ : ℝ}

/-- Measurability of `Z i` from `IsIidSample`. -/
lemma IsIidSample.measurable_Z (h : IsIidSample P X W Z μ) (i : ℕ) : Measurable (Z i) := by
  exact (h.1 i).1

/-- Measurability of `W i` from `IsIidSample`. -/
lemma IsIidSample.measurable_W (h : IsIidSample P X W Z μ) (i : ℕ) : Measurable (W i) := by
  exact (h.1 i).2

/-- Positivity `0 < W i ω` from `IsIidSample`. -/
lemma IsIidSample.pos_W (h : IsIidSample P X W Z μ) (i : ℕ) (ω : Ω) : 0 < W i ω := by
  exact h.2.1 i ω

/-- Representation `X_i = μ + √W_i Z_i` from `IsIidSample`. -/
lemma IsIidSample.repr (h : IsIidSample P X W Z μ) (i : ℕ) (ω : Ω) :
    X i ω = μ + √(W i ω) * Z i ω := by
  exact h.2.2.1 i ω

/-- Joint mutual independence of `(Z_i, W_i)`. -/
lemma IsIidSample.iIndepFun_pair (h : IsIidSample P X W Z μ) :
    iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P := by
  exact h.2.2.2.1

/-- Identical distribution of `(Z_i, W_i)` and `(Z_0, W_0)`. -/
lemma IsIidSample.identDistrib_pair (h : IsIidSample P X W Z μ) (i : ℕ) :
    IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P := by
  exact h.2.2.2.2 i

/-- Measurability of `X i`. -/
lemma IsIidSample.measurable_X (h : IsIidSample P X W Z μ) (i : ℕ) : Measurable (X i) := by
  have heq : X i = fun ω ↦ μ + √(W i ω) * Z i ω := funext (h.repr i)
  rw [heq]
  exact measurable_const.add ((h.measurable_W i).sqrt.mul (h.measurable_Z i))

/-- Mutual independence of `(Z_i)`. -/
lemma IsIidSample.iIndepFun_Z (h : IsIidSample P X W Z μ) : iIndepFun Z P :=
  h.iIndepFun_pair.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)

/-- Mutual independence of `(W_i)`. -/
lemma IsIidSample.iIndepFun_W (h : IsIidSample P X W Z μ) : iIndepFun W P :=
  h.iIndepFun_pair.comp (fun _ p ↦ p.2) (fun _ ↦ measurable_snd)

/-- Identical distribution of `Z_i` and `Z_0`. -/
lemma IsIidSample.identDistrib_Z (h : IsIidSample P X W Z μ) (i : ℕ) :
    IdentDistrib (Z i) (Z 0) P P :=
  (h.identDistrib_pair i).comp measurable_fst

/-- Identical distribution of `W_i` and `W_0`. -/
lemma IsIidSample.identDistrib_W (h : IsIidSample P X W Z μ) (i : ℕ) :
    IdentDistrib (W i) (W 0) P P :=
  (h.identDistrib_pair i).comp measurable_snd

/-- Independence of `Z_i` and `W_i` for every index `i`. -/
lemma IsIidSample.indepFun_ZW [IsProbabilityMeasure P] (h : IsIidSample P X W Z μ)
    (h0 : IndepFun (Z 0) (W 0) P) (i : ℕ) : IndepFun (Z i) (W i) P :=
  indepFun_of_identDistrib_pair h0 (h.identDistrib_pair i).symm

/-- For every `n : ℕ`, `(Z_0, ..., Z_{n-1})` and `(W_0, ..., W_{n-1})` are independent with law
equal to the product of `Measure.pi` laws. -/
lemma IsIidSample.hasLaw_prodMk_Z_W_fin [IsProbabilityMeasure P] (h : IsIidSample P X W Z μ)
    (h0 : IndepFun (Z 0) (W 0) P) (n : ℕ) :
    HasLaw (fun ω ↦ (fun i : Fin n ↦ Z i ω, fun i : Fin n ↦ W i ω))
      ((Measure.pi (fun _ : Fin n ↦ P.map (Z 0))).prod
        (Measure.pi (fun _ : Fin n ↦ P.map (W 0)))) P := by
  have hmZ : Measurable (fun ω (i : Fin n) ↦ Z i ω) :=
    Measurable.of_eval fun i ↦ h.measurable_Z i.1
  have hmW : Measurable (fun ω (i : Fin n) ↦ W i ω) :=
    Measurable.of_eval fun i ↦ h.measurable_W i.1
  refine ⟨(hmZ.prodMk hmW).aemeasurable, ?_⟩
  let μZ : Measure ℝ := P.map (Z 0)
  let μW : Measure ℝ := P.map (W 0)
  have : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff (h.measurable_Z 0).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure μW :=
    (Measure.isProbabilityMeasure_map_iff (h.measurable_W 0).aemeasurable).mpr inferInstance
  let πZ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ μZ)
  let πW : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ μW)
  let piLaw : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ : Fin n ↦ μZ.prod μW)
  have hpi : HasLaw (fun ω (i : Fin n) ↦ (Z i ω, W i ω)) piLaw P := by
    refine iIndepFun.hasLaw_pi (fun i ↦ ?_) (h.iIndepFun_pair.precomp Fin.val_injective)
    have hZW0 : HasLaw (fun ω ↦ (Z 0 ω, W 0 ω)) (μZ.prod μW) P :=
      (indepFun_iff_hasLaw_prodMk_prod
        ⟨(h.measurable_Z 0).aemeasurable, rfl⟩ ⟨(h.measurable_W 0).aemeasurable, rfl⟩).mp h0
    exact (h.identDistrib_pair i).symm.hasLaw hZW0
  let fstF : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun f i ↦ (f i).1
  let sndF : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun f i ↦ (f i).2
  have hm_fstF : Measurable fstF := Measurable.of_eval fun i ↦
    measurable_fst.comp (measurable_pi_apply i)
  have hm_sndF : Measurable sndF := Measurable.of_eval fun i ↦
    measurable_snd.comp (measurable_pi_apply i)
  have h_rect : ∀ (U V : Fin n → Set ℝ), (∀ i, MeasurableSet (U i)) → (∀ i, MeasurableSet (V i)) →
      piLaw (fstF ⁻¹' Set.pi univ U ∩ sndF ⁻¹' Set.pi univ V) =
        πZ (Set.pi univ U) * πW (Set.pi univ V) := fun U V hU hV ↦ by
    have hset : fstF ⁻¹' Set.pi univ U ∩ sndF ⁻¹' Set.pi univ V =
        Set.pi univ (fun i ↦ U i ×ˢ V i) := by
      ext f; simp [fstF, sndF, Set.mem_pi, Set.mem_prod, forall_and]
    rw [hset]
    change piLaw (Set.pi univ (fun i ↦ U i ×ˢ V i)) = πZ (Set.pi univ U) * πW (Set.pi univ V)
    rw [Measure.pi_pi (fun _ : Fin n ↦ μZ.prod μW) (fun i ↦ U i ×ˢ V i),
      Measure.pi_pi (fun _ : Fin n ↦ μZ) U, Measure.pi_pi (fun _ : Fin n ↦ μW) V,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Measure.prod_prod (U i) (V i)
  have h_fst : ∀ (B : Set (Fin n → ℝ)) (V : Fin n → Set ℝ), (∀ i, MeasurableSet (V i)) →
      MeasurableSet B → piLaw (fstF ⁻¹' B ∩ sndF ⁻¹' Set.pi univ V) =
        πZ B * πW (Set.pi univ V) := by
    intro B V hV hB
    let ν₁ : Measure (Fin n → ℝ) := (piLaw.restrict (sndF ⁻¹' Set.pi univ V)).map fstF
    have hVmeas : MeasurableSet (sndF ⁻¹' Set.pi univ V) := hm_sndF (MeasurableSet.univ_pi hV)
    have hν₁_apply : ∀ A, MeasurableSet A →
        ν₁ A = piLaw (fstF ⁻¹' A ∩ sndF ⁻¹' Set.pi univ V) := fun A hA ↦ by
      rw [Measure.map_apply hm_fstF hA, Measure.restrict_apply (hm_fstF hA)]
    by_cases h0V : πW (Set.pi univ V) = 0
    · have huniv : Set.pi univ (fun _ : Fin n ↦ (univ : Set ℝ)) = univ := by ext; simp
      have hzero : ν₁ univ = 0 := by
        rw [hν₁_apply univ MeasurableSet.univ, show fstF ⁻¹' univ = fstF ⁻¹' Set.pi univ
          (fun _ : Fin n ↦ (univ : Set ℝ)) by rw [huniv]]
        rw [h_rect (fun _ ↦ univ) V (fun _ ↦ MeasurableSet.univ) hV, h0V, mul_zero]
      have hν_zero : ν₁ = 0 := Measure.measure_univ_eq_zero.mp hzero
      rw [← hν₁_apply B hB, hν_zero, h0V, mul_zero]; rfl
    · have hc_top : πW (Set.pi univ V) ≠ ⊤ := measure_ne_top πW _
      have h_pi : πZ = (πW (Set.pi univ V))⁻¹ • ν₁ := by
        change Measure.pi (fun _ : Fin n ↦ μZ) = (πW (Set.pi univ V))⁻¹ • ν₁
        refine Measure.pi_eq fun U hU ↦ ?_
        rw [smul_apply, smul_eq_mul, hν₁_apply _ (MeasurableSet.univ_pi hU),
          h_rect U V hU hV, Measure.pi_pi (fun _ : Fin n ↦ μZ) U, mul_comm (∏ i, μZ (U i)),
          ← mul_assoc, ENNReal.inv_mul_cancel h0V hc_top, one_mul]
      have hB_eq := congrArg (fun m : Measure (Fin n → ℝ) ↦ πW (Set.pi univ V) * m B) h_pi
      simp only [smul_apply, smul_eq_mul] at hB_eq
      rw [← mul_assoc, ENNReal.mul_inv_cancel h0V hc_top, one_mul, hν₁_apply B hB,
        mul_comm (πW _)] at hB_eq
      exact hB_eq.symm
  have h_all : ∀ (A B : Set (Fin n → ℝ)), MeasurableSet A → MeasurableSet B →
      piLaw (fstF ⁻¹' A ∩ sndF ⁻¹' B) = πZ A * πW B := by
    intro A B hA hB
    let ν₁ : Measure (Fin n → ℝ) := (piLaw.restrict (fstF ⁻¹' A)).map sndF
    have hν₁_apply : ∀ C, MeasurableSet C →
        ν₁ C = piLaw (fstF ⁻¹' A ∩ sndF ⁻¹' C) := fun C hC ↦ by
      rw [Measure.map_apply hm_sndF hC, Measure.restrict_apply (hm_sndF hC), inter_comm]
    by_cases h0A : πZ A = 0
    · have huniv : Set.pi univ (fun _ : Fin n ↦ (univ : Set ℝ)) = univ := by ext; simp
      have hzero : ν₁ univ = 0 := by
        have hV := h_fst A (fun _ ↦ univ) (fun _ ↦ MeasurableSet.univ) hA
        rw [huniv] at hV
        rw [hν₁_apply univ MeasurableSet.univ, show sndF ⁻¹' univ = univ from preimage_univ,
          inter_univ, show fstF ⁻¹' A = fstF ⁻¹' A ∩ sndF ⁻¹' univ by simp, hV, h0A, zero_mul]
      have hν_zero : ν₁ = 0 := Measure.measure_univ_eq_zero.mp hzero
      rw [← hν₁_apply B hB, hν_zero, h0A, zero_mul]; rfl
    · have hc_top : πZ A ≠ ⊤ := measure_ne_top πZ _
      have h_pi : πW = (πZ A)⁻¹ • ν₁ := by
        change Measure.pi (fun _ : Fin n ↦ μW) = (πZ A)⁻¹ • ν₁
        refine Measure.pi_eq fun V hV ↦ ?_
        rw [smul_apply, smul_eq_mul, hν₁_apply _ (MeasurableSet.univ_pi hV),
          h_fst A V hV hA, Measure.pi_pi (fun _ : Fin n ↦ μW) V, ← mul_assoc,
          ENNReal.inv_mul_cancel h0A hc_top, one_mul]
      have hB_eq := congrArg (fun m : Measure (Fin n → ℝ) ↦ πZ A * m B) h_pi
      simp only [smul_apply, smul_eq_mul] at hB_eq
      rw [← mul_assoc, ENNReal.mul_inv_cancel h0A hc_top, one_mul, hν₁_apply B hB] at hB_eq
      exact hB_eq.symm
  symm
  refine Measure.prod_eq fun A B hA hB ↦ ?_
  rw [Measure.map_apply (hmZ.prodMk hmW) (hA.prod hB), ← h_all A B hA hB, ← hpi.map_eq,
    Measure.map_apply (Measurable.of_eval fun i ↦ (h.measurable_Z i.1).prodMk (h.measurable_W i.1))
      ((hm_fstF hA).inter (hm_sndF hB))]
  rfl

end SampleProjections

/-! ### 2. Joint Density, Score Functions, Likelihood, and WLS Estimator -/

/-- Joint density `g(x, w; μ) = (gW w / √w) * gZ ((x - μ) / √w)` on `ℝ × (0, ∞)` (Eq. (2)),
extended by `0` on `w ≤ 0`. -/
noncomputable def jointDensity (gW gZ : ℝ → ℝ) (μ x w : ℝ) : ℝ :=
  if 0 < w then (gW w / √w) * gZ ((x - μ) / √w) else 0

/-- Definitional unfolding of `jointDensity`. -/
lemma jointDensity_def (gW gZ : ℝ → ℝ) (μ x w : ℝ) :
    jointDensity gW gZ μ x w = if 0 < w then (gW w / √w) * gZ ((x - μ) / √w) else 0 := by rfl

@[simp]
lemma jointDensity_of_pos {gW gZ : ℝ → ℝ} {μ x w : ℝ} (hw : 0 < w) :
    jointDensity gW gZ μ x w = (gW w / √w) * gZ ((x - μ) / √w) := by
  simp only [jointDensity_def, hw, ↓reduceIte]

@[simp]
lemma jointDensity_of_nonpos {gW gZ : ℝ → ℝ} {μ x w : ℝ} (hw : w ≤ 0) :
    jointDensity gW gZ μ x w = 0 := by
  simp only [jointDensity_def, not_lt.mpr hw, ↓reduceIte]

lemma jointDensity_nonneg {gW gZ : ℝ → ℝ} (hgW : ∀ w > 0, 0 ≤ gW w) (hgZ : ∀ z, 0 ≤ gZ z)
    (μ x w : ℝ) : 0 ≤ jointDensity gW gZ μ x w := by
  by_cases hw : 0 < w
  · rw [jointDensity_of_pos hw]
    exact mul_nonneg (div_nonneg (hgW w hw) (Real.sqrt_nonneg w)) (hgZ _)
  · rw [jointDensity_of_nonpos (not_lt.mp hw)]

lemma jointDensity_pos {gW gZ : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w) (hgZ : ∀ z, 0 < gZ z)
    {μ x w : ℝ} (hw : 0 < w) : 0 < jointDensity gW gZ μ x w := by
  rw [jointDensity_of_pos hw]
  exact mul_pos (div_pos (hgW w hw) (Real.sqrt_pos.mpr hw)) (hgZ _)

/-- Eq. (2): under `IsBasicAssumption` and `X = μ + √W * Z`, `(X, W)` has
joint Lebesgue density `jointDensity gW gZ μ`. -/
theorem hasLaw_prodMk_varianceMixture {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (h : IsBasicAssumption P Z W gZ gW) (μ : ℝ) :
    HasLaw (fun ω ↦ (μ + √(W ω) * Z ω, W ω))
      (volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (jointDensity gW gZ μ p.1 p.2))) P := by
  have hmφ : Measurable (fun p : ℝ × ℝ ↦ (μ + √p.2 * p.1, p.2)) :=
    (measurable_const.add (measurable_snd.sqrt.mul measurable_fst)).prodMk measurable_snd
  have hZW : HasLaw (fun ω ↦ (Z ω, W ω))
      ((volume.withDensity (fun z ↦ ENNReal.ofReal (gZ z))).prod
        (volume.withDensity (fun w ↦ if 0 < w then ENNReal.ofReal (gW w) else 0))) P :=
    (indepFun_iff_hasLaw_prodMk_prod h.hasLaw_Z h.hasLaw_W).mp h.indepFun
  refine ⟨((measurable_const.add (h.measurable_W.sqrt.mul h.measurable_Z)).prodMk
    h.measurable_W).aemeasurable, ?_⟩
  rw [show (fun ω ↦ (μ + √(W ω) * Z ω, W ω)) = (fun p : ℝ × ℝ ↦ (μ + √p.2 * p.1, p.2)) ∘
      (fun ω ↦ (Z ω, W ω)) from rfl,
    ← Measure.map_map hmφ (h.measurable_Z.prodMk h.measurable_W), hZW.map_eq]
  have hgW_m : Measurable (fun w : ℝ ↦ if 0 < w then gW w else 0) := by
    have heq : (fun w : ℝ ↦ if 0 < w then gW w else 0) = (Ioi 0).piecewise gW 0 :=
      funext fun w ↦ by by_cases hw : 0 < w <;> simp [Set.piecewise, hw]
    rw [heq]
    exact h.continuousOn_gW.measurable_piecewise continuousOn_const measurableSet_Ioi
  refine Measure.ext fun S hS ↦ ?_
  have hm_ind : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (jointDensity gW gZ μ p.1 p.2)) := by
    refine Measurable.ennreal_ofReal ?_
    have hfun : (fun p : ℝ × ℝ ↦ jointDensity gW gZ μ p.1 p.2) =
        fun p : ℝ × ℝ ↦ ((if 0 < p.2 then gW p.2 else 0) / √p.2) * gZ ((p.1 - μ) / √p.2) := by
      ext p; by_cases hp : 0 < p.2 <;> simp [jointDensity, hp]
    rw [hfun]
    exact ((hgW_m.comp measurable_snd).div measurable_snd.sqrt).mul
      (h.continuous_gZ.measurable.comp ((measurable_fst.sub measurable_const).div
        measurable_snd.sqrt))
  rw [Measure.map_apply hmφ hS, withDensity_apply _ hS, Measure.volume_eq_prod,
    Measure.prod_apply_symm (hmφ hS)]
  have hS_ind : ∀ w, (volume.withDensity (fun z ↦ ENNReal.ofReal (gZ z)))
      {z | (μ + √w * z, w) ∈ S} =
      ∫⁻ z, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (μ + √w * z, w) * ENNReal.ofReal (gZ z) := by
    intro w
    have hms : MeasurableSet {z | (μ + √w * z, w) ∈ S} :=
      ((measurable_const.add (measurable_const.mul measurable_id)).prodMk measurable_const) hS
    rw [withDensity_apply _ hms, ← lintegral_indicator hms]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : (μ + √w * z, w) ∈ S <;> simp [hz, indicator_of_mem, indicator_of_notMem]
  have hw_dens : (∫⁻ w, (volume.withDensity (fun z ↦ ENNReal.ofReal (gZ z)))
        ((fun z ↦ (z, w)) ⁻¹' ((fun p : ℝ × ℝ ↦ (μ + √p.2 * p.1, p.2)) ⁻¹' S))
        ∂volume.withDensity (fun w ↦ if 0 < w then ENNReal.ofReal (gW w) else 0)) =
      ∫⁻ w, (if 0 < w then ENNReal.ofReal (gW w) else 0) *
        (volume.withDensity (fun z ↦ ENNReal.ofReal (gZ z))) {z | (μ + √w * z, w) ∈ S} := by
    have heq_pre : ∀ w, (fun z ↦ (z, w)) ⁻¹' ((fun p : ℝ × ℝ ↦ (μ + √p.2 * p.1, p.2)) ⁻¹' S) =
        {z | (μ + √w * z, w) ∈ S} := fun _ ↦ rfl
    simp_rw [heq_pre]
    refine lintegral_withDensity_eq_lintegral_mul _ ?_ ?_
    · have heq' : (fun w : ℝ ↦ if 0 < w then ENNReal.ofReal (gW w) else 0) =
          fun w : ℝ ↦ ENNReal.ofReal (if 0 < w then gW w else 0) := by
        ext w; by_cases hw : 0 < w <;> simp [hw]
      rw [heq']
      exact hgW_m.ennreal_ofReal
    · exact measurable_measure_prodMk_right (hmφ hS)
  rw [hw_dens]
  have h_cov : ∀ w > 0, (if 0 < w then ENNReal.ofReal (gW w) else 0) *
      (volume.withDensity (fun z ↦ ENNReal.ofReal (gZ z))) {z | (μ + √w * z, w) ∈ S} =
      ∫⁻ x, S.indicator (fun p ↦ ENNReal.ofReal (jointDensity gW gZ μ p.1 p.2)) (x, w) := by
    intro w hw
    simp only [hw, ↓reduceIte]
    rw [hS_ind w]
    let hfun : ℝ → ℝ≥0∞ := fun x ↦
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, w) * ENNReal.ofReal (gZ ((x - μ) / √w))
    have hfun_m : Measurable hfun :=
      ((measurable_const.indicator (hS.preimage (measurable_id.prodMk measurable_const))).mul
        ((h.continuous_gZ.measurable.comp
          ((measurable_id.sub measurable_const).div_const (√w))).ennreal_ofReal))
    have haff : Measure.map (fun z ↦ μ + √w * z) volume =
        ENNReal.ofReal (√w)⁻¹ • (volume : Measure ℝ) := by
      have hm1 : Measurable (fun z : ℝ ↦ √w * z) := measurable_const.mul measurable_id
      have hm2 : Measurable (fun y : ℝ ↦ μ + y) := measurable_const.add measurable_id
      rw [show (fun z ↦ μ + √w * z) = (fun y ↦ μ + y) ∘ (fun z ↦ √w * z) from rfl,
        ← Measure.map_map hm2 hm1,
        Real.map_volume_mul_left (Real.sqrt_pos.mpr hw).ne',
        abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hw)), Measure.map_smul _ hm2.aemeasurable,
        (measurePreserving_add_left volume μ).map_eq]
    have hlint := MeasureTheory.lintegral_map (μ := volume) (g := fun z : ℝ ↦ μ + √w * z) hfun_m
      (measurable_const.add (measurable_const.mul measurable_id))
    rw [haff, lintegral_smul_measure, smul_eq_mul] at hlint
    have hsimp : ∫⁻ z, hfun (μ + √w * z) =
        ENNReal.ofReal (√w)⁻¹ * ∫⁻ x, hfun x := by
      simpa [hfun] using hlint.symm
    have hpt : (fun z ↦ hfun (μ + √w * z)) =
        fun z ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (μ + √w * z, w) * ENNReal.ofReal (gZ z) := by
      ext z; dsimp only [hfun]
      rw [add_sub_cancel_left, mul_div_cancel_left₀ z (Real.sqrt_pos.mpr hw).ne']
    rw [← hpt, hsimp, ← mul_assoc, ← ENNReal.ofReal_mul (h.pos_gW hw).le,
      ← lintegral_const_mul _ hfun_m]
    refine lintegral_congr fun x ↦ ?_
    dsimp only [hfun]
    by_cases hx : (x, w) ∈ S
    · simp only [hx, indicator_of_mem, one_mul, jointDensity_of_pos hw]
      rw [← ENNReal.ofReal_mul (mul_nonneg (h.pos_gW hw).le (inv_nonneg.mpr (Real.sqrt_nonneg w))),
        ← div_eq_mul_inv]
    · simp [hx, indicator_of_notMem]
  have hlhs : (∫⁻ w, (if 0 < w then ENNReal.ofReal (gW w) else 0) *
        (volume.withDensity (fun z ↦ ENNReal.ofReal (gZ z))) {z | (μ + √w * z, w) ∈ S}) =
      ∫⁻ w, ∫⁻ x, S.indicator (fun p ↦ ENNReal.ofReal (jointDensity gW gZ μ p.1 p.2)) (x, w) := by
    refine lintegral_congr fun w ↦ ?_
    by_cases hw : 0 < w
    · exact h_cov w hw
    · simp only [hw, ↓reduceIte, zero_mul]
      symm
      have hm_x : Measurable fun x : ℝ ↦
          S.indicator (fun p ↦ ENNReal.ofReal (jointDensity gW gZ μ p.1 p.2)) (x, w) :=
        (hm_ind.indicator hS).comp (measurable_id.prodMk measurable_const)
      rw [lintegral_eq_zero_iff hm_x]
      filter_upwards with x
      simp [jointDensity_of_nonpos (not_lt.mp hw)]
  rw [hlhs, ← lintegral_prod_symm _ (hm_ind.indicator hS).aemeasurable, lintegral_indicator hS]

/-- Gaussian score function `∂/∂μ log g(x, w; μ) = (x - μ) / w` (noting the sign correction
relative to `sts-review.tex:146`, which wrote `-(x - μ) / w`). -/
noncomputable def scoreGaussian (x w μ : ℝ) : ℝ := (x - μ) / w

/-- Definitional unfolding of `scoreGaussian`. -/
lemma scoreGaussian_def (x w μ : ℝ) : scoreGaussian x w μ = (x - μ) / w := by rfl

/-- Exact derivative of the Gaussian log joint density with respect to `μ`. -/
theorem hasDerivAt_log_jointDensity_gaussian (gW : ℝ → ℝ) (hgW : ∀ w > 0, 0 < gW w)
    {x w μ : ℝ} (hw : 0 < w) :
    HasDerivAt (fun μ' ↦ Real.log (jointDensity gW (gaussianPDFReal 0 1) μ' x w))
      (scoreGaussian x w μ) μ := by
  have heq : (fun μ' ↦ Real.log (jointDensity gW (gaussianPDFReal 0 1) μ' x w)) =
      fun μ' ↦ Real.log (gW w / (√w * √(2 * π))) - (x - μ') ^ 2 / (2 * w) := by
    ext μ'
    rw [jointDensity_of_pos hw, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, div_pow, Real.sq_sqrt hw.le]
    have hsw : 0 < √w := Real.sqrt_pos.mpr hw
    have hsp : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.log_mul (div_pos (hgW w hw) hsw).ne' (mul_pos (inv_pos.mpr hsp) (Real.exp_pos _)).ne',
      Real.log_mul (inv_pos.mpr hsp).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_inv,
      Real.log_div (hgW w hw).ne' hsw.ne', Real.log_div (hgW w hw).ne' (mul_pos hsw hsp).ne',
      Real.log_mul hsw.ne' hsp.ne', div_eq_mul_inv ((x - μ') ^ 2) (2 * w)]
    ring
  rw [heq]
  have hd : HasDerivAt (fun μ' ↦ -((x - μ') ^ 2 / (2 * w))) ((x - μ) / w) μ := by
    have h1 : HasDerivAt (fun μ' ↦ x - μ') (-1) μ := by
      simpa using (hasDerivAt_id μ).const_sub x
    have h2 : HasDerivAt (fun μ' ↦ (x - μ') ^ 2) (2 * (x - μ) * (-1)) μ := by
      simp_rw [sq]
      convert h1.mul h1 using 1
      ring
    convert (h2.div_const (2 * w)).neg using 1
    field_simp [hw.ne']
  simpa [scoreGaussian_def, sub_eq_add_neg] using hd.const_add (Real.log (gW w / (√w * √(2 * π))))

/-- General score function `s(x, w, μ) = -(√w)⁻¹ * (log g_Z)' ((x - μ) / √w)`
(Eq. (21)). -/
noncomputable def scoreGeneral (gZ : ℝ → ℝ) (x w μ : ℝ) : ℝ :=
  -(√w)⁻¹ * deriv (Real.log ∘ gZ) ((x - μ) / √w)

/-- Definitional unfolding of `scoreGeneral`. -/
lemma scoreGeneral_def (gZ : ℝ → ℝ) (x w μ : ℝ) :
    scoreGeneral gZ x w μ = -(√w)⁻¹ * deriv (Real.log ∘ gZ) ((x - μ) / √w) := by rfl

/-- Chain rule for `scoreGeneral`: when `g_Z` is positive and differentiable,
`∂/∂μ log g(x, w; μ) = scoreGeneral gZ x w μ` for `w > 0`. -/
theorem hasDerivAt_log_jointDensity_general {gW gZ : ℝ → ℝ} (hgW : ∀ w > 0, 0 < gW w)
    (hgZ_pos : ∀ z, 0 < gZ z) (hgZ_diff : Differentiable ℝ gZ) {x w μ : ℝ} (hw : 0 < w) :
    HasDerivAt (fun μ' ↦ Real.log (jointDensity gW gZ μ' x w)) (scoreGeneral gZ x w μ) μ := by
  have heq : (fun μ' ↦ Real.log (jointDensity gW gZ μ' x w)) =
      fun μ' ↦ Real.log (gW w / √w) + (Real.log ∘ gZ) ((x - μ') / √w) := by
    ext μ'
    rw [jointDensity_of_pos hw, Real.log_mul (div_pos (hgW w hw) (Real.sqrt_pos.mpr hw)).ne'
      (hgZ_pos _).ne', Function.comp_apply]
  rw [heq]
  have hlog : DifferentiableAt ℝ (Real.log ∘ gZ) ((x - μ) / √w) :=
    (Real.differentiableAt_log (hgZ_pos _).ne').comp _ (hgZ_diff _)
  have hin : HasDerivAt (fun μ' ↦ (x - μ') / √w) (-(√w)⁻¹) μ := by
    simpa [neg_div, one_div] using ((hasDerivAt_id μ).const_sub x).div_const (√w)
  have hcomp : HasDerivAt (fun μ' ↦ (Real.log ∘ gZ) ((x - μ') / √w))
      (deriv (Real.log ∘ gZ) ((x - μ) / √w) * -(√w)⁻¹) μ :=
    HasDerivAt.comp (h₂ := Real.log ∘ gZ) (h := fun μ' ↦ (x - μ') / √w) μ hlog.hasDerivAt hin
  simpa [scoreGeneral_def, mul_comm] using hcomp.const_add (Real.log (gW w / √w))

/-- Extended Fisher information `E[s(X, W, μ)^2] ∈ [0, ∞]` evaluated via `X = μ + √W Z`. -/
noncomputable def fisherInfoENN {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z W : Ω → ℝ) (gZ : ℝ → ℝ) (μ : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal ((scoreGeneral gZ (μ + √(W ω) * Z ω) (W ω) μ) ^ 2) ∂P

/-- Definitional unfolding of `fisherInfoENN`. -/
lemma fisherInfoENN_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z W : Ω → ℝ) (gZ : ℝ → ℝ) (μ : ℝ) :
    fisherInfoENN P Z W gZ μ =
      ∫⁻ ω, ENNReal.ofReal ((scoreGeneral gZ (μ + √(W ω) * Z ω) (W ω) μ) ^ 2) ∂P := by rfl

/-- Reduction of `fisherInfoENN` to `E[(1/W) * ((log g_Z)'(Z))^2]` when `W > 0`. -/
theorem fisherInfoENN_eq_lintegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Z W : Ω → ℝ} (hW : ∀ ω, 0 < W ω) (gZ : ℝ → ℝ) (μ : ℝ) :
    fisherInfoENN P Z W gZ μ =
      ∫⁻ ω, ENNReal.ofReal ((W ω)⁻¹ * (deriv (Real.log ∘ gZ) (Z ω)) ^ 2) ∂P := by
  rw [fisherInfoENN_def]
  refine lintegral_congr fun ω ↦ ?_
  have hw := hW ω
  rw [scoreGeneral_def, add_sub_cancel_left, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hw).ne',
    mul_pow, neg_sq, inv_pow, Real.sq_sqrt hw.le]

/-- Derivative of the standard normal log-density: `(log ∘ gaussianPDFReal 0 1)'(z) = -z`. -/
lemma deriv_log_gaussianPDFReal (z : ℝ) :
    deriv (Real.log ∘ gaussianPDFReal 0 1) z = -z := by
  have heq : (Real.log ∘ gaussianPDFReal 0 1) =
      fun t ↦ Real.log (√(2 * π))⁻¹ - t ^ 2 / 2 := by
    ext t
    rw [Function.comp_apply, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [Real.log_mul (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
      (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [heq]
  exact (((hasDerivAt_pow 2 z).div_const (2 : ℝ)).const_sub
    (Real.log (√(2 * π))⁻¹) |>.congr_deriv (by ring)).deriv

/-- On `w > 0`, `scoreGeneral (gaussianPDFReal 0 1)` agrees with `scoreGaussian`. -/
lemma scoreGeneral_gaussianPDFReal {x w μ : ℝ} (hw : 0 < w) :
    scoreGeneral (gaussianPDFReal 0 1) x w μ = scoreGaussian x w μ := by
  rw [scoreGeneral_def, deriv_log_gaussianPDFReal, scoreGaussian_def]
  field_simp [(Real.sqrt_pos.mpr hw).ne']
  rw [Real.sq_sqrt hw.le]
  ring

/-- Eq. (4), first step: in the Gaussian case, `fisherInfoENN` equals
`∫⁻ ω, ENNReal.ofReal ((scoreGaussian (μ + √(W ω) * Z ω) (W ω) μ) ^ 2) ∂P`. -/
theorem fisherInfoENN_gaussian_eq_lintegral_scoreGaussian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {Z W : Ω → ℝ} (hW : ∀ ω, 0 < W ω) (μ : ℝ) :
    fisherInfoENN P Z W (gaussianPDFReal 0 1) μ =
      ∫⁻ ω, ENNReal.ofReal ((scoreGaussian (μ + √(W ω) * Z ω) (W ω) μ) ^ 2) ∂P := by
  rw [fisherInfoENN_def]
  refine lintegral_congr fun ω ↦ ?_
  rw [scoreGeneral_gaussianPDFReal (hW ω)]

/-- Eq. (4), substitution of `X = μ + √W Z`: in the Gaussian case,
`fisherInfoENN P Z W (gaussianPDFReal 0 1) μ = ∫⁻ ω, ENNReal.ofReal ((W ω)⁻¹ * (Z ω) ^ 2) ∂P`. -/
theorem fisherInfoENN_gaussian_eq_lintegral_inv_mul_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {Z W : Ω → ℝ} (hW : ∀ ω, 0 < W ω) (μ : ℝ) :
    fisherInfoENN P Z W (gaussianPDFReal 0 1) μ =
      ∫⁻ ω, ENNReal.ofReal ((W ω)⁻¹ * (Z ω) ^ 2) ∂P := by
  rw [fisherInfoENN_eq_lintegral P hW (gaussianPDFReal 0 1) μ]
  refine lintegral_congr fun ω ↦ ?_
  rw [deriv_log_gaussianPDFReal, neg_sq]

/-- Gaussian log-likelihood `ℓ(μ) = ∑_{i<n} log g(X_i, W_i; μ)` (Eq. (5)). -/
noncomputable def gaussianLogLikelihood (gW : ℝ → ℝ) (X W : ℕ → ℝ) (n : ℕ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, Real.log (jointDensity gW (gaussianPDFReal 0 1) μ (X i) (W i))

/-- Definitional unfolding of `gaussianLogLikelihood`. -/
lemma gaussianLogLikelihood_def (gW : ℝ → ℝ) (X W : ℕ → ℝ) (n : ℕ) (μ : ℝ) :
    gaussianLogLikelihood gW X W n μ =
      ∑ i ∈ Finset.range n, Real.log (jointDensity gW (gaussianPDFReal 0 1) μ (X i) (W i)) := by
  rfl

/-- Weighted least squares objective `L(μ) = ∑_{i<n} (X_i - μ)^2 / W_i` (Eq. (16)). -/
noncomputable def wlsObjective (X W : ℕ → ℝ) (n : ℕ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (X i - μ) ^ 2 / W i

/-- Definitional unfolding of `wlsObjective`. -/
lemma wlsObjective_def (X W : ℕ → ℝ) (n : ℕ) (μ : ℝ) :
    wlsObjective X W n μ = ∑ i ∈ Finset.range n, (X i - μ) ^ 2 / W i := by rfl

/-- Precision sum `S(n) = ∑_{i<n} W_i^{-1}` (Eq. (26)). -/
noncomputable def invWeightSum {Ω : Type*} (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, (W i ω)⁻¹

/-- Definitional unfolding of `invWeightSum`. -/
lemma invWeightSum_def {Ω : Type*} (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    invWeightSum W n ω = ∑ i ∈ Finset.range n, (W i ω)⁻¹ := by rfl

@[simp]
lemma invWeightSum_zero {Ω : Type*} (W : ℕ → Ω → ℝ) (ω : Ω) : invWeightSum W 0 ω = 0 := by
  rw [invWeightSum_def, Finset.range_zero, Finset.sum_empty]

lemma invWeightSum_succ {Ω : Type*} (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    invWeightSum W (n + 1) ω = invWeightSum W n ω + (W n ω)⁻¹ := by
  rw [invWeightSum_def, Finset.sum_range_succ, ← invWeightSum_def]

lemma invWeightSum_pos {Ω : Type*} {W : ℕ → Ω → ℝ} (hW : ∀ i ω, 0 < W i ω)
    {n : ℕ} (hn : 0 < n) (ω : Ω) : 0 < invWeightSum W n ω := by
  rw [invWeightSum_def]
  exact Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hW i ω)) ⟨0, Finset.mem_range.mpr hn⟩

lemma invWeightSum_nonneg {Ω : Type*} {W : ℕ → Ω → ℝ} (hW : ∀ i ω, 0 < W i ω)
    (n : ℕ) (ω : Ω) : 0 ≤ invWeightSum W n ω := by
  rw [invWeightSum_def]
  exact Finset.sum_nonneg fun i _ ↦ (inv_pos.mpr (hW i ω)).le

lemma measurable_invWeightSum {Ω : Type*} [MeasurableSpace Ω] {W : ℕ → Ω → ℝ}
    (hW : ∀ i, Measurable (W i)) (n : ℕ) : Measurable (invWeightSum W n) := by
  have heq : invWeightSum W n = fun ω ↦ ∑ i ∈ Finset.range n, (W i ω)⁻¹ :=
    funext (invWeightSum_def W n)
  rw [heq]
  exact Finset.measurable_sum _ fun i _ ↦ (hW i).inv

/-- Weighted least squares (and Gaussian MLE) estimate `μ̂_n = (∑ X_i / W_i) / (∑ W_i^{-1})`
(Eq. (6)). -/
noncomputable def wlsEstimate {Ω : Type*} (X W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, X i ω / W i ω) / invWeightSum W n ω

/-- Definitional unfolding of `wlsEstimate`. -/
lemma wlsEstimate_def {Ω : Type*} (X W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    wlsEstimate X W n ω = (∑ i ∈ Finset.range n, X i ω / W i ω) / invWeightSum W n ω := by rfl

lemma measurable_wlsEstimate {Ω : Type*} [MeasurableSpace Ω] {X W : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hW : ∀ i, Measurable (W i)) (n : ℕ) :
    Measurable (wlsEstimate X W n) := by
  have heq : wlsEstimate X W n =
      fun ω ↦ (∑ i ∈ Finset.range n, X i ω / W i ω) / invWeightSum W n ω :=
    funext (wlsEstimate_def X W n)
  rw [heq]
  exact (Finset.measurable_sum _ fun i _ ↦ (hX i).div (hW i)).div (measurable_invWeightSum hW n)

end Papers.arxiv_2605_00198
