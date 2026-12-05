module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Lorenzon, Francesco Regazzoni,
   "Optimal Transport Dropout for Structured Predictive Uncertainty", arXiv:2609.33377 (v1),
   https://arxiv.org/abs/2609.33377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.EnergyDistance.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Sign
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Distributions.EnergyDistance.Properness
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact

/-!
# Energy Score Optimization for Location–Scale, Two-Point, and Mean-Constrained Families

Formalization of the general centred location–scale family proposition, residual scaling and
symmetry, interior first-order optimality condition, symmetric two-point predictive family, and
mean-constraint non-attainment theorem from the preliminary theoretical analysis of Lorenzon and
Regazzoni, *Optimal Transport Dropout for Structured Predictive Uncertainty* (`arXiv:2609.33377v1`).
All proofs rely strictly on standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2609.33377».locationScaleLaw`, `locationScaleScore`,
  `energyScore_locationScaleLaw`: pushforward law $P_s = \mathcal{L}(\mu + s X)$ and its
  Energy Score representation $S_{\mathrm{ES}}(P_s, y) = \mathbb{E}|e + s X| - \frac{s}{2}
  \mathbb{E}|X - X'|$.
- `convexOn_locationScaleScore`, `abs_sub_locationScaleScore_le`, `continuous_locationScaleScore`:
  convexity, global Lipschitz bound, and continuity in the scale parameter $s$.
- `integral_prod_abs_sub_pos_of_nondegenerate`, `self_dispersion_gap_pos_of_nondegenerate`,
  `strictMonoOn_locationScaleScore_zero`, `locationScale_zero_residual_unique_min`: strict
  positivity of self-dispersion and its gap, and unique minimizer at $s = 0$ when $e = 0$.
- `hasDerivWithinAt_locationScaleScore_zero`, `not_isLocalMinOn_zero_of_ne_zero`,
  `tendsto_locationScaleScore_div_atTop`, `tendsto_locationScaleScore_atTop`,
  `exists_isMinOn_locationScaleScore_and_pos`: negative right derivative at $s = 0$, coercivity
  at infinity, and existence and strict positivity of global minimizers when $e \neq 0$.
- `locationScaleScore_abs_mul`, `isMinOn_locationScaleScore_abs_mul_iff`,
  `locationScaleScore_symm_of_map_neg`, `isMinOn_locationScaleScore_of_symm`,
  `hasDerivAt_locationScaleScore_of_measure_zero`, `integral_mul_sign_eq_of_isMinOn`: residual
  scaling, symmetry, and interior first-order optimality condition.
- `symmetricTwoPointLaw`, `energyScore_symmetricTwoPointLaw`,
  `isUniqueMinOn_symmetricTwoPointLaw`: symmetric two-point predictive family and unique optimal
  dispersion $a_* = |e|$.
- `meanConstrainedWitness`, `isProbabilityMeasure_meanConstrainedWitness`,
  `integral_id_meanConstrainedWitness`, `energyScore_meanConstrainedWitness_zero`,
  `sInf_energyScore_mean_eq_zero`, `not_exists_min_energyScore_mean_ne_zero`: infimum $0$ and
  non-attainment under a predictive mean constraint alone.
- `witness_gaussianReal_pos_min`, `witness_rademacherMeasure_pos_min`,
  `witness_centered_expMeasure_pos_min`: non-degenerate Gaussian, Rademacher, and centered
  exponential witnesses.

## Source correspondence

* `main.tex` (`\label{sec:appendix_es}`, Appendix B,
  `arXiv:2609.33377v1`):
  - General Centred Location--Scale Families (`lines 594–673`): `locationScaleLaw`,
    `locationScaleScore`, `energyScore_locationScaleLaw`, `convexOn_locationScaleScore`,
    `abs_sub_locationScaleScore_le`, `continuous_locationScaleScore`,
    `integral_prod_abs_sub_pos_of_nondegenerate`, `self_dispersion_gap_pos_of_nondegenerate`,
    `locationScaleScore_zero_residual`, `strictMonoOn_locationScaleScore_zero`,
    `locationScale_zero_residual_unique_min`, `hasDerivAt_locationScaleScore_of_measure_zero`,
    `hasDerivWithinAt_locationScaleScore_zero`, `not_isLocalMinOn_zero_of_ne_zero`,
    `tendsto_locationScaleScore_div_atTop`, `tendsto_locationScaleScore_atTop`,
    `exists_isMinOn_locationScaleScore_and_pos`.
  - Scaling with residual and symmetry (`lines 675–699`): `locationScaleScore_abs_mul`,
    `isMinOn_locationScaleScore_abs_mul_iff`, `locationScaleScore_symm_of_map_neg`,
    `isMinOn_locationScaleScore_of_symm`.
  - Interior first-order optimality (`lines 700–707`): `integral_mul_sign_eq_of_isMinOn`.
  - Symmetric two-point predictive family (`lines 709–734`): `symmetricTwoPointLaw`,
    `energyScore_symmetricTwoPointLaw`, `isUniqueMinOn_symmetricTwoPointLaw`.
  - Mean-constraint non-attainment (`lines 736–760`): `meanConstrainedWitness`,
    `isProbabilityMeasure_meanConstrainedWitness`, `integral_id_meanConstrainedWitness`,
    `energyScore_meanConstrainedWitness_zero`, `sInf_energyScore_mean_eq_zero`,
    `not_exists_min_energyScore_mean_ne_zero`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2609_33377

/-! ### Centred Location–Scale Predictive Family -/

section LocationScale

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Predictive law `P_s = ℒ(μ + s X)` of a location–scale family generated by `X : Ω → ℝ`
under `P` with location `μ` and scale `s`. -/
noncomputable def locationScaleLaw (P : Measure Ω) (X : Ω → ℝ) (μ s : ℝ) : Measure ℝ :=
  P.map (fun ω ↦ μ + s * X ω)

/-- Definitional expansion of `locationScaleLaw`. -/
theorem locationScaleLaw_def (P : Measure Ω) (X : Ω → ℝ) (μ s : ℝ) :
    locationScaleLaw P X μ s = P.map (fun ω ↦ μ + s * X ω) := by
  unfold locationScaleLaw; rfl

/-- Energy score objective `s ↦ E|e + s X| - (s / 2) E|X - X'|` for a location–scale family
with residual `e = μ - y` and scale `s`. -/
noncomputable def locationScaleScore (P : Measure Ω) (X : Ω → ℝ) (e s : ℝ) : ℝ :=
  (∫ ω, |e + s * X ω| ∂P) - (s / 2) * ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P)

/-- Definitional expansion of `locationScaleScore`. -/
theorem locationScaleScore_def (P : Measure Ω) (X : Ω → ℝ) (e s : ℝ) :
    locationScaleScore P X e s =
      (∫ ω, |e + s * X ω| ∂P) - (s / 2) * ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P) := by
  unfold locationScaleScore; rfl

/-- At scale `s = 0` under a probability measure, `locationScaleScore` reduces to `|e|`. -/
@[simp]
theorem locationScaleScore_zero (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) (e : ℝ) :
    locationScaleScore P X e 0 = |e| := by
  simp [locationScaleScore_def]

private lemma integrable_abs_add_mul {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (e s : ℝ) :
    Integrable (fun ω ↦ |e + s * X ω|) P :=
  ((integrable_const e).add (hX.const_mul s)).norm

private lemma integrable_prod_abs_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) :
    Integrable (fun p : Ω × Ω ↦ |X p.1 - X p.2|) (P.prod P) :=
  ((hX.comp_fst P).sub (hX.comp_snd P)).norm

private lemma integral_prod_abs_sub_nonneg (P : Measure Ω) (X : Ω → ℝ) :
    0 ≤ ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P) :=
  integral_nonneg fun _ ↦ abs_nonneg _

/-- Representation of `ProbabilityTheory.energyScore` on `locationScaleLaw P X μ s` for `0 ≤ s`
in terms of the residual `e = μ - y`. -/
theorem energyScore_locationScaleLaw {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hXm : AEMeasurable X P) (μ y : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ProbabilityTheory.energyScore (locationScaleLaw P X μ s) y =
      locationScaleScore P X (μ - y) s := by
  rw [ProbabilityTheory.energyScore_def, locationScaleLaw_def, locationScaleScore_def]
  have hf_ae : AEMeasurable (fun ω ↦ μ + s * X ω) P :=
    aemeasurable_const.add (aemeasurable_const.mul hXm)
  have hfirst : ∫ x, ‖x - y‖ ∂(P.map (fun ω ↦ μ + s * X ω)) =
      ∫ ω, |(μ - y) + s * X ω| ∂P := by
    rw [integral_map (f := fun x : ℝ ↦ ‖x - y‖) hf_ae
      (continuous_sub_right y).norm.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs]; ring_nf
  set X' : Ω → ℝ := hXm.mk X
  have hf'_meas : Measurable (fun ω ↦ μ + s * X' ω) :=
    measurable_const.add (measurable_const.mul hXm.measurable_mk)
  have hmap_eq : P.map (fun ω ↦ μ + s * X ω) = P.map (fun ω ↦ μ + s * X' ω) :=
    Measure.map_congr (by filter_upwards [hXm.ae_eq_mk] with ω hω; simp [X', hω])
  have hsecond : ∫ p : ℝ × ℝ, ‖p.1 - p.2‖ ∂((P.map (fun ω ↦ μ + s * X ω)).prod
      (P.map (fun ω ↦ μ + s * X ω))) =
      s * ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P) := by
    rw [hmap_eq, Measure.map_prod_map P P hf'_meas hf'_meas,
      integral_map (f := fun p : ℝ × ℝ ↦ ‖p.1 - p.2‖) (hf'_meas.prodMap hf'_meas).aemeasurable
        (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable]
    dsimp only [Prod.map]
    have hsimp : (fun p : Ω × Ω ↦ ‖(μ + s * X' p.1) - (μ + s * X' p.2)‖) =
        fun p : Ω × Ω ↦ s * |X' p.1 - X' p.2| := by
      ext p; rw [Real.norm_eq_abs]
      have hsub : (μ + s * X' p.1) - (μ + s * X' p.2) = s * (X' p.1 - X' p.2) := by ring
      rw [hsub, abs_mul, abs_of_nonneg hs]
    rw [hsimp, integral_const_mul]
    congr 1
    refine integral_congr_ae ?_
    have h1 : (fun p : Ω × Ω ↦ X p.1) =ᵐ[P.prod P] fun p : Ω × Ω ↦ X' p.1 :=
      QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst hXm.ae_eq_mk
    have h2 : (fun p : Ω × Ω ↦ X p.2) =ᵐ[P.prod P] fun p : Ω × Ω ↦ X' p.2 :=
      QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_snd hXm.ae_eq_mk
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hp1, hp2]
  rw [hfirst, hsecond]; ring

/-- The location–scale energy score `s ↦ locationScaleScore P X e s` is convex on `[0, ∞)`. -/
theorem convexOn_locationScaleScore {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (e : ℝ) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (locationScaleScore P X e) := by
  refine ⟨convex_Ici 0, fun s _ t _ a b ha hb hab ↦ ?_⟩
  simp only [locationScaleScore_def, smul_eq_mul]
  have hle : ∫ ω, |e + (a * s + b * t) * X ω| ∂P ≤
      ∫ ω, (a * |e + s * X ω| + b * |e + t * X ω|) ∂P := by
    refine integral_mono (integrable_abs_add_mul hX e (a * s + b * t))
      (((integrable_abs_add_mul hX e s).const_mul a).add
        ((integrable_abs_add_mul hX e t).const_mul b)) fun ω ↦ ?_
    have hcomb : e + (a * s + b * t) * X ω = a * (e + s * X ω) + b * (e + t * X ω) := by
      calc e + (a * s + b * t) * X ω
          = (a + b) * e + (a * s + b * t) * X ω := by rw [hab, one_mul]
        _ = a * (e + s * X ω) + b * (e + t * X ω) := by ring
    rw [hcomb]
    calc |a * (e + s * X ω) + b * (e + t * X ω)|
        ≤ |a * (e + s * X ω)| + |b * (e + t * X ω)| := abs_add_le _ _
      _ = a * |e + s * X ω| + b * |e + t * X ω| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  rw [integral_add ((integrable_abs_add_mul hX e s).const_mul a)
      ((integrable_abs_add_mul hX e t).const_mul b),
    integral_const_mul, integral_const_mul] at hle
  linarith

/-- Global Lipschitz bound for `s ↦ locationScaleScore P X e s`. -/
theorem abs_sub_locationScaleScore_le {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (e s t : ℝ) :
    |locationScaleScore P X e s - locationScaleScore P X e t| ≤
      ((∫ ω, |X ω| ∂P) + (1 / 2 : ℝ) * ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P)) * |s - t| := by
  set D : ℝ := ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P)
  have hD : 0 ≤ D := integral_prod_abs_sub_nonneg P X
  have hfirst : |(∫ ω, |e + s * X ω| ∂P) - (∫ ω, |e + t * X ω| ∂P)| ≤
      (∫ ω, |X ω| ∂P) * |s - t| := by
    rw [← integral_sub (integrable_abs_add_mul hX e s) (integrable_abs_add_mul hX e t)]
    calc |∫ ω, (|e + s * X ω| - |e + t * X ω|) ∂P|
        ≤ ∫ ω, abs (|e + s * X ω| - |e + t * X ω|) ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, |s - t| * |X ω| ∂P := by
        refine integral_mono
          ((integrable_abs_add_mul hX e s).sub (integrable_abs_add_mul hX e t)).abs
          (hX.abs.const_mul |s - t|) fun ω ↦ ?_
        calc abs (|e + s * X ω| - |e + t * X ω|)
            ≤ |(e + s * X ω) - (e + t * X ω)| := abs_abs_sub_abs_le_abs_sub _ _
          _ = |(s - t) * X ω| := by congr 1; ring
          _ = |s - t| * |X ω| := abs_mul _ _
      _ = (∫ ω, |X ω| ∂P) * |s - t| := by rw [integral_const_mul]; ring
  have hsecond : |(s / 2) * D - (t / 2) * D| = (1 / 2 : ℝ) * D * |s - t| := by
    have hfactor : (s / 2) * D - (t / 2) * D = (1 / 2 : ℝ) * D * (s - t) := by ring
    rw [hfactor, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg hD]
  rw [locationScaleScore_def, locationScaleScore_def]
  have hrearr :
      ((∫ ω, |e + s * X ω| ∂P) - (s / 2) * D) - ((∫ ω, |e + t * X ω| ∂P) - (t / 2) * D) =
        ((∫ ω, |e + s * X ω| ∂P) - (∫ ω, |e + t * X ω| ∂P)) - ((s / 2) * D - (t / 2) * D) := by
    ring
  rw [hrearr]
  calc |((∫ ω, |e + s * X ω| ∂P) - (∫ ω, |e + t * X ω| ∂P)) - ((s / 2) * D - (t / 2) * D)|
      ≤ |(∫ ω, |e + s * X ω| ∂P) - (∫ ω, |e + t * X ω| ∂P)| + |(s / 2) * D - (t / 2) * D| :=
        abs_sub _ _
    _ ≤ (∫ ω, |X ω| ∂P) * |s - t| + (1 / 2 : ℝ) * D * |s - t| := by linarith [hfirst, hsecond]
    _ = ((∫ ω, |X ω| ∂P) + (1 / 2 : ℝ) * D) * |s - t| := by ring

/-- Continuity of `s ↦ locationScaleScore P X e s` on `ℝ`. -/
theorem continuous_locationScaleScore {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (e : ℝ) :
    Continuous (locationScaleScore P X e) := by
  set L : ℝ := (∫ ω, |X ω| ∂P) + (1 / 2 : ℝ) * ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P)
  have hL : 0 ≤ L := add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
    (mul_nonneg (by positivity) (integral_prod_abs_sub_nonneg P X))
  refine Metric.continuous_iff.mpr fun s ε hε ↦ ⟨ε / (L + 1), by positivity, fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢
  calc |locationScaleScore P X e t - locationScaleScore P X e s|
      ≤ L * |t - s| := abs_sub_locationScaleScore_le hX e t s
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left ht.le hL
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < L + 1)]
      nlinarith

private lemma map_ne_dirac_of_nondegenerate {P : Measure Ω}
    {X : Ω → ℝ} (hXm : AEMeasurable X P) (hnd : ∀ c : ℝ, ¬ (X =ᵐ[P] fun _ ↦ c)) (c : ℝ) :
    P.map X ≠ Measure.dirac c := by
  intro heq; apply hnd c
  rw [Filter.EventuallyEq, ae_iff]
  have hmeas : MeasurableSet ({c}ᶜ : Set ℝ) := (measurableSet_singleton c).compl
  have h1 : P {ω | ¬ X ω = c} = P (X ⁻¹' ({c}ᶜ : Set ℝ)) := rfl
  rw [h1, ← Measure.map_apply_of_aemeasurable hXm hmeas, heq, Measure.dirac_apply' _ hmeas]
  simp

/-- For a non-degenerate integrable random variable `X`, the self-dispersion `E|X - X'|` is
strictly positive. -/
theorem integral_prod_abs_sub_pos_of_nondegenerate {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (hnd : ∀ c : ℝ, ¬ (X =ᵐ[P] fun _ ↦ c)) :
    0 < ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P) := by
  refine lt_of_le_of_ne (integral_prod_abs_sub_nonneg P X) (Ne.symm fun hzero ↦ ?_)
  have hae : (fun p : Ω × Ω ↦ |X p.1 - X p.2|) =ᵐ[P.prod P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (integrable_prod_abs_sub hX)).mp hzero
  have hae_eq : ∀ᵐ p ∂(P.prod P), X p.1 = X p.2 := by
    filter_upwards [hae] with p hp; exact sub_eq_zero.mp (abs_eq_zero.mp hp)
  obtain ⟨ω₁, hω₁⟩ := (Measure.ae_ae_of_ae_prod hae_eq).exists
  refine hnd (X ω₁) ?_
  filter_upwards [hω₁] with ω₂ hω₂; exact hω₂.symm

/-- For a non-degenerate integrable random variable `X`, the self-dispersion gap
`E|X| - (1 / 2) E|X - X'| = ES(ℒ(X), 0)` is strictly positive. -/
theorem self_dispersion_gap_pos_of_nondegenerate {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (hnd : ∀ c : ℝ, ¬ (X =ᵐ[P] fun _ ↦ c)) :
    0 < (∫ ω, |X ω| ∂P) - (1 / 2 : ℝ) * ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P) := by
  have hXm : AEMeasurable X P := hX.aemeasurable
  have : IsProbabilityMeasure (P.map X) := ⟨by
    rw [Measure.map_apply_of_aemeasurable hXm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hint_map : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hXm).mpr hX
  have hpos : 0 < ProbabilityTheory.energyScore (P.map X) 0 :=
    ProbabilityTheory.energyScore_dirac_lt_of_ne hint_map
      (map_ne_dirac_of_nondegenerate hXm hnd 0)
  have hlaw : locationScaleLaw P X 0 1 = P.map X := by
    rw [locationScaleLaw_def]; congr 1; ext ω; ring
  have hscore : ProbabilityTheory.energyScore (P.map X) 0 =
      (∫ ω, |X ω| ∂P) - (1 / 2 : ℝ) * ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P) := by
    rw [← hlaw, energyScore_locationScaleLaw hXm 0 0 (by norm_num : (0 : ℝ) ≤ 1),
      locationScaleScore_def]
    simp
  linarith

/-- Factorization of `locationScaleScore` at zero residual `e = 0` for `0 ≤ s`. -/
theorem locationScaleScore_zero_residual {P : Measure Ω} {X : Ω → ℝ} {s : ℝ} (hs : 0 ≤ s) :
    locationScaleScore P X 0 s =
      s * ((∫ ω, |X ω| ∂P) - (1 / 2 : ℝ) * ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P)) := by
  rw [locationScaleScore_def]
  have h1 : ∫ ω, |0 + s * X ω| ∂P = s * ∫ ω, |X ω| ∂P := by
    have hfun : (fun ω ↦ |0 + s * X ω|) = fun ω ↦ s * |X ω| := by
      ext ω; rw [zero_add, abs_mul, abs_of_nonneg hs]
    rw [hfun, integral_const_mul]
  rw [h1]; ring

/-- When the residual `e = 0`, `s ↦ locationScaleScore P X 0 s` is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_locationScaleScore_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (hnd : ∀ c : ℝ, ¬ (X =ᵐ[P] fun _ ↦ c)) :
    StrictMonoOn (locationScaleScore P X 0) (Set.Ici (0 : ℝ)) := by
  intro s hs t ht hst
  rw [locationScaleScore_zero_residual hs, locationScaleScore_zero_residual ht]
  exact mul_lt_mul_of_pos_right hst (self_dispersion_gap_pos_of_nondegenerate hX hnd)

/-- When the residual `e = 0`, `s = 0` is the unique global minimizer of
`locationScaleScore P X 0` on `[0, ∞)`. -/
theorem locationScale_zero_residual_unique_min {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (hnd : ∀ c : ℝ, ¬ (X =ᵐ[P] fun _ ↦ c)) :
    IsMinOn (locationScaleScore P X 0) (Set.Ici (0 : ℝ)) 0 ∧
      ∀ s ∈ Set.Ici (0 : ℝ), IsMinOn (locationScaleScore P X 0) (Set.Ici (0 : ℝ)) s → s = 0 := by
  have hmono := strictMonoOn_locationScaleScore_zero hX hnd
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  refine ⟨fun s hs ↦ ?_, fun s hs hmin ↦ ?_⟩
  · rcases lt_or_eq_of_le hs with hpos | rfl
    · exact (hmono h0_mem hs hpos).le
    · exact le_rfl
  · by_contra hne
    have hlt := hmono h0_mem hs (lt_of_le_of_ne hs (Ne.symm hne))
    exact not_lt_of_ge (hmin h0_mem) hlt

private lemma hasDerivAt_abs_affine {e x s₀ : ℝ} (hne : e + s₀ * x ≠ 0) :
    HasDerivAt (fun s ↦ |e + s * x|) (x * Real.sign (e + s₀ * x)) s₀ := by
  have haff : HasDerivAt (fun s ↦ e + s * x) x s₀ := by
    simpa using ((hasDerivAt_id s₀).mul_const x).const_add e
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : (fun s ↦ |e + s * x|) =ᶠ[𝓝 s₀] fun s ↦ -(e + s * x) := by
      filter_upwards [haff.continuousAt.eventually (gt_mem_nhds hlt)] with s hs
      exact abs_of_neg hs
    rw [Real.sign_of_neg hlt, mul_neg_one]
    exact haff.neg.congr_of_eventuallyEq hev
  · have hev : (fun s ↦ |e + s * x|) =ᶠ[𝓝 s₀] fun s ↦ e + s * x := by
      filter_upwards [haff.continuousAt.eventually (lt_mem_nhds hgt)] with s hs
      exact abs_of_pos hs
    rw [Real.sign_of_pos hgt, mul_one]
    exact haff.congr_of_eventuallyEq hev

private lemma hasDerivAt_integral_abs_affine {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (e s₀ : ℝ) (hae : ∀ᵐ ω ∂P, e + s₀ * X ω ≠ 0) :
    HasDerivAt (fun s ↦ ∫ ω, |e + s * X ω| ∂P)
      (∫ ω, X ω * Real.sign (e + s₀ * X ω) ∂P) s₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_eq : ∀ᶠ s in 𝓝[≠] s₀,
      slope (fun s ↦ ∫ ω, |e + s * X ω| ∂P) s₀ s =
        ∫ ω, (s - s₀)⁻¹ * (|e + s * X ω| - |e + s₀ * X ω|) ∂P := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    rw [slope_def_field, div_eq_inv_mul, ← integral_sub (integrable_abs_add_mul hX e s)
      (integrable_abs_add_mul hX e s₀), ← integral_const_mul]
  refine (Filter.tendsto_congr' hslope_eq).mpr ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ |X ω|) ?_ ?_ hX.abs ?_
  · exact Filter.Eventually.of_forall fun s ↦
      ((integrable_abs_add_mul hX e s).sub
        (integrable_abs_add_mul hX e s₀)).aestronglyMeasurable.const_mul _
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_inv]
    calc |s - s₀|⁻¹ * abs (|e + s * X ω| - |e + s₀ * X ω|)
        ≤ |s - s₀|⁻¹ * |(e + s * X ω) - (e + s₀ * X ω)| :=
          mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (inv_nonneg.mpr (abs_nonneg _))
      _ = |s - s₀|⁻¹ * (|s - s₀| * |X ω|) := by
          congr 1; have hsub : (e + s * X ω) - (e + s₀ * X ω) = (s - s₀) * X ω := by ring
          rw [hsub, abs_mul]
      _ = |X ω| := inv_mul_cancel_left₀ (abs_ne_zero.mpr hne) _
  · filter_upwards [hae] with ω hω
    refine (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_abs_affine hω)).congr fun s ↦ ?_
    rw [slope_def_field, div_eq_inv_mul]

/-- Differentiability of `locationScaleScore P X e` at any scale `s₀` where `e + s₀ X ≠ 0`
almost surely. -/
theorem hasDerivAt_locationScaleScore_of_measure_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (e s₀ : ℝ)
    (hzero : P {ω | e + s₀ * X ω = 0} = 0) :
    HasDerivAt (locationScaleScore P X e)
      ((∫ ω, X ω * Real.sign (e + s₀ * X ω) ∂P) -
        (1 / 2 : ℝ) * ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P)) s₀ := by
  have hae : ∀ᵐ ω ∂P, e + s₀ * X ω ≠ 0 := by rw [ae_iff]; simpa using hzero
  have h1 := hasDerivAt_integral_abs_affine hX e s₀ hae
  set D : ℝ := ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P)
  have h2 : HasDerivAt (fun s : ℝ ↦ (s / 2) * D) ((1 / 2 : ℝ) * D) s₀ := by
    have hlin := (hasDerivAt_id s₀).mul_const ((1 / 2 : ℝ) * D)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hlin
  have hfun : locationScaleScore P X e = fun s ↦ (∫ ω, |e + s * X ω| ∂P) - (s / 2) * D := by
    ext s; exact locationScaleScore_def P X e s
  rw [hfun]
  exact h1.sub h2

/-- When `e ≠ 0` and `E[X] = 0`, the right derivative of `locationScaleScore P X e` at `s = 0`
equals `-(1 / 2) E|X - X'|`. -/
theorem hasDerivWithinAt_locationScaleScore_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (hmean : ∫ ω, X ω ∂P = 0) {e : ℝ} (he : e ≠ 0) :
    HasDerivWithinAt (locationScaleScore P X e)
      (-(1 / 2 : ℝ) * ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P)) (Set.Ici (0 : ℝ)) 0 := by
  have hzero : P {ω | e + 0 * X ω = 0} = 0 := by
    have hempty : {ω : Ω | e + 0 * X ω = 0} = ∅ := by ext ω; simp [he]
    rw [hempty, measure_empty]
  have hd := hasDerivAt_locationScaleScore_of_measure_zero hX e 0 hzero
  have h0 : ∫ ω, X ω * Real.sign (e + 0 * X ω) ∂P = 0 := by
    simp only [zero_mul, add_zero, integral_mul_const, hmean, zero_mul]
  rw [h0, zero_sub] at hd
  have hneg : -((1 / 2 : ℝ) * ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P)) =
      -(1 / 2 : ℝ) * ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P) := by ring
  rw [hneg] at hd
  exact hd.hasDerivWithinAt

/-- When `e ≠ 0` and `X` is centred and non-degenerate, `s = 0` is not a local minimizer of
`locationScaleScore P X e` on `[0, ∞)`. -/
theorem not_isLocalMinOn_zero_of_ne_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (hmean : ∫ ω, X ω ∂P = 0)
    (hnd : ∀ c : ℝ, ¬ (X =ᵐ[P] fun _ ↦ c)) {e : ℝ} (he : e ≠ 0) :
    ¬ IsLocalMinOn (locationScaleScore P X e) (Set.Ici (0 : ℝ)) 0 := by
  intro hmin
  set d : ℝ := -(1 / 2 : ℝ) * ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P)
  have hd_neg : d < 0 := by
    have hD := integral_prod_abs_sub_pos_of_nondegenerate hX hnd
    dsimp [d]; linarith
  have hderiv := hasDerivWithinAt_locationScaleScore_zero hX hmean he
  have hslope : Tendsto (slope (locationScaleScore P X e) 0) (𝓝[>] (0 : ℝ)) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ⟨le_of_lt hx, ne_of_gt hx⟩)
  have hev_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hev_neg := hslope.eventually (gt_mem_nhds hd_neg)
  have hev_min : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      locationScaleScore P X e 0 ≤ locationScaleScore P X e s :=
    hmin.filter_mono (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  obtain ⟨s, hs_pos, hs_neg, hs_ge⟩ := (hev_pos.and (hev_neg.and hev_min)).exists
  rw [slope_def_field, sub_zero] at hs_neg
  have hge0 : 0 ≤ (locationScaleScore P X e s - locationScaleScore P X e 0) / s :=
    div_nonneg (sub_nonneg.mpr hs_ge) hs_pos.le
  linarith

/-- Asymptotic slope `locationScaleScore P X e s / s → E|X| - (1 / 2) E|X - X'|` as `s → ∞`. -/
theorem tendsto_locationScaleScore_div_atTop {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (e : ℝ) :
    Tendsto (fun s ↦ locationScaleScore P X e s / s) atTop
      (𝓝 ((∫ ω, |X ω| ∂P) - (1 / 2 : ℝ) * ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P))) := by
  set c : ℝ := (∫ ω, |X ω| ∂P) - (1 / 2 : ℝ) * ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨|e| / ε + 1, fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := by
    have : 0 ≤ |e| / ε := div_nonneg (abs_nonneg e) hε.le
    linarith
  have hdiv : locationScaleScore P X e s / s - c = ∫ ω, (|X ω + e / s| - |X ω|) ∂P := by
    have hterm : (∫ ω, |e + s * X ω| ∂P) / s = ∫ ω, |X ω + e / s| ∂P := by
      rw [div_eq_inv_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [← abs_of_nonneg (inv_nonneg.mpr hs_pos.le), ← abs_mul]
      congr 1; field_simp [hs_pos.ne']; ring
    have hsplit : locationScaleScore P X e s / s =
        (∫ ω, |e + s * X ω| ∂P) / s -
          (1 / 2 : ℝ) * ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P) := by
      rw [locationScaleScore_def, sub_div]; congr 1; field_simp [hs_pos.ne']
    rw [hsplit, hterm]; dsimp [c]
    have hsub : (∫ ω, |X ω + e / s| ∂P) - (∫ ω, |X ω| ∂P) =
        ∫ ω, (|X ω + e / s| - |X ω|) ∂P :=
      (integral_sub (hX.add (integrable_const (e / s))).abs hX.abs).symm
    linarith
  rw [Real.dist_eq, hdiv]
  calc |∫ ω, (|X ω + e / s| - |X ω|) ∂P|
      ≤ ∫ ω, abs (|X ω + e / s| - |X ω|) ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ _ω, |e| / s ∂P := by
      refine integral_mono
        ((hX.add (integrable_const (e / s))).abs.sub hX.abs).abs
        (integrable_const _) fun ω ↦ ?_
      calc abs (|X ω + e / s| - |X ω|)
          ≤ |(X ω + e / s) - X ω| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |e / s| := by ring_nf
        _ = |e| / s := by rw [abs_div, abs_of_pos hs_pos]
    _ = |e| / s := by simp
    _ < ε := by
      rw [div_lt_iff₀ hs_pos]
      have := (div_lt_iff₀ hε).mp (by linarith : |e| / ε < s)
      linarith

/-- Coercivity: for any non-degenerate integrable random variable `X`,
`locationScaleScore P X e s → +∞` as `s → +∞`. -/
theorem tendsto_locationScaleScore_atTop {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (hnd : ∀ c : ℝ, ¬ (X =ᵐ[P] fun _ ↦ c)) (e : ℝ) :
    Tendsto (locationScaleScore P X e) atTop atTop := by
  set c : ℝ := (∫ ω, |X ω| ∂P) - (1 / 2 : ℝ) * ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P)
  have hc : 0 < c := self_dispersion_gap_pos_of_nondegenerate hX hnd
  have hlow : ∀ᶠ s in atTop, s * c - |e| ≤ locationScaleScore P X e s := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
    have hint : s * (∫ ω, |X ω| ∂P) - |e| ≤ ∫ ω, |e + s * X ω| ∂P := by
      have hconst : ∫ _ω : Ω, |e| ∂P = |e| := by simp
      rw [← integral_const_mul, ← hconst,
        ← integral_sub (hX.abs.const_mul s) (integrable_const |e|)]
      refine integral_mono ((hX.abs.const_mul s).sub (integrable_const |e|))
        (integrable_abs_add_mul hX e s) fun ω ↦ ?_
      have htri : |s * X ω| ≤ |e + s * X ω| + |e| := by
        calc |s * X ω| = |(e + s * X ω) - e| := by congr 1; ring
          _ ≤ |e + s * X ω| + |e| := abs_sub _ _
      rw [abs_mul, abs_of_nonneg hs] at htri; linarith
    rw [locationScaleScore_def]; dsimp [c]; linarith
  exact tendsto_atTop_mono' atTop hlow
    ((tendsto_id.atTop_mul_const hc).atTop_add tendsto_const_nhds)

/-- Main proposition for non-zero residual (`e ≠ 0`): `locationScaleScore P X e` attains at least
one global minimum on `[0, ∞)`, and every global minimizer is strictly positive. -/
theorem exists_isMinOn_locationScaleScore_and_pos {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (hmean : ∫ ω, X ω ∂P = 0)
    (hnd : ∀ c : ℝ, ¬ (X =ᵐ[P] fun _ ↦ c)) {e : ℝ} (he : e ≠ 0) :
    (∃ sstar ∈ Set.Ici (0 : ℝ), IsMinOn (locationScaleScore P X e) (Set.Ici (0 : ℝ)) sstar) ∧
      ∀ sstar ∈ Set.Ici (0 : ℝ),
        IsMinOn (locationScaleScore P X e) (Set.Ici (0 : ℝ)) sstar → 0 < sstar := by
  have hcoerc := tendsto_locationScaleScore_atTop hX hnd e
  have hcont := continuous_locationScaleScore hX e
  constructor
  · obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
      (hcoerc.eventually (Filter.eventually_ge_atTop (locationScaleScore P X e 0)))
    set R : ℝ := max R₀ 0
    have hR : 0 ≤ R := le_max_right R₀ 0
    obtain ⟨sstar, hsstar_mem, hsstar_min⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hR) hcont.continuousOn
    refine ⟨sstar, hsstar_mem.1, fun s hs ↦ ?_⟩
    by_cases hle : s ≤ R
    · exact hsstar_min ⟨hs, hle⟩
    · exact (hsstar_min ⟨le_rfl, hR⟩).trans
        (hR₀ s ((le_max_left R₀ 0).trans (le_of_not_ge hle)))
  · intro sstar hsstar hmin
    rcases lt_or_eq_of_le hsstar with hpos | rfl
    · exact hpos
    · exact False.elim (not_isLocalMinOn_zero_of_ne_zero hX hmean hnd he hmin.isLocalMinOn)

/-! ### Residual Scaling, Symmetry, and First-Order Optimality -/

/-- Residual scaling identity: `locationScaleScore P X e (|e| * t) = |e| *
locationScaleScore P X (Real.sign e) t`. -/
theorem locationScaleScore_abs_mul (P : Measure Ω) (X : Ω → ℝ) (e t : ℝ) :
    locationScaleScore P X e (|e| * t) =
      |e| * locationScaleScore P X (Real.sign e) t := by
  rw [locationScaleScore_def, locationScaleScore_def]
  have h1 : ∫ ω, |e + (|e| * t) * X ω| ∂P = |e| * ∫ ω, |Real.sign e + t * X ω| ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have he : e = |e| * Real.sign e := by
      rcases lt_trichotomy e 0 with hneg | rfl | hpos
      · rw [abs_of_neg hneg, Real.sign_of_neg hneg]; ring
      · simp
      · rw [abs_of_pos hpos, Real.sign_of_pos hpos]; ring
    calc |e + (|e| * t) * X ω|
        = abs (|e| * (Real.sign e + t * X ω)) := by
          congr 1; linear_combination he
      _ = |e| * |Real.sign e + t * X ω| := by rw [abs_mul, abs_abs]
  rw [h1]; ring

/-- For `e ≠ 0`, `|e| * tstar` minimizes `locationScaleScore P X e` on `[0, ∞)` if and only if
`tstar` minimizes `locationScaleScore P X (Real.sign e)` on `[0, ∞)`. -/
theorem isMinOn_locationScaleScore_abs_mul_iff (P : Measure Ω) (X : Ω → ℝ)
    {e : ℝ} (he : e ≠ 0) (tstar : ℝ) :
    IsMinOn (locationScaleScore P X e) (Set.Ici (0 : ℝ)) (|e| * tstar) ↔
      IsMinOn (locationScaleScore P X (Real.sign e)) (Set.Ici (0 : ℝ)) tstar := by
  have he_pos : 0 < |e| := abs_pos.mpr he
  constructor
  · intro hmin t ht
    have hle : locationScaleScore P X e (|e| * tstar) ≤ locationScaleScore P X e (|e| * t) :=
      hmin (mul_nonneg he_pos.le ht)
    rw [locationScaleScore_abs_mul, locationScaleScore_abs_mul] at hle
    exact le_of_mul_le_mul_left hle he_pos
  · intro hmin s hs
    have hle : locationScaleScore P X (Real.sign e) tstar ≤
        locationScaleScore P X (Real.sign e) (s / |e|) := hmin (div_nonneg hs he_pos.le)
    have hmul := mul_le_mul_of_nonneg_left hle he_pos.le
    rw [← locationScaleScore_abs_mul, ← locationScaleScore_abs_mul,
      mul_div_cancel₀ s he_pos.ne'] at hmul
    exact hmul

/-- Symmetry: if the law of `X` is symmetric (`(P.map X).map (-·) = P.map X`), then the unit
positive and negative residual objectives coincide. -/
theorem locationScaleScore_symm_of_map_neg {P : Measure Ω} {X : Ω → ℝ}
    (hXm : AEMeasurable X P) (hsym : (P.map X).map (fun x : ℝ ↦ -x) = P.map X) (t : ℝ) :
    locationScaleScore P X (-1) t = locationScaleScore P X 1 t := by
  rw [locationScaleScore_def, locationScaleScore_def]; congr 1
  have hcont_neg : AEStronglyMeasurable (fun x : ℝ ↦ |-1 + t * x|) (P.map X) :=
    (continuous_const.add (continuous_const.mul continuous_id)).abs.aestronglyMeasurable
  have hcont_pos : AEStronglyMeasurable (fun x : ℝ ↦ |1 + t * x|) (P.map X) :=
    (continuous_const.add (continuous_const.mul continuous_id)).abs.aestronglyMeasurable
  calc ∫ ω, |-1 + t * X ω| ∂P
      = ∫ x, |-1 + t * x| ∂(P.map X) := (integral_map hXm hcont_neg).symm
    _ = ∫ x, |-1 + t * x| ∂((P.map X).map (fun x : ℝ ↦ -x)) := by rw [hsym]
    _ = ∫ x, |-1 + t * (-x)| ∂(P.map X) := by
        rw [integral_map measurable_neg.aemeasurable (by simpa [hsym] using hcont_neg)]
    _ = ∫ x, |1 + t * x| ∂(P.map X) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have h : -1 + t * (-x) = -(1 + t * x) := by ring
        rw [h, abs_neg]
    _ = ∫ ω, |1 + t * X ω| ∂P := integral_map hXm hcont_pos

/-- For a symmetric law `(P.map X).map (-·) = P.map X` and `e ≠ 0`, `|e| * tstar` minimizes
`locationScaleScore P X e` on `[0, ∞)` if and only if `tstar` minimizes
`locationScaleScore P X 1` on `[0, ∞)`, independent of the sign of `e`. -/
theorem isMinOn_locationScaleScore_of_symm {P : Measure Ω} {X : Ω → ℝ}
    (hXm : AEMeasurable X P) (hsym : (P.map X).map (fun x : ℝ ↦ -x) = P.map X)
    {e : ℝ} (he : e ≠ 0) (tstar : ℝ) :
    IsMinOn (locationScaleScore P X e) (Set.Ici (0 : ℝ)) (|e| * tstar) ↔
      IsMinOn (locationScaleScore P X 1) (Set.Ici (0 : ℝ)) tstar := by
  rw [isMinOn_locationScaleScore_abs_mul_iff P X he tstar]
  rcases lt_or_gt_of_ne he with hneg | hpos
  · rw [Real.sign_of_neg hneg]
    have hfun : locationScaleScore P X (-1) = locationScaleScore P X 1 :=
      funext (locationScaleScore_symm_of_map_neg hXm hsym)
    rw [hfun]
  · rw [Real.sign_of_pos hpos]

/-- Interior first-order optimality condition: if `sstar > 0` minimizes
`locationScaleScore P X e` on `[0, ∞)` and `P {ω | e + sstar * X ω = 0} = 0`, then
`E[X * sign(e + sstar * X)] = (1 / 2) E|X - X'|`. -/
theorem integral_mul_sign_eq_of_isMinOn {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) {e sstar : ℝ} (hs : 0 < sstar)
    (hmin : IsMinOn (locationScaleScore P X e) (Set.Ici (0 : ℝ)) sstar)
    (hzero : P {ω | e + sstar * X ω = 0} = 0) :
    ∫ ω, X ω * Real.sign (e + sstar * X ω) ∂P =
      (1 / 2 : ℝ) * ∫ p : Ω × Ω, |X p.1 - X p.2| ∂(P.prod P) := by
  have hd := hasDerivAt_locationScaleScore_of_measure_zero hX e sstar hzero
  have hloc : IsLocalMin (locationScaleScore P X e) sstar :=
    hmin.isLocalMin (Filter.mem_of_superset (Ioi_mem_nhds hs) Set.Ioi_subset_Ici_self)
  have hzero_deriv := hloc.hasDerivAt_eq_zero hd
  linarith

end LocationScale

/-! ### Symmetric Two-Point Predictive Family -/

section SymmetricTwoPoint

/-- Symmetric two-point predictive law `(1 / 2) δ_{μ - a} + (1 / 2) δ_{μ + a}`. -/
noncomputable def symmetricTwoPointLaw (μ a : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (μ - a) + (1 / 2 : ℝ≥0∞) • Measure.dirac (μ + a)

/-- Definitional expansion of `symmetricTwoPointLaw`. -/
theorem symmetricTwoPointLaw_def (μ a : ℝ) :
    symmetricTwoPointLaw μ a =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (μ - a) + (1 / 2 : ℝ≥0∞) • Measure.dirac (μ + a) := by
  unfold symmetricTwoPointLaw; rfl

/-- `symmetricTwoPointLaw μ a` is a probability measure for all `μ, a : ℝ`. -/
theorem isProbabilityMeasure_symmetricTwoPointLaw (μ a : ℝ) :
    IsProbabilityMeasure (symmetricTwoPointLaw μ a) := by
  refine ⟨?_⟩
  rw [symmetricTwoPointLaw_def]
  simp [ENNReal.inv_two_add_inv_two]

private lemma integrable_two_dirac {w₁ w₂ : ℝ≥0∞} (hw₁ : w₁ ≠ ⊤) (hw₂ : w₂ ≠ ⊤)
    (x₁ x₂ : ℝ) (f : ℝ → ℝ) :
    Integrable f (w₁ • Measure.dirac x₁ + w₂ • Measure.dirac x₂) :=
  ((integrable_dirac (by simp)).smul_measure hw₁).add_measure
    ((integrable_dirac (by simp)).smul_measure hw₂)

private lemma integral_two_dirac {w₁ w₂ : ℝ≥0∞} (hw₁ : w₁ ≠ ⊤) (hw₂ : w₂ ≠ ⊤)
    (x₁ x₂ : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(w₁ • Measure.dirac x₁ + w₂ • Measure.dirac x₂) =
      w₁.toReal * f x₁ + w₂.toReal * f x₂ := by
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure hw₁)
      ((integrable_dirac (by simp)).smul_measure hw₂),
    integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]

private lemma integrable_prod_two_dirac {w₁ w₂ : ℝ≥0∞} (hw₁ : w₁ ≠ ⊤) (hw₂ : w₂ ≠ ⊤)
    (x₁ x₂ : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ ‖p.1 - p.2‖)
      ((w₁ • Measure.dirac x₁ + w₂ • Measure.dirac x₂).prod
        (w₁ • Measure.dirac x₁ + w₂ • Measure.dirac x₂)) := by
  set ν := w₁ • Measure.dirac x₁ + w₂ • Measure.dirac x₂
  have : IsFiniteMeasure ν := ⟨by simp [ν, ENNReal.add_lt_top, hw₁.lt_top, hw₂.lt_top]⟩
  exact ProbabilityTheory.integrable_norm_sub_prod
    (integrable_two_dirac hw₁ hw₂ x₁ x₂ id) (integrable_two_dirac hw₁ hw₂ x₁ x₂ id)

/-- Closed-form Energy Score of the symmetric two-point family: for `0 ≤ a`,
`energyScore (symmetricTwoPointLaw μ a) (μ + e) = max |e| a - a / 2`. -/
theorem energyScore_symmetricTwoPointLaw (μ e : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ProbabilityTheory.energyScore (symmetricTwoPointLaw μ a) (μ + e) = max |e| a - a / 2 := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hhalf_toReal : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by simp
  have : IsProbabilityMeasure (symmetricTwoPointLaw μ a) :=
    isProbabilityMeasure_symmetricTwoPointLaw μ a
  rw [ProbabilityTheory.energyScore_def, symmetricTwoPointLaw_def]
  have hfirst : ∫ x, ‖x - (μ + e)‖ ∂((1 / 2 : ℝ≥0∞) • Measure.dirac (μ - a) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (μ + a)) = max |e| a := by
    rw [integral_two_dirac hhalf hhalf, hhalf_toReal]
    simp only [Real.norm_eq_abs]
    have h1 : μ - a - (μ + e) = -(e + a) := by ring
    have h2 : μ + a - (μ + e) = -(e - a) := by ring
    rw [h1, h2, abs_neg, abs_neg]
    rcases le_or_gt 0 e with he | he
    · rw [abs_of_nonneg he, abs_of_nonneg (by linarith)]
      rcases le_or_gt e a with hea | hea
      · rw [max_eq_right hea, abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_left hea.le, abs_of_pos (by linarith)]; ring
    · rw [abs_of_neg he, abs_of_neg (by linarith : e - a < 0)]
      rcases le_or_gt (-e) a with hea | hea
      · rw [max_eq_right hea, abs_of_nonneg (by linarith)]; ring
      · rw [max_eq_left hea.le, abs_of_neg (by linarith)]; ring
  have hsecond : ∫ p : ℝ × ℝ, ‖p.1 - p.2‖ ∂(((1 / 2 : ℝ≥0∞) • Measure.dirac (μ - a) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (μ + a)).prod
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (μ - a) + (1 / 2 : ℝ≥0∞) • Measure.dirac (μ + a))) = a := by
    rw [integral_prod _ (integrable_prod_two_dirac hhalf hhalf (μ - a) (μ + a)),
      integral_two_dirac hhalf hhalf, integral_two_dirac hhalf hhalf,
      integral_two_dirac hhalf hhalf, hhalf_toReal]
    simp only [Real.norm_eq_abs, sub_self, abs_zero]
    have h1 : μ - a - (μ + a) = -(2 * a) := by ring
    have h2 : μ + a - (μ - a) = 2 * a := by ring
    rw [h1, h2, abs_neg, abs_of_nonneg (by linarith)]; ring
  rw [hfirst, hsecond]; ring

/-- Unique minimizer of the symmetric two-point Energy Score: `a_* = |e|` is the unique global
minimizer on `[0, ∞)` with minimum value `|e| / 2`, strictly less than the deterministic score
`|e|` whenever `e ≠ 0`. -/
theorem isUniqueMinOn_symmetricTwoPointLaw (μ e : ℝ) :
    IsMinOn (fun a ↦ ProbabilityTheory.energyScore (symmetricTwoPointLaw μ a) (μ + e))
        (Set.Ici (0 : ℝ)) |e| ∧
      (∀ a ∈ Set.Ici (0 : ℝ),
        IsMinOn (fun a ↦ ProbabilityTheory.energyScore (symmetricTwoPointLaw μ a) (μ + e))
          (Set.Ici (0 : ℝ)) a → a = |e|) ∧
      ProbabilityTheory.energyScore (symmetricTwoPointLaw μ |e|) (μ + e) = |e| / 2 ∧
      (e ≠ 0 →
        ProbabilityTheory.energyScore (symmetricTwoPointLaw μ |e|) (μ + e) <
          ProbabilityTheory.energyScore (symmetricTwoPointLaw μ 0) (μ + e)) := by
  have hval : ProbabilityTheory.energyScore (symmetricTwoPointLaw μ |e|) (μ + e) = |e| / 2 := by
    rw [energyScore_symmetricTwoPointLaw μ e (abs_nonneg e), max_self]; ring
  have hmin : IsMinOn (fun a ↦ ProbabilityTheory.energyScore (symmetricTwoPointLaw μ a) (μ + e))
      (Set.Ici (0 : ℝ)) |e| := by
    intro a ha
    change ProbabilityTheory.energyScore (symmetricTwoPointLaw μ |e|) (μ + e) ≤
      ProbabilityTheory.energyScore (symmetricTwoPointLaw μ a) (μ + e)
    rw [hval, energyScore_symmetricTwoPointLaw μ e ha]
    rcases le_or_gt a |e| with hle | hgt
    · rw [max_eq_left hle]; linarith
    · rw [max_eq_right hgt.le]; linarith
  refine ⟨hmin, fun a ha hmina ↦ ?_, hval, fun he ↦ ?_⟩
  · have hle : ProbabilityTheory.energyScore (symmetricTwoPointLaw μ a) (μ + e) ≤ |e| / 2 := by
      simpa [hval] using hmina (abs_nonneg e)
    rw [energyScore_symmetricTwoPointLaw μ e ha] at hle
    rcases le_or_gt a |e| with h1 | h2
    · rw [max_eq_left h1] at hle; linarith
    · rw [max_eq_right h2.le] at hle; linarith
  · rw [hval, energyScore_symmetricTwoPointLaw μ e le_rfl, max_eq_left (abs_nonneg e)]
    linarith [abs_pos.mpr he]

end SymmetricTwoPoint

/-! ### Mean-Constraint Non-Attainment -/

section MeanConstraint

/-- Two-point witness law `P_p = (1 - p) δ_0 + p δ_{e / p}` having mean `e` for `p ∈ (0, 1)`. -/
noncomputable def meanConstrainedWitness (e p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac (e / p)

/-- Definitional expansion of `meanConstrainedWitness`. -/
theorem meanConstrainedWitness_def (e p : ℝ) :
    meanConstrainedWitness e p =
      ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac (e / p) := by
  unfold meanConstrainedWitness; rfl

/-- `meanConstrainedWitness e p` is a probability measure for `p ∈ [0, 1]`. -/
theorem isProbabilityMeasure_meanConstrainedWitness {e p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (meanConstrainedWitness e p) := by
  refine ⟨?_⟩
  rw [meanConstrainedWitness_def]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem, Set.mem_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1]
  simp

/-- For `p ∈ (0, 1)`, `meanConstrainedWitness e p` has mean `e`. -/
theorem integral_id_meanConstrainedWitness {e p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ x, x ∂(meanConstrainedWitness e p) = e := by
  rw [meanConstrainedWitness_def, integral_two_dirac ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2.le), ENNReal.toReal_ofReal hp.1.le,
    mul_zero, zero_add, mul_div_cancel₀ e hp.1.ne']

/-- For `p ∈ (0, 1)`, `energyScore (meanConstrainedWitness e p) 0 = p * |e|`. -/
theorem energyScore_meanConstrainedWitness_zero {e p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.energyScore (meanConstrainedWitness e p) 0 = p * |e| := by
  have : IsProbabilityMeasure (meanConstrainedWitness e p) :=
    isProbabilityMeasure_meanConstrainedWitness ⟨hp.1.le, hp.2.le⟩
  rw [ProbabilityTheory.energyScore_def, meanConstrainedWitness_def]
  have hfirst : ∫ x, ‖x - 0‖ ∂(ENNReal.ofReal (1 - p) • Measure.dirac 0 +
      ENNReal.ofReal p • Measure.dirac (e / p)) = |e| := by
    rw [integral_two_dirac ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2.le), ENNReal.toReal_ofReal hp.1.le]
    simp only [sub_zero, Real.norm_eq_abs, abs_zero, mul_zero, zero_add, abs_div, abs_of_pos hp.1]
    exact mul_div_cancel₀ |e| hp.1.ne'
  have hsecond : ∫ q : ℝ × ℝ, ‖q.1 - q.2‖ ∂((ENNReal.ofReal (1 - p) • Measure.dirac 0 +
      ENNReal.ofReal p • Measure.dirac (e / p)).prod
      (ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac (e / p))) =
      2 * (1 - p) * |e| := by
    rw [integral_prod _ (integrable_prod_two_dirac ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top 0 (e / p)),
      integral_two_dirac ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      integral_two_dirac ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      integral_two_dirac ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2.le), ENNReal.toReal_ofReal hp.1.le]
    simp only [Real.norm_eq_abs, sub_self, abs_zero, zero_sub, sub_zero, abs_neg,
      abs_div, abs_of_pos hp.1]
    have hmul : p * (|e| / p) = |e| := mul_div_cancel₀ |e| hp.1.ne'
    calc (1 - p) * ((1 - p) * 0 + p * (|e| / p)) + p * ((1 - p) * (|e| / p) + p * 0)
        = (1 - p) * (p * (|e| / p)) + (1 - p) * (p * (|e| / p)) := by ring
      _ = 2 * (1 - p) * |e| := by rw [hmul]; ring
  rw [hfirst, hsecond]; ring

/-- Under a mean constraint `E_μ[Y] = e` alone on finite-first-moment probability measures on `ℝ`,
the infimum of `energyScore μ 0` equals `0`. -/
theorem sInf_energyScore_mean_eq_zero (e : ℝ) :
    sInf {r : ℝ | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Integrable id μ ∧
      (∫ x, x ∂μ = e) ∧ r = ProbabilityTheory.energyScore μ 0} = 0 := by
  set S : Set ℝ := {r : ℝ | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Integrable id μ ∧
    (∫ x, x ∂μ = e) ∧ r = ProbabilityTheory.energyScore μ 0}
  have hmem : ∀ p ∈ Set.Ioo (0 : ℝ) 1, p * |e| ∈ S := by
    intro p hp
    refine ⟨meanConstrainedWitness e p,
      isProbabilityMeasure_meanConstrainedWitness ⟨hp.1.le, hp.2.le⟩, ?_,
      integral_id_meanConstrainedWitness hp,
      (energyScore_meanConstrainedWitness_zero hp).symm⟩
    rw [meanConstrainedWitness_def]
    exact integrable_two_dirac ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top 0 (e / p) id
  refine IsGLB.csInf_eq ⟨?_, ?_⟩ ⟨(1 / 2 : ℝ) * |e|, hmem (1 / 2) ⟨by norm_num, by norm_num⟩⟩
  · rintro r ⟨μ, hprob, hint, _, rfl⟩
    exact ProbabilityTheory.energyScore_nonneg hint 0
  · intro b hb
    by_contra hlt; push Not at hlt
    set p : ℝ := min (1 / 2 : ℝ) (b / (2 * (|e| + 1)))
    have hp_pos : 0 < p := lt_min (by norm_num) (by positivity)
    have hp_lt_one : p < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hle_b : b ≤ p * |e| := hb (hmem p ⟨hp_pos, hp_lt_one⟩)
    have hlt_b : p * |e| < b := by
      calc p * |e| ≤ (b / (2 * (|e| + 1))) * |e| :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg e)
        _ < b := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (|e| + 1))]
          nlinarith [abs_nonneg e]
    linarith

/-- When `e ≠ 0`, the infimum `0` of `energyScore μ 0` over finite-first-moment probability
measures with mean `e` is never attained. -/
theorem not_exists_min_energyScore_mean_ne_zero {e : ℝ} (he : e ≠ 0) :
    ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Integrable id μ ∧
      (∫ x, x ∂μ = e) ∧ ProbabilityTheory.energyScore μ 0 = 0 := by
  rintro ⟨μ, hprob, hint, hmean, hscore⟩
  have hdirac : μ = Measure.dirac 0 :=
    (ProbabilityTheory.energyScore_eq_zero_iff_dirac hint 0).mp hscore
  rw [hdirac, integral_dirac] at hmean
  exact he hmean.symm

end MeanConstraint

/-! ### Concrete Non-Degenerate Witnesses -/

section ConcreteWitnesses

/-- The standard Gaussian `gaussianReal 0 1` with `X = id` is integrable, centered, and
non-degenerate, so for every `e ≠ 0` its location–scale Energy Score admits a strictly positive
global minimizer. -/
theorem witness_gaussianReal_pos_min {e : ℝ} (he : e ≠ 0) :
    Integrable (id : ℝ → ℝ) (gaussianReal 0 1) ∧
      (∫ x, x ∂(gaussianReal 0 1) = 0) ∧
      (∀ c : ℝ, ¬ ((id : ℝ → ℝ) =ᵐ[gaussianReal 0 1] fun _ ↦ c)) ∧
      (∃ sstar ∈ Set.Ici (0 : ℝ),
        IsMinOn (locationScaleScore (gaussianReal 0 1) id e) (Set.Ici (0 : ℝ)) sstar ∧
          0 < sstar) := by
  have hint : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hmean : ∫ x, x ∂(gaussianReal 0 1) = 0 := by simp [integral_id_gaussianReal]
  have hnd : ∀ c : ℝ, ¬ ((id : ℝ → ℝ) =ᵐ[gaussianReal 0 1] fun _ ↦ c) := by
    intro c hce
    have hvar_eq : variance (id : ℝ → ℝ) (gaussianReal 0 1) =
        variance (fun _ : ℝ ↦ c) (gaussianReal 0 1) := variance_congr hce
    have h0 : variance (fun _ : ℝ ↦ (0 : ℝ)) (gaussianReal 0 1) = 0 := by
      simpa using variance_const_mul (0 : ℝ) (fun _ : ℝ ↦ (0 : ℝ)) (gaussianReal 0 1)
    have hc : variance (fun _ : ℝ ↦ c) (gaussianReal 0 1) = 0 := by
      simpa [h0] using variance_const_add (X := fun _ : ℝ ↦ (0 : ℝ))
        (μ := gaussianReal 0 1) aestronglyMeasurable_const c
    rw [variance_id_gaussianReal, hc] at hvar_eq
    norm_num at hvar_eq
  obtain ⟨⟨sstar, hsstar, hmin⟩, hpos⟩ :=
    exists_isMinOn_locationScaleScore_and_pos hint hmean hnd he
  exact ⟨hint, hmean, hnd, sstar, hsstar, hmin, hpos sstar hsstar hmin⟩

/-- The Rademacher law `TauCeti.Probability.rademacherMeasure` with `X = id` is integrable,
centered, symmetric, and non-degenerate, so for every `e ≠ 0` its location–scale Energy Score
admits a strictly positive global minimizer. -/
theorem witness_rademacherMeasure_pos_min {e : ℝ} (he : e ≠ 0) :
    Integrable (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure ∧
      (∫ x, x ∂TauCeti.Probability.rademacherMeasure = 0) ∧
      (∀ c : ℝ, ¬ ((id : ℝ → ℝ) =ᵐ[TauCeti.Probability.rademacherMeasure] fun _ ↦ c)) ∧
      (∃ sstar ∈ Set.Ici (0 : ℝ),
        IsMinOn (locationScaleScore TauCeti.Probability.rademacherMeasure id e)
          (Set.Ici (0 : ℝ)) sstar ∧ 0 < sstar) := by
  have hint := TauCeti.Probability.integrable_rademacherMeasure (id : ℝ → ℝ)
  have hmean := TauCeti.Probability.integral_id_rademacherMeasure
  have hnd : ∀ c : ℝ, ¬ ((id : ℝ → ℝ) =ᵐ[TauCeti.Probability.rademacherMeasure] fun _ ↦ c) := by
    intro c hce
    have hcompl : TauCeti.Probability.rademacherMeasure ({c}ᶜ : Set ℝ) = 0 := by
      have hset : ({c}ᶜ : Set ℝ) = {x : ℝ | ¬ (id : ℝ → ℝ) x = c} := by ext x; simp
      rw [hset, ← ae_iff]; exact hce
    have hsing : TauCeti.Probability.rademacherMeasure {c} = 1 := by
      have huniv := measure_add_measure_compl (μ := TauCeti.Probability.rademacherMeasure)
        (measurableSet_singleton c)
      rw [hcompl, add_zero, measure_univ] at huniv
      exact huniv
    rw [TauCeti.Probability.rademacherMeasure_singleton] at hsing
    split_ifs at hsing
    · have := congrArg ENNReal.toReal hsing
      norm_num at this
    · exact zero_ne_one hsing
  obtain ⟨⟨sstar, hsstar, hmin⟩, hpos⟩ :=
    exists_isMinOn_locationScaleScore_and_pos hint hmean hnd he
  exact ⟨hint, hmean, hnd, sstar, hsstar, hmin, hpos sstar hsstar hmin⟩

/-- The centered unit-rate exponential random variable `X(x) = x - 1` under
`ProbabilityTheory.expMeasure 1` is integrable, centered, and non-degenerate, so for every
`e ≠ 0` its location–scale Energy Score admits a strictly positive global minimizer. -/
theorem witness_centered_expMeasure_pos_min {e : ℝ} (he : e ≠ 0) :
    Integrable (fun x : ℝ ↦ x - 1) (expMeasure 1) ∧
      (∫ x, (x - 1) ∂(expMeasure 1) = 0) ∧
      (∀ c : ℝ, ¬ ((fun x : ℝ ↦ x - 1) =ᵐ[expMeasure 1] fun _ ↦ c)) ∧
      (∃ sstar ∈ Set.Ici (0 : ℝ),
        IsMinOn (locationScaleScore (expMeasure 1) (fun x ↦ x - 1) e)
          (Set.Ici (0 : ℝ)) sstar ∧ 0 < sstar) := by
  have h1 : (0 : ℝ) < 1 := by norm_num
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure h1
  have hint_id : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure h1 1
  have hint : Integrable (fun x : ℝ ↦ x - 1) (expMeasure 1) := hint_id.sub (integrable_const 1)
  have hmean : ∫ x, (x - 1) ∂(expMeasure 1) = 0 := by
    rw [integral_sub hint_id (integrable_const 1), TauCeti.Probability.integral_id_expMeasure h1]
    simp
  have hnd : ∀ c : ℝ, ¬ ((fun x : ℝ ↦ x - 1) =ᵐ[expMeasure 1] fun _ ↦ c) := by
    intro c hce
    have hcompl : (expMeasure 1) ({c + 1}ᶜ : Set ℝ) = 0 := by
      have hset : ({c + 1}ᶜ : Set ℝ) = {x : ℝ | ¬ x - 1 = c} := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor <;> intro h h' <;> apply h <;> linarith
      rw [hset, ← ae_iff]; exact hce
    have hsing : (expMeasure 1) {c + 1} = 1 := by
      have huniv := measure_add_measure_compl (μ := expMeasure 1)
        (measurableSet_singleton (c + 1))
      rw [hcompl, add_zero, measure_univ] at huniv
      exact huniv
    rw [measure_singleton (c + 1)] at hsing
    exact zero_ne_one hsing
  obtain ⟨⟨sstar, hsstar, hmin⟩, hpos⟩ :=
    exists_isMinOn_locationScaleScore_and_pos hint hmean hnd he
  exact ⟨hint, hmean, hnd, sstar, hsstar, hmin, hpos sstar hsstar hmin⟩

end ConcreteWitnesses

end Papers.arxiv_2609_33377
