/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Pedro Pérez-Aros, Emilio
   Vilches, "Sharp bounds for stochastic proximal and projection estimators via radial
   dominance", arXiv:2607.08670v2, https://arxiv.org/abs/2607.08670. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.StochasticOrder
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2607_08670.GibbsEstimators
public import Papers.arxiv_2607_08670.RadialDominance

import PaperLib.Geometry.Sphere.Cap
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Abstract Radial Dominance Bound and General Proximal Reduction

Formalization of Section 4 of Gonzalo Contador, Pedro Pérez-Aros, and Emilio Vilches,
*Sharp bounds for stochastic proximal and projection estimators via radial dominance*
(`arXiv:2607.08670v2`, `Rate.tex`).

## Main declarations

- `Papers.arxiv_2607_08670.sphereAverage`, `sphereSurfaceArea`,
  `integrable_gibbsWeight_of_isRadialDominated`, `gibbsPartition_eq_integral_Ioi_sphereAverage`,
  `isProbabilityMeasure_gibbsMeasure_of_isRadialDominated`,
  `integrable_norm_gibbsMeasure_of_isRadialDominated`,
  `integrable_id_gibbsMeasure_of_isRadialDominated`, `map_norm_gibbsMeasure_eq_withDensity`.
- `Papers.arxiv_2607_08670.likelihoodRatio`,
  `sphereAverage_mul_exp_le_of_isRadialDominated`, `antitoneOn_likelihoodRatio`,
  `isLikelihoodRatioDominated_radialDensity`.
- `Papers.arxiv_2607_08670.isStochasticallyDominated_map_norm_gibbsMeasure`,
  `integral_norm_gibbsMeasure_le`.
- `Papers.arxiv_2607_08670.gibbsBarycenter`, `abstractRadialDominance_wellPosed`,
  `norm_gibbsBarycenter_le`, `norm_gibbsBarycenter_le_div`, `coneCap`,
  `coneSharpness_inner_le_norm_gibbsBarycenter`, `exists_sharp_gibbsBarycenter`.
- `Papers.arxiv_2607_08670.erratum_zero_partition_counterexample`,
  `erratum_cone_nonunique_minimizer`.
- `Papers.arxiv_2607_08670.proxEnergy_sub_gibbsPartition_pos_of_nonempty_interior`,
  `proxEstimator_sub_eq_gibbsBarycenter`, `norm_proxEstimator_sub_le`,
  `norm_proxEstimator_sub_le_div`, `norm_proxEstimator_sub_le_of_nonempty_interior`,
  `norm_proxEstimator_sub_proximalOp_le`, `general_theorem_sharpness`,
  `norm_proxEstimator_sub_le_rpow`.

## Source correspondence

Anchored to `Rate.tex` (`arXiv:2607.08670v2`,
`\label{abstract-radial-dominance}`, lines 569–824):

- `\label{polar-decomposition}`: `sphereAverage`, `sphereSurfaceArea`,
  `map_norm_gibbsMeasure_eq_withDensity`.
- `\label{likelihood-ratio}`: `likelihoodRatio`, `antitoneOn_likelihoodRatio`,
  `isLikelihoodRatioDominated_radialDensity`.
- `\label{stochastic-dominance-lemma}`: `isStochasticallyDominated_map_norm_gibbsMeasure`,
  `integral_norm_gibbsMeasure_le`.
- `\label{Stochastic-dominance}`: `gibbsBarycenter`, `abstractRadialDominance_wellPosed`,
  `norm_gibbsBarycenter_le`, `norm_gibbsBarycenter_le_div`, `exists_sharp_gibbsBarycenter`.
- `\label{general-theorem}`: `norm_proxEstimator_sub_le`, `norm_proxEstimator_sub_le_div`,
  `norm_proxEstimator_sub_proximalOp_le`, `general_theorem_sharpness`,
  `norm_proxEstimator_sub_le_rpow`.

## Formalization notes

1. `Theorem \ref{Stochastic-dominance}` omits the non-degeneracy hypothesis
   `0 < gibbsPartition G δ` (which is NOT implied by properness, lower semicontinuity,
   unique minimizer at `0`, radial dominance, and admissibility, as shown by
   `erratum_zero_partition_counterexample` for `charIndicator {0}`).
2. In the proof of `Theorem \ref{Stochastic-dominance}`(iii) (`Rate.tex:731`),
   `G_α(z) := ψ ‖z‖ + ι_{C_α} z` fails to have a unique minimizer at `0` when `ψ` vanishes on
   `[0, r₀]` (see `erratum_cone_nonunique_minimizer`). Adding an arbitrarily small `η * ‖z‖`
   perturbation restores the strict unique minimizer at `0` while converging to the same sharp
   bound as `η → 0+`.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_08670

/-! ### Private Gibbs Weight and Integrability Helpers -/

section PrivateHelpers

private lemma measurable_gibbsWeight {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {G : X → EReal} {δ : ℝ} (hlsc : LowerSemicontinuous G) :
    Measurable (gibbsWeight G δ) := by
  have hm : Measurable (fun z ↦ -(((δ⁻¹ : ℝ) : EReal) * G z)) :=
    (Measurable.const_mul hlsc.measurable ((δ⁻¹ : ℝ) : EReal)).neg
  rw [gibbsWeight_def]
  exact (EReal.exp_monotone.measurable.comp hm).ennreal_toReal

private lemma gibbsWeight_le_exp_neg_div_of_le {E : Type*} {G : E → EReal} {δ : ℝ} (hδ : 0 < δ)
    {z : E} {c : ℝ} (hle : (c : EReal) ≤ G z) :
    gibbsWeight G δ z ≤ Real.exp (-c / δ) := by
  rcases eq_or_ne (G z) ⊤ with htop | htop
  · rw [gibbsWeight_eq_zero_of_eq_top hδ htop]
    exact (Real.exp_pos _).le
  have hbot : G z ≠ ⊥ := fun hb ↦ by
    rw [hb] at hle
    exact (EReal.bot_lt_coe c).not_ge hle
  rw [gibbsWeight_eq_exp_neg_div htop hbot δ]
  refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hδ.le)
  exact neg_le_neg (EReal.coe_le_coe_iff.mp (hle.trans_eq (EReal.coe_toReal htop hbot).symm))

private lemma gibbsWeight_le_exp_profile {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → EReal} {ψ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hG : IsRadialDominated ψ G)
    (hG₀ : G 0 = 0) (hψ₀ : ψ 0 = 0) (z : E) :
    gibbsWeight G δ z ≤ Real.exp (-ψ ‖z‖ / δ) :=
  gibbsWeight_le_exp_neg_div_of_le hδ (hG.coe_le_of_zero hG₀ hψ₀ z)

private lemma gibbsWeight_mul_exp_le_of_isRadialDominated {E : Type*} [NormedAddCommGroup E]
    [Module ℝ E] {G : E → EReal} {ψ : ℝ → ℝ} {δ : ℝ} (hG : IsRadialDominated ψ G)
    (hbot : ∀ z, G z ≠ ⊥) (hδ : 0 < δ) {ω : E} (hω : ‖ω‖ = 1) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr₁₂ : r₁ ≤ r₂) :
    gibbsWeight G δ (r₂ • ω) * Real.exp (-ψ r₁ / δ) ≤
      gibbsWeight G δ (r₁ • ω) * Real.exp (-ψ r₂ / δ) := by
  rcases eq_or_ne (G (r₂ • ω)) ⊤ with hr₂_top | hr₂_top
  · rw [gibbsWeight_eq_zero_of_eq_top hδ hr₂_top, zero_mul]
    exact mul_nonneg (gibbsWeight_nonneg G δ _) (Real.exp_pos _).le
  have hdom := (isRadialDominated_iff.mp hG) ω hω hr₁ hr₁₂
  have hr₁_top : G (r₁ • ω) ≠ ⊤ := fun htop ↦
    hr₂_top (top_le_iff.mp (by rwa [htop, EReal.top_add_coe] at hdom))
  rw [gibbsWeight_eq_exp_neg_div hr₂_top (hbot _) δ,
    gibbsWeight_eq_exp_neg_div hr₁_top (hbot _) δ, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [← EReal.coe_toReal hr₁_top (hbot _), ← EReal.coe_toReal hr₂_top (hbot _),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hdom
  simpa only [← add_div] using div_le_div_of_nonneg_right (by linarith) hδ.le

private lemma measurable_Ioi_ite_exp_profile {n : ℕ} {δ : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsAdmissibleRadial n δ ψ) :
    Measurable (fun r : ℝ ↦
      if 0 < r then (comparisonMass n δ ψ)⁻¹ * r ^ (n - 1) * Real.exp (-ψ r / δ) else 0) := by
  have hmono_max : Monotone (fun r : ℝ ↦ ψ (max r 0)) := fun x y hxy ↦
    hψ.2.1 (le_max_right x 0) (le_max_right y 0) (max_le_max hxy le_rfl)
  have hmeas_body : Measurable (fun r : ℝ ↦
      (comparisonMass n δ ψ)⁻¹ * r ^ (n - 1) * Real.exp (-ψ (max r 0) / δ)) :=
    (measurable_const.mul (measurable_id.pow_const _)).mul
      (hmono_max.measurable.neg.div_const δ).exp
  rw [show (fun r : ℝ ↦
      if 0 < r then (comparisonMass n δ ψ)⁻¹ * r ^ (n - 1) * Real.exp (-ψ r / δ) else 0) =
      fun r : ℝ ↦ if 0 < r then
        (comparisonMass n δ ψ)⁻¹ * r ^ (n - 1) * Real.exp (-ψ (max r 0) / δ) else 0 by
    ext r
    by_cases hr : 0 < r
    · simp [hr, max_eq_left hr.le]
    · simp [hr]]
  exact Measurable.ite measurableSet_Ioi hmeas_body measurable_const

private lemma restrict_Ioi_withDensity_eq_withDensity_ite (f : ℝ → ℝ) :
    (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r ↦ ENNReal.ofReal (f r)) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (if 0 < r then f r else 0)) := by
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
    ← lintegral_indicator (hs.inter measurableSet_Ioi), ← lintegral_indicator hs]
  refine lintegral_congr fun r ↦ ?_
  by_cases hrs : r ∈ s <;> by_cases hr0 : 0 < r <;> simp [hrs, hr0]

end PrivateHelpers

/-! ### Polar Decomposition (`Lemma \ref{polar-decomposition}`) -/

/-- Surface area `ω_{n-1} = (volume : Measure E).toSphere Set.univ` of the unit sphere. -/
@[expose] noncomputable def sphereSurfaceArea (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  ((volume : Measure E).toSphere Set.univ).toReal

/-- Definitional unfolding of `sphereSurfaceArea`. -/
theorem sphereSurfaceArea_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    sphereSurfaceArea E = ((volume : Measure E).toSphere Set.univ).toReal :=
  rfl

/-- Explicit Gamma-function formula for the unit sphere surface area `ω_{n-1}`. -/
theorem sphereSurfaceArea_eq_two_mul_pi_rpow_div_Gamma (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    sphereSurfaceArea E =
      2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  rw [sphereSurfaceArea_def, TauCeti.toSphere_volume_apply_univ,
    ENNReal.toReal_ofReal (by positivity)]

/-- For a nontrivial finite-dimensional real inner product space, `0 < sphereSurfaceArea E`. -/
theorem sphereSurfaceArea_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] :
    0 < sphereSurfaceArea E := by
  rw [sphereSurfaceArea_eq_two_mul_pi_rpow_div_Gamma]
  have hdim : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  positivity

section PolarDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Spherical average `A(r) := ∫ ω ∈ S^{n-1}, e^{-G(r ω) / δ} dω` with respect to the
normalized unit-sphere surface measure `(volume : Measure E).toSphere`. -/
@[expose] noncomputable def sphereAverage (G : E → EReal) (δ r : ℝ) : ℝ :=
  ∫ ω : Metric.sphere (0 : E) 1,
    gibbsWeight G δ (r • (ω : E)) ∂(volume : Measure E).toSphere

/-- Definitional unfolding of `sphereAverage`. -/
theorem sphereAverage_def (G : E → EReal) (δ : ℝ) :
    sphereAverage G δ = fun r ↦
      ∫ ω : Metric.sphere (0 : E) 1,
        gibbsWeight G δ (r • (ω : E)) ∂(volume : Measure E).toSphere :=
  rfl

/-- Pointwise evaluation of `sphereAverage`. -/
theorem sphereAverage_apply (G : E → EReal) (δ r : ℝ) :
    sphereAverage G δ r =
      ∫ ω : Metric.sphere (0 : E) 1,
        gibbsWeight G δ (r • (ω : E)) ∂(volume : Measure E).toSphere :=
  rfl

/-- `sphereAverage` is everywhere nonnegative. -/
theorem sphereAverage_nonneg (G : E → EReal) (δ r : ℝ) : 0 ≤ sphereAverage G δ r :=
  integral_nonneg fun _ ↦ gibbsWeight_nonneg G δ _

private lemma integrable_exp_neg_profile_norm [Nontrivial E] {ψ : ℝ → ℝ} {δ : ℝ}
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ) :
    Integrable (fun z : E ↦ Real.exp (-ψ ‖z‖ / δ)) volume := by
  rw [integrable_fun_norm_addHaar (μ := (volume : Measure E))
    (f := fun r ↦ Real.exp (-ψ r / δ))]
  simpa only [smul_eq_mul] using hψ.2.2.2

private lemma integrable_norm_mul_exp_neg_profile_norm [Nontrivial E] {ψ : ℝ → ℝ} {δ : ℝ}
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ) :
    Integrable (fun z : E ↦ ‖z‖ * Real.exp (-ψ ‖z‖ / δ)) volume := by
  rw [integrable_fun_norm_addHaar (μ := (volume : Measure E))
    (f := fun r ↦ r * Real.exp (-ψ r / δ))]
  have hpow : ∀ r ∈ Ioi (0 : ℝ),
      r ^ (Module.finrank ℝ E - 1) • (r * Real.exp (-ψ r / δ)) =
        r ^ Module.finrank ℝ E * Real.exp (-ψ r / δ) := fun r _ ↦ by
    rw [smul_eq_mul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel Module.finrank_pos]
  exact hψ.integrableOn_pow_exp_neg.congr_fun (fun r hr ↦ (hpow r hr).symm) measurableSet_Ioi

private lemma measurable_sphereAverage {G : E → EReal} {δ : ℝ}
    (hlsc : LowerSemicontinuous G) : Measurable (sphereAverage G δ) := by
  have hm : Measurable (fun p : ℝ × Metric.sphere (0 : E) 1 ↦
      gibbsWeight G δ (p.1 • (p.2 : E))) :=
    (measurable_gibbsWeight hlsc).comp
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).measurable
  exact hm.stronglyMeasurable.integral_prod_right.measurable

/-- Under radial `ψ`-dominance with `ψ` admissible and `G` lower semicontinuous with `G 0 = 0`,
`gibbsWeight G δ` is integrable on `volume`. -/
theorem integrable_gibbsWeight_of_isRadialDominated [Nontrivial E] {G : E → EReal} {ψ : ℝ → ℝ}
    {δ : ℝ} (hlsc : LowerSemicontinuous G) (hG₀ : G 0 = 0)
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ) (hG : IsRadialDominated ψ G) :
    Integrable (gibbsWeight G δ) volume := by
  refine (integrable_exp_neg_profile_norm hψ).mono'
    (measurable_gibbsWeight hlsc).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (gibbsWeight_nonneg G δ z)]
  exact gibbsWeight_le_exp_profile hψ.delta_pos hG hG₀ hψ.2.2.1 z

/-- Polar decomposition of the Gibbs partition integral:
`gibbsPartition G δ = ∫ r in Ioi 0, r ^ (n - 1) * sphereAverage G δ r`. -/
theorem gibbsPartition_eq_integral_Ioi_sphereAverage [Nontrivial E] {G : E → EReal} {ψ : ℝ → ℝ}
    {δ : ℝ} (hlsc : LowerSemicontinuous G) (hG₀ : G 0 = 0)
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ) (hG : IsRadialDominated ψ G) :
    gibbsPartition G δ =
      ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * sphereAverage G δ r := by
  rw [gibbsPartition_def, TauCeti.integral_eq_integral_Ioi_integral_toSphere _
    (integrable_gibbsWeight_of_isRadialDominated hlsc hG₀ hψ hG)]
  rfl

/-- When `0 < gibbsPartition G δ`, the Gibbs measure `gibbsMeasure G δ` is a probability measure. -/
theorem isProbabilityMeasure_gibbsMeasure_of_isRadialDominated [Nontrivial E] {G : E → EReal}
    {ψ : ℝ → ℝ} {δ : ℝ} (hlsc : LowerSemicontinuous G) (hG₀ : G 0 = 0)
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ) (hG : IsRadialDominated ψ G)
    (hZ : 0 < gibbsPartition G δ) :
    IsProbabilityMeasure (gibbsMeasure G δ) := by
  refine ⟨?_⟩
  rw [gibbsMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun z : E ↦ (gibbsPartition G δ)⁻¹ * gibbsWeight G δ z) volume :=
    (integrable_gibbsWeight_of_isRadialDominated hlsc hG₀ hψ hG).const_mul _
  have hnn : ∀ᵐ z ∂(volume : Measure E),
      0 ≤ (gibbsPartition G δ)⁻¹ * gibbsWeight G δ z := ae_of_all _ fun z ↦
    mul_nonneg (inv_nonneg.mpr hZ.le) (gibbsWeight_nonneg G δ z)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul, ← gibbsPartition_def,
    inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

/-- Under radial `ψ`-dominance with `0 < gibbsPartition G δ`, the norm function is integrable
with respect to `gibbsMeasure G δ`. -/
theorem integrable_norm_gibbsMeasure_of_isRadialDominated [Nontrivial E] {G : E → EReal}
    {ψ : ℝ → ℝ} {δ : ℝ} (hlsc : LowerSemicontinuous G) (hG₀ : G 0 = 0)
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ) (hG : IsRadialDominated ψ G)
    (hZ : 0 < gibbsPartition G δ) :
    Integrable (norm : E → ℝ) (gibbsMeasure G δ) := by
  have hmeas : Measurable (fun z : E ↦
      ENNReal.ofReal ((gibbsPartition G δ)⁻¹ * gibbsWeight G δ z)) :=
    ((measurable_gibbsWeight hlsc).const_mul _).ennreal_ofReal
  rw [gibbsMeasure_def, integrable_withDensity_iff_integrable_smul₀' hmeas.aemeasurable
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hbound : Integrable (fun z : E ↦ (gibbsPartition G δ)⁻¹ * (‖z‖ * Real.exp (-ψ ‖z‖ / δ)))
      volume :=
    (integrable_norm_mul_exp_neg_profile_norm hψ).const_mul _
  refine hbound.mono'
    ((hmeas.ennreal_toReal.smul continuous_norm.measurable).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  have hnn : 0 ≤ (gibbsPartition G δ)⁻¹ * gibbsWeight G δ z :=
    mul_nonneg (inv_nonneg.mpr hZ.le) (gibbsWeight_nonneg G δ z)
  rw [smul_eq_mul, ENNReal.toReal_ofReal hnn, Real.norm_of_nonneg (mul_nonneg hnn (norm_nonneg z)),
    mul_assoc, mul_comm ‖z‖]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (gibbsWeight_le_exp_profile hψ.delta_pos hG hG₀ hψ.2.2.1 z)
      (norm_nonneg z))
    (inv_nonneg.mpr hZ.le)

/-- Under radial `ψ`-dominance with `0 < gibbsPartition G δ`, the identity map is integrable with
respect to `gibbsMeasure G δ`. -/
theorem integrable_id_gibbsMeasure_of_isRadialDominated [Nontrivial E] {G : E → EReal}
    {ψ : ℝ → ℝ} {δ : ℝ} (hlsc : LowerSemicontinuous G) (hG₀ : G 0 = 0)
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ) (hG : IsRadialDominated ψ G)
    (hZ : 0 < gibbsPartition G δ) :
    Integrable (id : E → E) (gibbsMeasure G δ) :=
  (integrable_norm_gibbsMeasure_of_isRadialDominated hlsc hG₀ hψ hG hZ).mono'
    aestronglyMeasurable_id (ae_of_all _ fun _ ↦ le_rfl)

/-- Polar decomposition of the radial pushforward `(gibbsMeasure G δ).map norm`. -/
theorem map_norm_gibbsMeasure_eq_withDensity [Nontrivial E] {G : E → EReal} {ψ : ℝ → ℝ} {δ : ℝ}
    (hlsc : LowerSemicontinuous G) (hG₀ : G 0 = 0)
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ) (hG : IsRadialDominated ψ G)
    (hZ : 0 < gibbsPartition G δ) :
    (gibbsMeasure G δ).map norm =
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun r ↦
        ENNReal.ofReal
          ((gibbsPartition G δ)⁻¹ * r ^ (Module.finrank ℝ E - 1) * sphereAverage G δ r) := by
  have hδ := hψ.delta_pos
  have hint_Z : Integrable (fun z : E ↦ (gibbsPartition G δ)⁻¹ * gibbsWeight G δ z) volume :=
    (integrable_gibbsWeight_of_isRadialDominated hlsc hG₀ hψ hG).const_mul _
  ext s hs
  rw [Measure.map_apply measurable_norm hs, gibbsMeasure_def,
    withDensity_apply _ (measurable_norm hs), withDensity_apply _ hs, Measure.restrict_restrict hs]
  have lhs_eq :
      (∫⁻ z in norm ⁻¹' s, ENNReal.ofReal ((gibbsPartition G δ)⁻¹ * gibbsWeight G δ z) ∂volume) =
        ENNReal.ofReal (∫ z, (norm ⁻¹' s).indicator
          (fun z ↦ (gibbsPartition G δ)⁻¹ * gibbsWeight G δ z) z ∂volume) := by
    have heq_ind : (norm ⁻¹' s).indicator
        (fun z ↦ ENNReal.ofReal ((gibbsPartition G δ)⁻¹ * gibbsWeight G δ z)) =
        fun z ↦ ENNReal.ofReal ((norm ⁻¹' s).indicator
          (fun z ↦ (gibbsPartition G δ)⁻¹ * gibbsWeight G δ z) z) := by
      ext z; by_cases hz : z ∈ norm ⁻¹' s <;> simp [hz]
    rw [← lintegral_indicator (measurable_norm hs), heq_ind,
      ← ofReal_integral_eq_lintegral_ofReal (hint_Z.indicator (measurable_norm hs))]
    exact ae_of_all _ fun z ↦ Set.indicator_nonneg
      (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hZ.le) (gibbsWeight_nonneg G δ _)) z
  have rhs_eq :
      (∫⁻ r in s ∩ Ioi (0 : ℝ), ENNReal.ofReal
        ((gibbsPartition G δ)⁻¹ * r ^ (Module.finrank ℝ E - 1) * sphereAverage G δ r)) =
        ENNReal.ofReal (∫ r in Ioi (0 : ℝ), s.indicator
          (fun r ↦ (gibbsPartition G δ)⁻¹ * r ^ (Module.finrank ℝ E - 1) * sphereAverage G δ r)
          r) := by
    have hbound : IntegrableOn
        (fun r : ℝ ↦ (gibbsPartition G δ)⁻¹ * r ^ (Module.finrank ℝ E - 1) * sphereAverage G δ r)
        (Ioi 0) := by
      have hm : Measurable (fun r : ℝ ↦
          (gibbsPartition G δ)⁻¹ * r ^ (Module.finrank ℝ E - 1) * sphereAverage G δ r) :=
        (measurable_const.mul (measurable_id.pow_const _)).mul (measurable_sphereAverage hlsc)
      refine (hψ.2.2.2.const_mul ((gibbsPartition G δ)⁻¹ * sphereSurfaceArea E)).mono'
        hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 ≤ r := (mem_Ioi.mp hr).le
      have hsph_le : sphereAverage G δ r ≤ sphereSurfaceArea E * Real.exp (-ψ r / δ) := by
        rw [sphereAverage_apply, sphereSurfaceArea_def]
        calc ∫ ω : Metric.sphere (0 : E) 1,
              gibbsWeight G δ (r • (ω : E)) ∂(volume : Measure E).toSphere
            ≤ ∫ _ : Metric.sphere (0 : E) 1,
                Real.exp (-ψ r / δ) ∂(volume : Measure E).toSphere := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ gibbsWeight_nonneg _ _ _)
                (integrable_const _) (ae_of_all _ fun ω ↦ ?_)
              have hnorm : ‖r • (ω : E)‖ = r := by
                rw [norm_smul, Real.norm_of_nonneg hr0, norm_eq_of_mem_sphere ω, mul_one]
              simpa [hnorm] using gibbsWeight_le_exp_profile hδ hG hG₀ hψ.2.2.1 (r • (ω : E))
          _ = ((volume : Measure E).toSphere Set.univ).toReal * Real.exp (-ψ r / δ) := by
              rw [integral_const, smul_eq_mul, Measure.real_def]
      have hnn : 0 ≤ (gibbsPartition G δ)⁻¹ * r ^ (Module.finrank ℝ E - 1) *
          sphereAverage G δ r :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr hZ.le) (pow_nonneg hr0 _))
          (sphereAverage_nonneg _ _ _)
      rw [Real.norm_of_nonneg hnn]
      calc (gibbsPartition G δ)⁻¹ * r ^ (Module.finrank ℝ E - 1) * sphereAverage G δ r
          ≤ (gibbsPartition G δ)⁻¹ * r ^ (Module.finrank ℝ E - 1) *
              (sphereSurfaceArea E * Real.exp (-ψ r / δ)) :=
            mul_le_mul_of_nonneg_left hsph_le (mul_nonneg (inv_nonneg.mpr hZ.le) (pow_nonneg hr0 _))
        _ = (gibbsPartition G δ)⁻¹ * sphereSurfaceArea E *
              (r ^ (Module.finrank ℝ E - 1) * Real.exp (-ψ r / δ)) := by ring
    have heq_ind : s.indicator
        (fun r : ℝ ↦ ENNReal.ofReal
          ((gibbsPartition G δ)⁻¹ * r ^ (Module.finrank ℝ E - 1) * sphereAverage G δ r)) =
        fun r : ℝ ↦ ENNReal.ofReal (s.indicator
          (fun r ↦ (gibbsPartition G δ)⁻¹ * r ^ (Module.finrank ℝ E - 1) *
            sphereAverage G δ r) r) := by
      ext r; by_cases hrs : r ∈ s <;> simp [hrs]
    rw [← setLIntegral_indicator hs, heq_ind,
      ← ofReal_integral_eq_lintegral_ofReal (hbound.indicator hs)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg
      (mul_nonneg (inv_nonneg.mpr hZ.le) (pow_nonneg (mem_Ioi.mp hr).le _))
      (sphereAverage_nonneg _ _ _)) r
  rw [lhs_eq, rhs_eq]
  congr 1
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ (hint_Z.indicator (measurable_norm hs))]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := mem_Ioi.mp hr
  have hind : ∀ ω : Metric.sphere (0 : E) 1,
      (norm ⁻¹' s).indicator (fun z ↦ (gibbsPartition G δ)⁻¹ * gibbsWeight G δ z)
        (r • (ω : E)) =
        s.indicator (fun t ↦ (gibbsPartition G δ)⁻¹ * gibbsWeight G δ (t • (ω : E))) r :=
    fun ω ↦ by
    have hnorm : ‖r • (ω : E)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere ω, mul_one]
    by_cases hrs : r ∈ s
    · rw [Set.indicator_of_mem (by simpa [hnorm] using hrs), Set.indicator_of_mem hrs]
    · rw [Set.indicator_of_notMem (by simpa [hnorm] using hrs), Set.indicator_of_notMem hrs]
  simp_rw [hind, smul_eq_mul]
  by_cases hrs : r ∈ s
  · simp only [hrs, Set.indicator_of_mem, sphereAverage_apply, integral_const_mul]
    ring
  · simp [hrs]

end PolarDecomposition

/-! ### Likelihood Ratio Monotonicity (`Lemma \ref{likelihood-ratio}`) -/

section LikelihoodRatio

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Likelihood ratio `Λ(r) := A(r) / (ω_{n-1} e^{-ψ(r)/δ})` comparing the spherical average of
`G` against the comparison radial profile `ψ`. -/
@[expose] noncomputable def likelihoodRatio (G : E → EReal) (ψ : ℝ → ℝ) (δ r : ℝ) : ℝ :=
  sphereAverage G δ r / (sphereSurfaceArea E * Real.exp (-ψ r / δ))

/-- Definitional unfolding of `likelihoodRatio`. -/
theorem likelihoodRatio_def (G : E → EReal) (ψ : ℝ → ℝ) (δ : ℝ) :
    likelihoodRatio G ψ δ = fun r ↦
      sphereAverage G δ r / (sphereSurfaceArea E * Real.exp (-ψ r / δ)) :=
  rfl

/-- Pointwise evaluation of `likelihoodRatio`. -/
theorem likelihoodRatio_apply (G : E → EReal) (ψ : ℝ → ℝ) (δ r : ℝ) :
    likelihoodRatio G ψ δ r = sphereAverage G δ r / (sphereSurfaceArea E * Real.exp (-ψ r / δ)) :=
  rfl

/-- `likelihoodRatio` is everywhere nonnegative. -/
theorem likelihoodRatio_nonneg (G : E → EReal) (ψ : ℝ → ℝ) (δ r : ℝ) :
    0 ≤ likelihoodRatio G ψ δ r :=
  div_nonneg (sphereAverage_nonneg G δ r)
    (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)

private lemma integrable_gibbsWeight_sphere_smul {G : E → EReal} {δ : ℝ}
    (hbot : ∀ z, G z ≠ ⊥) (hlsc : LowerSemicontinuous G) (hδ : 0 < δ) (r : ℝ) :
    Integrable (fun ω : Metric.sphere (0 : E) 1 ↦ gibbsWeight G δ (r • (ω : E)))
      (volume : Measure E).toSphere := by
  have hlsc_sph : LowerSemicontinuous (fun ω : Metric.sphere (0 : E) 1 ↦ G (r • (ω : E))) :=
    hlsc.comp (continuous_const.smul continuous_subtype_val)
  have : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
  by_cases hne : (Set.univ : Set (Metric.sphere (0 : E) 1)).Nonempty
  · obtain ⟨ω₀, _, hmin⟩ :=
      (hlsc_sph.lowerSemicontinuousOn Set.univ).exists_isMinOn hne isCompact_univ
    have hmeas : Measurable (fun ω : Metric.sphere (0 : E) 1 ↦ gibbsWeight G δ (r • (ω : E))) :=
      (measurable_gibbsWeight hlsc).comp (continuous_const.smul continuous_subtype_val).measurable
    rcases eq_or_ne (G (r • (ω₀ : E))) ⊤ with htop | htop
    · have hzero : (fun ω : Metric.sphere (0 : E) 1 ↦ gibbsWeight G δ (r • (ω : E))) = 0 := by
        ext ω
        exact gibbsWeight_eq_zero_of_eq_top hδ (top_le_iff.mp (htop ▸ hmin (mem_univ ω)))
      rw [hzero]
      exact integrable_zero _ _ _
    · set c : ℝ := (G (r • (ω₀ : E))).toReal
      have hc : ∀ ω : Metric.sphere (0 : E) 1, (c : EReal) ≤ G (r • (ω : E)) := fun ω ↦ by
        rw [EReal.coe_toReal htop (hbot _)]
        exact hmin (mem_univ ω)
      refine (integrable_const (Real.exp (-c / δ))).mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (gibbsWeight_nonneg G δ _)]
      exact gibbsWeight_le_exp_neg_div_of_le hδ (hc ω)
  · have hzero : (fun ω : Metric.sphere (0 : E) 1 ↦ gibbsWeight G δ (r • (ω : E))) = 0 :=
      funext fun ω ↦ False.elim (hne ⟨ω, mem_univ ω⟩)
    rw [hzero]
    exact integrable_zero _ _ _

/-- Cross-product inequality for the spherical average under radial `ψ`-dominance: for
`0 ≤ r₁ ≤ r₂`, `A(r₂) e^{-ψ(r₁)/δ} ≤ A(r₁) e^{-ψ(r₂)/δ}`. -/
theorem sphereAverage_mul_exp_le_of_isRadialDominated {G : E → EReal} {ψ : ℝ → ℝ} {δ : ℝ}
    (hG : IsRadialDominated ψ G) (hbot : ∀ z, G z ≠ ⊥) (hlsc : LowerSemicontinuous G)
    (hδ : 0 < δ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) :
    sphereAverage G δ r₂ * Real.exp (-ψ r₁ / δ) ≤
      sphereAverage G δ r₁ * Real.exp (-ψ r₂ / δ) := by
  rw [sphereAverage_apply, sphereAverage_apply, ← integral_mul_const, ← integral_mul_const]
  refine integral_mono
    ((integrable_gibbsWeight_sphere_smul hbot hlsc hδ r₂).mul_const _)
    ((integrable_gibbsWeight_sphere_smul hbot hlsc hδ r₁).mul_const _) fun ω ↦ ?_
  exact gibbsWeight_mul_exp_le_of_isRadialDominated hG hbot hδ (norm_eq_of_mem_sphere ω) hr₁ hr₁₂

/-- Monotonicity of the radial likelihood ratio `r ↦ Λ(r)` on `[0, ∞)`. -/
theorem antitoneOn_likelihoodRatio [Nontrivial E] {G : E → EReal} {ψ : ℝ → ℝ} {δ : ℝ}
    (hG : IsRadialDominated ψ G) (hbot : ∀ z, G z ≠ ⊥) (hlsc : LowerSemicontinuous G)
    (hδ : 0 < δ) :
    AntitoneOn (likelihoodRatio G ψ δ) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rw [likelihoodRatio_apply, likelihoodRatio_apply]
  have hω : 0 < sphereSurfaceArea E := sphereSurfaceArea_pos E
  have hd₁ : 0 < sphereSurfaceArea E * Real.exp (-ψ r₁ / δ) := mul_pos hω (Real.exp_pos _)
  have hd₂ : 0 < sphereSurfaceArea E * Real.exp (-ψ r₂ / δ) := mul_pos hω (Real.exp_pos _)
  rw [div_le_div_iff₀ hd₂ hd₁]
  have hcross := sphereAverage_mul_exp_le_of_isRadialDominated hG hbot hlsc hδ
    (mem_Ici.mp hr₁) hr₁₂
  nlinarith [hω.le]

/-- Likelihood-ratio dominance of the radial density of `‖Z‖` by the comparison radial density
`ν_{ψ, δ}` without division-by-zero pitfalls. -/
theorem isLikelihoodRatioDominated_radialDensity {G : E → EReal} {ψ : ℝ → ℝ} {δ : ℝ}
    (hG : IsRadialDominated ψ G) (hbot : ∀ z, G z ≠ ⊥) (hlsc : LowerSemicontinuous G)
    (hδ : 0 < δ) :
    ProbabilityTheory.IsLikelihoodRatioDominated
      (fun r : ℝ ↦ if 0 < r then
        (gibbsPartition G δ)⁻¹ * r ^ (Module.finrank ℝ E - 1) * sphereAverage G δ r else 0)
      (fun r : ℝ ↦ if 0 < r then
        (comparisonMass (Module.finrank ℝ E) δ ψ)⁻¹ * r ^ (Module.finrank ℝ E - 1) *
          Real.exp (-ψ r / δ) else 0) := by
  rw [ProbabilityTheory.isLikelihoodRatioDominated_iff]
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r₁ r₂ hr₁₂ ↦ ?_⟩
  · split_ifs with hr
    · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (gibbsPartition_nonneg G δ))
        (pow_nonneg hr.le _)) (sphereAverage_nonneg G δ r)
    · exact le_rfl
  · split_ifs with hr
    · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (comparisonMass_nonneg _ δ ψ))
        (pow_nonneg hr.le _)) (Real.exp_pos _).le
    · exact le_rfl
  · by_cases hr₁ : 0 < r₁
    · have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
      simp only [hr₁, hr₂, ↓reduceIte]
      have hcross := sphereAverage_mul_exp_le_of_isRadialDominated hG hbot hlsc hδ hr₁.le hr₁₂
      have hc : 0 ≤ (gibbsPartition G δ)⁻¹ * (comparisonMass (Module.finrank ℝ E) δ ψ)⁻¹ *
          r₁ ^ (Module.finrank ℝ E - 1) * r₂ ^ (Module.finrank ℝ E - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (gibbsPartition_nonneg G δ))
          (inv_nonneg.mpr (comparisonMass_nonneg _ δ ψ))) (pow_nonneg hr₁.le _))
          (pow_nonneg hr₂.le _)
      have hmul := mul_le_mul_of_nonneg_left hcross hc
      calc (gibbsPartition G δ)⁻¹ * r₂ ^ (Module.finrank ℝ E - 1) * sphereAverage G δ r₂ *
            ((comparisonMass (Module.finrank ℝ E) δ ψ)⁻¹ * r₁ ^ (Module.finrank ℝ E - 1) *
              Real.exp (-ψ r₁ / δ))
          = (gibbsPartition G δ)⁻¹ * (comparisonMass (Module.finrank ℝ E) δ ψ)⁻¹ *
              r₁ ^ (Module.finrank ℝ E - 1) * r₂ ^ (Module.finrank ℝ E - 1) *
              (sphereAverage G δ r₂ * Real.exp (-ψ r₁ / δ)) := by ring
        _ ≤ (gibbsPartition G δ)⁻¹ * (comparisonMass (Module.finrank ℝ E) δ ψ)⁻¹ *
              r₁ ^ (Module.finrank ℝ E - 1) * r₂ ^ (Module.finrank ℝ E - 1) *
              (sphereAverage G δ r₁ * Real.exp (-ψ r₂ / δ)) := hmul
        _ = (gibbsPartition G δ)⁻¹ * r₁ ^ (Module.finrank ℝ E - 1) * sphereAverage G δ r₁ *
              ((comparisonMass (Module.finrank ℝ E) δ ψ)⁻¹ * r₂ ^ (Module.finrank ℝ E - 1) *
                Real.exp (-ψ r₂ / δ)) := by ring
    · simp only [hr₁, ↓reduceIte, mul_zero, zero_mul, le_rfl]

end LikelihoodRatio

/-! ### Stochastic Dominance -/

section StochasticDominance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- First-order stochastic dominance of the radial law `(gibbsMeasure G δ).map norm` by the
comparison radial measure `comparisonRadialMeasure (Module.finrank ℝ E) δ ψ`. -/
theorem isStochasticallyDominated_map_norm_gibbsMeasure [Nontrivial E] {G : E → EReal}
    {ψ : ℝ → ℝ} {δ : ℝ} (hbot : ∀ z, G z ≠ ⊥) (hlsc : LowerSemicontinuous G) (hG₀ : G 0 = 0)
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ) (hG : IsRadialDominated ψ G)
    (hZ : 0 < gibbsPartition G δ) :
    IsStochasticallyDominated ((gibbsMeasure G δ).map norm)
      (comparisonRadialMeasure (Module.finrank ℝ E) δ ψ) := by
  have hδ := hψ.delta_pos
  let f : ℝ → ℝ := fun r ↦ if 0 < r then
    (gibbsPartition G δ)⁻¹ * r ^ (Module.finrank ℝ E - 1) * sphereAverage G δ r else 0
  let g : ℝ → ℝ := fun r ↦ if 0 < r then
    (comparisonMass (Module.finrank ℝ E) δ ψ)⁻¹ * r ^ (Module.finrank ℝ E - 1) *
      Real.exp (-ψ r / δ) else 0
  have hmap_eq : (gibbsMeasure G δ).map norm =
      volume.withDensity (fun r ↦ ENNReal.ofReal (f r)) :=
    (map_norm_gibbsMeasure_eq_withDensity hlsc hG₀ hψ hG hZ).trans
      (restrict_Ioi_withDensity_eq_withDensity_ite _)
  have hcomp_eq : comparisonRadialMeasure (Module.finrank ℝ E) δ ψ =
      volume.withDensity (fun r ↦ ENNReal.ofReal (g r)) := by
    rw [comparisonRadialMeasure_def]; exact restrict_Ioi_withDensity_eq_withDensity_ite _
  have : IsProbabilityMeasure (gibbsMeasure G δ) :=
    isProbabilityMeasure_gibbsMeasure_of_isRadialDominated hlsc hG₀ hψ hG hZ
  have : IsProbabilityMeasure (volume.withDensity (fun r ↦ ENNReal.ofReal (f r))) := by
    rw [← hmap_eq]
    exact ⟨by
      rw [Measure.map_apply measurable_norm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (volume.withDensity (fun r ↦ ENNReal.ofReal (g r))) := by
    rw [← hcomp_eq]; exact isProbabilityMeasure_comparisonRadialMeasure hψ
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Ioi
      ((measurable_const.mul (measurable_id.pow_const _)).mul (measurable_sphereAverage hlsc))
      measurable_const
  rw [hmap_eq, hcomp_eq]
  exact (isLikelihoodRatioDominated_radialDensity hG hbot hlsc
    hδ).isStochasticallyDominated_volume_withDensity hf_meas (measurable_Ioi_ite_exp_profile hψ)

/-- Expectation dominance for the radial norm: `∫ z, ‖z‖ ∂(gibbsMeasure G δ) ≤ E[R̃]`. -/
theorem integral_norm_gibbsMeasure_le [Nontrivial E] {G : E → EReal} {ψ : ℝ → ℝ} {δ : ℝ}
    (hbot : ∀ z, G z ≠ ⊥) (hlsc : LowerSemicontinuous G) (hG₀ : G 0 = 0)
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ) (hG : IsRadialDominated ψ G)
    (hZ : 0 < gibbsPartition G δ) :
    ∫ z : E, ‖z‖ ∂(gibbsMeasure G δ) ≤
      ∫ r : ℝ, r ∂(comparisonRadialMeasure (Module.finrank ℝ E) δ ψ) := by
  have : IsProbabilityMeasure (gibbsMeasure G δ) :=
    isProbabilityMeasure_gibbsMeasure_of_isRadialDominated hlsc hG₀ hψ hG hZ
  have hid_map : Integrable (id : ℝ → ℝ) ((gibbsMeasure G δ).map norm) := by
    rw [integrable_map_measure aestronglyMeasurable_id measurable_norm.aemeasurable]
    exact integrable_norm_gibbsMeasure_of_isRadialDominated hlsc hG₀ hψ hG hZ
  have hid_comp : Integrable (id : ℝ → ℝ) (comparisonRadialMeasure (Module.finrank ℝ E) δ ψ) :=
    integrable_id_comparisonRadialMeasure (Nat.succ_le_of_lt Module.finrank_pos) hψ
  have hle :=
    (isStochasticallyDominated_map_norm_gibbsMeasure hbot hlsc hG₀ hψ hG hZ).integral_id_le
      hid_map hid_comp
  exact (integral_map measurable_norm.aemeasurable aestronglyMeasurable_id).symm.trans_le hle

end StochasticDominance

/-! ### Abstract Radial Dominance Bound -/

section AbstractRadialDominance

/-- Barycenter `𝔪_δ(G) := E_{μ_δ}[Z] = ∫ z, z ∂(gibbsMeasure G δ)` of the Gibbs measure. -/
@[expose] noncomputable def gibbsBarycenter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (G : E → EReal) (δ : ℝ) : E :=
  ∫ z : E, z ∂(gibbsMeasure G δ)

/-- Definitional unfolding of `gibbsBarycenter`. -/
theorem gibbsBarycenter_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (G : E → EReal) (δ : ℝ) :
    gibbsBarycenter G δ = ∫ z : E, z ∂(gibbsMeasure G δ) := rfl

/-- Circular cone `C_α := {z : E | ‖z‖ * cos α ≤ ⟪z, v⟫}` with axis `v` and half-angle `α`. -/
@[expose] noncomputable def coneCap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (α : ℝ) : Set E :=
  {z : E | ‖z‖ * Real.cos α ≤ ⟪z, v⟫}

/-- Definitional unfolding of `coneCap`. -/
theorem coneCap_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) (α : ℝ) :
    coneCap v α = {z : E | ‖z‖ * Real.cos α ≤ ⟪z, v⟫} := rfl

/-- Membership characterization of `coneCap`. -/
@[simp, grind =]
theorem mem_coneCap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} {α : ℝ} {z : E} : z ∈ coneCap v α ↔ ‖z‖ * Real.cos α ≤ ⟪z, v⟫ := Iff.rfl

/-- `0` always belongs to `coneCap v α`. -/
theorem zero_mem_coneCap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (α : ℝ) : (0 : E) ∈ coneCap v α := by simp

/-- `coneCap v α` is closed in `E`. -/
theorem isClosed_coneCap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (α : ℝ) : IsClosed (coneCap v α) :=
  isClosed_le (continuous_norm.mul continuous_const) (continuous_id.inner continuous_const)

/-- `coneCap v α` is star-shaped at `0`. -/
theorem starConvex_coneCap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (α : ℝ) : StarConvex ℝ (0 : E) (coneCap v α) := by
  rw [starConvex_zero_iff]; intro z hz t ht _
  rw [mem_coneCap, norm_smul, Real.norm_of_nonneg ht, mul_assoc, real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left hz ht

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Under radial `ψ`-dominance and positive Gibbs partition `0 < gibbsPartition G δ`, the Gibbs
measure is a probability measure with finite radial and vector first moments. -/
theorem abstractRadialDominance_wellPosed [Nontrivial E] {G : E → EReal} {ψ : ℝ → ℝ} {δ : ℝ}
    (hlsc : LowerSemicontinuous G) (hG₀ : G 0 = 0)
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ) (hG : IsRadialDominated ψ G)
    (hZ : 0 < gibbsPartition G δ) :
    IsProbabilityMeasure (gibbsMeasure G δ) ∧
      Integrable (norm : E → ℝ) (gibbsMeasure G δ) ∧
      Integrable (id : E → E) (gibbsMeasure G δ) :=
  ⟨isProbabilityMeasure_gibbsMeasure_of_isRadialDominated hlsc hG₀ hψ hG hZ,
    integrable_norm_gibbsMeasure_of_isRadialDominated hlsc hG₀ hψ hG hZ,
    integrable_id_gibbsMeasure_of_isRadialDominated hlsc hG₀ hψ hG hZ⟩

/-- Abstract radial dominance barycenter bound `‖𝔪_δ(G)‖ ≤ E[R̃]`. -/
theorem norm_gibbsBarycenter_le [Nontrivial E] {G : E → EReal} {ψ : ℝ → ℝ} {δ : ℝ}
    (hbot : ∀ z, G z ≠ ⊥) (hlsc : LowerSemicontinuous G) (hG₀ : G 0 = 0)
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ) (hG : IsRadialDominated ψ G)
    (hZ : 0 < gibbsPartition G δ) :
    ‖gibbsBarycenter G δ‖ ≤ ∫ r : ℝ, r ∂(comparisonRadialMeasure (Module.finrank ℝ E) δ ψ) := by
  rw [gibbsBarycenter_def]
  exact (norm_integral_le_integral_norm _).trans
    (integral_norm_gibbsMeasure_le hbot hlsc hG₀ hψ hG hZ)

/-- Explicit radial integral-ratio form of the Gibbs barycenter bound. -/
theorem norm_gibbsBarycenter_le_div [Nontrivial E] {G : E → EReal} {ψ : ℝ → ℝ} {δ : ℝ}
    (hbot : ∀ z, G z ≠ ⊥) (hlsc : LowerSemicontinuous G) (hG₀ : G 0 = 0)
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ) (hG : IsRadialDominated ψ G)
    (hZ : 0 < gibbsPartition G δ) :
    ‖gibbsBarycenter G δ‖ ≤
      (∫ r in Ioi (0 : ℝ), r ^ Module.finrank ℝ E * Real.exp (-ψ r / δ)) /
        ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * Real.exp (-ψ r / δ) :=
  (norm_gibbsBarycenter_le hbot hlsc hG₀ hψ hG hZ).trans_eq
    (integral_id_comparisonRadialMeasure (Nat.succ_le_of_lt Module.finrank_pos) hψ)

section ConeSharpness

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma isAdmissibleRadial_add_mul {ψ : ℝ → ℝ} {δ η : ℝ}
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ) (hη : 0 ≤ η) :
    IsAdmissibleRadial (Module.finrank ℝ E) δ (fun r ↦ ψ r + η * r) := by
  have hδ := hψ.delta_pos
  refine ⟨hψ.1.add ((convexOn_id (convex_Ici 0)).smul hη),
    hψ.2.1.add (fun _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy hη), by simp [hψ.2.2.1], ?_⟩
  have hcont : ContinuousOn (fun r : ℝ ↦
      r ^ (Module.finrank ℝ E - 1) * Real.exp (-(ψ r + η * r) / δ)) (Ioi 0) :=
    (continuous_id.pow _).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn
        (((hψ.continuousOn.mono Ioi_subset_Ici_self).add
          (continuousOn_const.mul continuousOn_id)).neg.div_const δ))
  refine hψ.2.2.2.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r := (mem_Ioi.mp hr).le
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 _) (Real.exp_pos _).le)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hr0 _)
  exact div_le_div_of_nonneg_right (neg_le_neg (le_add_of_nonneg_right (mul_nonneg hη hr0))) hδ.le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma isRadialDominated_coneSharpnessPotential {ψ : ℝ → ℝ} (v : E) (α : ℝ)
    {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    IsRadialDominated (fun r ↦ ψ r + η₁ * r) (fun z : E ↦
      ((ψ ‖z‖ + η₂ * ‖z‖ : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (coneCap v α) z) := by
  have hbase : IsRadialDominated (fun r ↦ ψ r + η₁ * r)
      (fun z : E ↦ ((ψ ‖z‖ + η₂ * ‖z‖ : ℝ) : EReal)) := by
    intro ω hω r₁ r₂ hr₁ hr₁₂
    have h₁ : ‖r₁ • ω‖ = r₁ := by rw [norm_smul, Real.norm_of_nonneg hr₁, hω, mul_one]
    have h₂ : ‖r₂ • ω‖ = r₂ := by
      rw [norm_smul, Real.norm_of_nonneg (hr₁.trans hr₁₂), hω, mul_one]
    dsimp only
    rw [h₁, h₂, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [mul_le_mul_of_nonneg_right (sub_nonneg.mpr hr₁₂) (sub_nonneg.mpr hη)]
  exact hbase.add_charIndicator (starConvex_coneCap v α)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lowerSemicontinuous_coneSharpnessPotential {ψ : ℝ → ℝ} {δ : ℝ} {n : ℕ}
    (hψ : IsAdmissibleRadial n δ ψ) (v : E) (α η : ℝ) :
    LowerSemicontinuous (fun z : E ↦
      ((ψ ‖z‖ + η * ‖z‖ : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (coneCap v α) z) := by
  have hcont : Continuous (fun z : E ↦ ψ ‖z‖ + η * ‖z‖) :=
    (hψ.continuousOn.comp_continuous continuous_norm norm_nonneg).add
      (continuous_const.mul continuous_norm)
  have hlsc_ind : LowerSemicontinuous (VariationalAnalysis.charIndicator (coneCap v α)) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr (isClosed_coneCap v α)
  have heq : (fun z : E ↦ ((ψ ‖z‖ + η * ‖z‖ : ℝ) : EReal) +
      VariationalAnalysis.charIndicator (coneCap v α) z) =
      fun z : E ↦ VariationalAnalysis.charIndicator (coneCap v α) z +
        ((ψ ‖z‖ + η * ‖z‖ : ℝ) : EReal) :=
    funext fun z ↦ add_comm _ _
  rw [heq]
  exact lowerSemicontinuous_add_continuous_coe hlsc_ind hcont

private lemma sphereCap_toSphere_pos (v : Metric.sphere (0 : E) 1)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    0 < ((volume : Measure E).toSphere
      (Metric.closedSphericalCap (v : E) (Real.cos α))).toReal := by
  have hcos_lt : Real.cos α < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le)
      ⟨hα.1.le, hα.2.le.trans (half_le_self Real.pi_pos.le)⟩ hα.1
  have hv_mem : v ∈ Metric.openSphericalCap (v : E) (Real.cos α) := by
    rw [Metric.mem_openSphericalCap, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v, one_pow]
    exact hcos_lt
  have hpos_open :
      0 < (volume : Measure E).toSphere (Metric.openSphericalCap (v : E) (Real.cos α)) :=
    (Metric.isOpen_openSphericalCap (v : E) (Real.cos α)).measure_pos _ ⟨v, hv_mem⟩
  have hle : (volume : Measure E).toSphere (Metric.openSphericalCap (v : E) (Real.cos α)) ≤
      (volume : Measure E).toSphere (Metric.closedSphericalCap (v : E) (Real.cos α)) :=
    measure_mono (Metric.openSphericalCap_subset_closedSphericalCap _ _)
  exact ENNReal.toReal_pos (hpos_open.trans_le hle).ne' (measure_ne_top _ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma coneSharpness_gibbsWeight_eq {ψ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (v : Metric.sphere (0 : E) 1) (α η : ℝ) {r : ℝ} (hr : 0 < r) (ω : Metric.sphere (0 : E) 1) :
    gibbsWeight (fun z : E ↦ ((ψ ‖z‖ + η * ‖z‖ : ℝ) : EReal) +
      VariationalAnalysis.charIndicator (coneCap (v : E) α) z) δ (r • (ω : E)) =
      (Metric.closedSphericalCap (v : E) (Real.cos α)).indicator
        (fun _ ↦ Real.exp (-(ψ r + η * r) / δ)) ω := by
  set G : E → EReal := fun z ↦
    ((ψ ‖z‖ + η * ‖z‖ : ℝ) : EReal) + VariationalAnalysis.charIndicator (coneCap (v : E) α) z
  have hnorm : ‖r • (ω : E)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere ω, mul_one]
  have hmem_iff : r • (ω : E) ∈ coneCap (v : E) α ↔
      ω ∈ Metric.closedSphericalCap (v : E) (Real.cos α) := by
    rw [mem_coneCap, Metric.mem_closedSphericalCap, hnorm, real_inner_smul_left]
    exact mul_le_mul_iff_right₀ hr
  by_cases hω : ω ∈ Metric.closedSphericalCap (v : E) (Real.cos α)
  · have hc : r • (ω : E) ∈ coneCap (v : E) α := hmem_iff.mpr hω
    have hGval : G (r • (ω : E)) = ((ψ r + η * r : ℝ) : EReal) := by
      simp only [G, hnorm, VariationalAnalysis.charIndicator_of_mem hc, add_zero]
    rw [Set.indicator_of_mem hω,
      gibbsWeight_eq_exp_neg_div (by rw [hGval]; exact EReal.coe_ne_top _)
        (by rw [hGval]; exact EReal.coe_ne_bot _) δ,
      hGval, EReal.toReal_coe]
  · have hc : r • (ω : E) ∉ coneCap (v : E) α := fun h ↦ hω (hmem_iff.mp h)
    have hGval : G (r • (ω : E)) = ⊤ := by
      simp only [G, VariationalAnalysis.charIndicator_of_notMem hc]
      exact EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)
    rw [Set.indicator_of_notMem hω, gibbsWeight_eq_zero_of_eq_top hδ hGval]

/-- Explicit cone-perturbation lower bound for `G_{α, η}(z) := ψ ‖z‖ + η‖z‖ + ι_{C_α}(z)`:
`G_{α, η}` is proper, lower semicontinuous, has strict unique minimizer at `0`, satisfies radial
`ψ`-dominance, has `0 < gibbsPartition G_{α, η} δ`, and satisfies
`cos α * E[R̃_η] ≤ ⟪𝔪_δ(G_{α, η}), v⟫ ≤ ‖𝔪_δ(G_{α, η})‖`. -/
theorem coneSharpness_inner_le_norm_gibbsBarycenter [Nontrivial E] {ψ : ℝ → ℝ} {δ : ℝ}
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ) (v : Metric.sphere (0 : E) 1)
    {α η : ℝ} (hα : α ∈ Ioo (0 : ℝ) (Real.pi / 2)) (hη : 0 < η) :
    let G : E → EReal := fun z ↦
      ((ψ ‖z‖ + η * ‖z‖ : ℝ) : EReal) + VariationalAnalysis.charIndicator (coneCap (v : E) α) z
    VariationalAnalysis.IsProperPotential G ∧
      LowerSemicontinuous G ∧
      G 0 = 0 ∧
      (∀ z ≠ 0, 0 < G z) ∧
      IsRadialDominated ψ G ∧
      0 < gibbsPartition G δ ∧
      Real.cos α * (∫ r : ℝ, r ∂(comparisonRadialMeasure (Module.finrank ℝ E) δ
        (fun r ↦ ψ r + η * r))) ≤ ⟪gibbsBarycenter G δ, (v : E)⟫ ∧
      ⟪gibbsBarycenter G δ, (v : E)⟫ ≤ ‖gibbsBarycenter G δ‖ := by
  intro G
  have hδ := hψ.delta_pos
  set ψ_η : ℝ → ℝ := fun r ↦ ψ r + η * r
  have hψ_η : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ_η := isAdmissibleRadial_add_mul hψ hη.le
  have hG_bot : ∀ z : E, G z ≠ ⊥ := fun z ↦
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _)
      (le_add_of_nonneg_right (VariationalAnalysis.charIndicator_nonneg _ _)))
  have hG₀ : G 0 = 0 := by simp [G, hψ.2.2.1]
  have hG_prop : VariationalAnalysis.IsProperPotential G := ⟨hG_bot, 0, by simp [hG₀]⟩
  have hG_lsc : LowerSemicontinuous G := lowerSemicontinuous_coneSharpnessPotential hψ (v : E) α η
  have hG_strict : ∀ z ≠ 0, 0 < G z := fun z hz ↦
    (EReal.coe_pos.mpr (add_pos_of_nonneg_of_pos (hψ.nonneg (norm_nonneg z))
      (mul_pos hη (norm_pos_iff.mpr hz)))).trans_le
      (le_add_of_nonneg_right (VariationalAnalysis.charIndicator_nonneg _ _))
  have hG_dom : IsRadialDominated ψ G := by
    simpa only [zero_mul, add_zero] using
      isRadialDominated_coneSharpnessPotential (ψ := ψ) (v : E) α hη.le
  have hG_dom_η : IsRadialDominated ψ_η G :=
    isRadialDominated_coneSharpnessPotential (ψ := ψ) (v : E) α le_rfl
  set S_α : Set (Metric.sphere (0 : E) 1) := Metric.closedSphericalCap (v : E) (Real.cos α)
  set c_α : ℝ := ((volume : Measure E).toSphere S_α).toReal
  have hc_pos : 0 < c_α := sphereCap_toSphere_pos v hα
  have hs_meas : MeasurableSet S_α := (Metric.isClosed_closedSphericalCap _ _).measurableSet
  have havg_eval : ∀ {r : ℝ}, 0 < r → sphereAverage G δ r = c_α * Real.exp (-ψ_η r / δ) :=
    fun {r} hr ↦ by
    rw [sphereAverage_apply]
    have hfun : (fun ω : Metric.sphere (0 : E) 1 ↦ gibbsWeight G δ (r • (ω : E))) =
        S_α.indicator (fun _ ↦ Real.exp (-ψ_η r / δ)) :=
      funext fun ω ↦ coneSharpness_gibbsWeight_eq hδ v α η hr ω
    rw [hfun, integral_indicator hs_meas, setIntegral_const, smul_eq_mul, Measure.real_def]
  have hZ_eq : gibbsPartition G δ = c_α * comparisonMass (Module.finrank ℝ E) δ ψ_η := by
    rw [gibbsPartition_eq_integral_Ioi_sphereAverage hG_lsc hG₀ hψ_η hG_dom_η,
      comparisonMass_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [havg_eval (mem_Ioi.mp hr)]; ring
  have hZ_pos : 0 < gibbsPartition G δ := by
    rw [hZ_eq]; exact mul_pos hc_pos (comparisonMass_pos hψ_η)
  have : IsProbabilityMeasure (gibbsMeasure G δ) :=
    isProbabilityMeasure_gibbsMeasure_of_isRadialDominated hG_lsc hG₀ hψ_η hG_dom_η hZ_pos
  have hid_int : Integrable (fun z : E ↦ z) (gibbsMeasure G δ) :=
    integrable_id_gibbsMeasure_of_isRadialDominated hG_lsc hG₀ hψ_η hG_dom_η hZ_pos
  have hinner_eq : ⟪gibbsBarycenter G δ, (v : E)⟫ =
      (gibbsPartition G δ)⁻¹ * ∫ z : E, gibbsWeight G δ z * ⟪z, (v : E)⟫ ∂volume := by
    rw [gibbsBarycenter_def, real_inner_comm, ← integral_inner hid_int (v : E),
      gibbsMeasure_def, integral_withDensity_eq_integral_toReal_smul
        (((measurable_gibbsWeight hG_lsc).const_mul _).ennreal_ofReal)
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hpt : ∀ z : E,
        (ENNReal.ofReal ((gibbsPartition G δ)⁻¹ * gibbsWeight G δ z)).toReal • ⟪(v : E), z⟫ =
          (gibbsPartition G δ)⁻¹ * (gibbsWeight G δ z * ⟪z, (v : E)⟫) := fun z ↦ by
      rw [smul_eq_mul, ENNReal.toReal_ofReal
        (mul_nonneg (inv_nonneg.mpr hZ_pos.le) (gibbsWeight_nonneg G δ z)),
        real_inner_comm (v : E) z, mul_assoc]
    exact (integral_congr_ae (.of_forall hpt)).trans (integral_const_mul _ _)
  have hwt_inner_int : Integrable (fun z : E ↦ gibbsWeight G δ z * ⟪z, (v : E)⟫) volume := by
    have hm : Measurable (fun z : E ↦ gibbsWeight G δ z * ⟪z, (v : E)⟫) :=
      (measurable_gibbsWeight hG_lsc).mul (continuous_id.inner continuous_const).measurable
    refine (integrable_norm_mul_exp_neg_profile_norm hψ_η).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gibbsWeight_nonneg G δ z), mul_comm]
    have hcs : |⟪z, (v : E)⟫| ≤ ‖z‖ := by
      simpa [norm_eq_of_mem_sphere v] using abs_real_inner_le_norm z (v : E)
    exact mul_le_mul hcs (gibbsWeight_le_exp_profile hδ hG_dom_η hG₀ hψ_η.2.2.1 z)
      (gibbsWeight_nonneg G δ z) (norm_nonneg z)
  have hslice_lb : ∀ {r : ℝ}, 0 < r →
      c_α * Real.cos α * (r * Real.exp (-ψ_η r / δ)) ≤
        ∫ ω : Metric.sphere (0 : E) 1,
          gibbsWeight G δ (r • (ω : E)) * ⟪r • (ω : E), (v : E)⟫ ∂(volume : Measure E).toSphere :=
    fun {r} hr ↦ by
    have hfun : (fun ω : Metric.sphere (0 : E) 1 ↦
          gibbsWeight G δ (r • (ω : E)) * ⟪r • (ω : E), (v : E)⟫) =
        S_α.indicator (fun ω ↦ (Real.exp (-ψ_η r / δ) * r) * ⟪(ω : E), (v : E)⟫) := by
      ext ω
      rw [coneSharpness_gibbsWeight_eq hδ v α η hr ω]
      by_cases hω : ω ∈ S_α
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, real_inner_smul_left]
        ring
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]
    rw [hfun, integral_indicator hs_meas]
    have : CompactSpace (Metric.sphere (0 : E) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)
    have hfun_int : IntegrableOn (fun ω : Metric.sphere (0 : E) 1 ↦
        (Real.exp (-ψ_η r / δ) * r) * ⟪(ω : E), (v : E)⟫) S_α (volume : Measure E).toSphere :=
      ((continuous_const.mul (continuous_subtype_val.inner
        continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    have hle := setIntegral_mono_on (integrable_const _).integrableOn hfun_int hs_meas fun ω hω ↦
      mul_le_mul_of_nonneg_left (Metric.mem_closedSphericalCap.mp hω)
        (mul_nonneg (Real.exp_pos _).le hr.le)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hle
    exact (by ring : c_α * Real.cos α * (r * Real.exp (-ψ_η r / δ)) =
      c_α * ((Real.exp (-ψ_η r / δ) * r) * Real.cos α)).trans_le hle
  have hint_rhs : IntegrableOn
      (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) *
        ∫ ω : Metric.sphere (0 : E) 1,
          gibbsWeight G δ (r • (ω : E)) * ⟪r • (ω : E), (v : E)⟫ ∂(volume : Measure E).toSphere)
      (Ioi 0) := by
    have hm_prod : Measurable (fun p : ℝ × Metric.sphere (0 : E) 1 ↦
        gibbsWeight G δ (p.1 • (p.2 : E)) * ⟪p.1 • (p.2 : E), (v : E)⟫) :=
      ((measurable_gibbsWeight hG_lsc).comp
        (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).measurable).mul
        (((continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).inner
          continuous_const).measurable)
    refine (hψ_η.integrableOn_pow_exp_neg.const_mul (sphereSurfaceArea E)).mono'
      ((measurable_id.pow_const _).mul
        hm_prod.stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_pos : 0 < r := mem_Ioi.mp hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr_pos.le _)]
    have hsph_bound :
        |∫ ω : Metric.sphere (0 : E) 1,
          gibbsWeight G δ (r • (ω : E)) * ⟪r • (ω : E), (v : E)⟫ ∂(volume : Measure E).toSphere| ≤
          sphereSurfaceArea E * (r * Real.exp (-ψ_η r / δ)) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ ω : Metric.sphere (0 : E) 1,
            ‖gibbsWeight G δ (r • (ω : E)) * ⟪r • (ω : E), (v : E)⟫‖
              ∂(volume : Measure E).toSphere
          ≤ ∫ _ : Metric.sphere (0 : E) 1,
              r * Real.exp (-ψ_η r / δ) ∂(volume : Measure E).toSphere := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const _) (ae_of_all _ fun ω ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gibbsWeight_nonneg G δ _), mul_comm]
            have hcs : |⟪r • (ω : E), (v : E)⟫| ≤ r := by
              have hn : ‖r • (ω : E)‖ = r := by
                rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere ω, mul_one]
              simpa [hn, norm_eq_of_mem_sphere v] using
                abs_real_inner_le_norm (r • (ω : E)) (v : E)
            have hgw_le : gibbsWeight G δ (r • (ω : E)) ≤ Real.exp (-ψ_η r / δ) := by
              classical
              rw [coneSharpness_gibbsWeight_eq hδ v α η hr_pos ω, Set.indicator_apply]
              split_ifs
              · exact le_rfl
              · exact (Real.exp_pos _).le
            exact mul_le_mul hcs hgw_le (gibbsWeight_nonneg G δ _) hr_pos.le
        _ = sphereSurfaceArea E * (r * Real.exp (-ψ_η r / δ)) := by
            rw [integral_const, smul_eq_mul, sphereSurfaceArea_def, Measure.real_def]
    calc r ^ (Module.finrank ℝ E - 1) *
          |∫ ω : Metric.sphere (0 : E) 1,
            gibbsWeight G δ (r • (ω : E)) * ⟪r • (ω : E), (v : E)⟫ ∂(volume : Measure E).toSphere|
        ≤ r ^ (Module.finrank ℝ E - 1) * (sphereSurfaceArea E * (r * Real.exp (-ψ_η r / δ))) :=
          mul_le_mul_of_nonneg_left hsph_bound (pow_nonneg hr_pos.le _)
      _ = sphereSurfaceArea E * (r ^ Module.finrank ℝ E * Real.exp (-ψ_η r / δ)) := by
          have hp : r ^ (Module.finrank ℝ E - 1) * r = r ^ Module.finrank ℝ E := by
            rw [← pow_succ, Nat.sub_add_cancel Module.finrank_pos]
          calc r ^ (Module.finrank ℝ E - 1) * (sphereSurfaceArea E * (r * Real.exp (-ψ_η r / δ)))
              = sphereSurfaceArea E *
                  ((r ^ (Module.finrank ℝ E - 1) * r) * Real.exp (-ψ_η r / δ)) := by ring
            _ = sphereSurfaceArea E * (r ^ Module.finrank ℝ E * Real.exp (-ψ_η r / δ)) := by
                rw [hp]
  have hmono_Ioi := setIntegral_mono_on (hψ_η.integrableOn_pow_exp_neg.const_mul (c_α * Real.cos α))
    hint_rhs measurableSet_Ioi fun r hr ↦ by
    have hr_pos : 0 < r := mem_Ioi.mp hr
    have hp : r ^ (Module.finrank ℝ E - 1) * r = r ^ Module.finrank ℝ E := by
      rw [← pow_succ, Nat.sub_add_cancel Module.finrank_pos]
    calc c_α * Real.cos α * (r ^ Module.finrank ℝ E * Real.exp (-ψ_η r / δ))
        = r ^ (Module.finrank ℝ E - 1) * (c_α * Real.cos α * (r * Real.exp (-ψ_η r / δ))) := by
          rw [← hp]; ring
      _ ≤ r ^ (Module.finrank ℝ E - 1) * ∫ ω : Metric.sphere (0 : E) 1,
            gibbsWeight G δ (r • (ω : E)) * ⟪r • (ω : E), (v : E)⟫ ∂(volume : Measure E).toSphere :=
          mul_le_mul_of_nonneg_left (hslice_lb hr_pos) (pow_nonneg hr_pos.le _)
  have hpol := TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hwt_inner_int
  simp only [smul_eq_mul] at hpol
  rw [← hpol, integral_const_mul] at hmono_Ioi
  have hinner_lb :
      Real.cos α * ∫ r : ℝ, r ∂(comparisonRadialMeasure (Module.finrank ℝ E) δ ψ_η) ≤
        ⟪gibbsBarycenter G δ, (v : E)⟫ := by
    rw [integral_id_comparisonRadialMeasure (Nat.succ_le_of_lt Module.finrank_pos) hψ_η,
      hinner_eq, hZ_eq, ← comparisonMass_def]
    have hmul := mul_le_mul_of_nonneg_left hmono_Ioi (inv_nonneg.mpr hZ_pos.le)
    rw [hZ_eq] at hmul
    refine le_trans (le_of_eq ?_) hmul
    field_simp [hc_pos.ne']
  have hcs_ub : ⟪gibbsBarycenter G δ, (v : E)⟫ ≤ ‖gibbsBarycenter G δ‖ := by
    simpa [norm_eq_of_mem_sphere v] using real_inner_le_norm (gibbsBarycenter G δ) (v : E)
  exact ⟨hG_prop, hG_lsc, hG₀, hG_strict, hG_dom, hZ_pos, hinner_lb, hcs_ub⟩

private lemma tendsto_integral_pow_exp_neg_add_mul {n : ℕ} {ψ : ℝ → ℝ} {δ : ℝ}
    (hψ : IsAdmissibleRadial n δ ψ) (k : ℕ)
    (hk : IntegrableOn (fun r : ℝ ↦ r ^ k * Real.exp (-ψ r / δ)) (Ioi 0)) :
    Tendsto (fun η : ℝ ↦ ∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-(ψ r + η * r) / δ))
      (𝓝[>] 0) (𝓝 (∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-ψ r / δ))) := by
  have hδ := hψ.delta_pos
  have hF_meas : ∀ᶠ η : ℝ in 𝓝[>] 0, AEStronglyMeasurable
      (fun r : ℝ ↦ r ^ k * Real.exp (-(ψ r + η * r) / δ)) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun η ↦ ((continuous_id.pow k).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn (((hψ.continuousOn.mono Ioi_subset_Ici_self).add
        (continuousOn_const.mul continuousOn_id)).neg.div_const δ))).aestronglyMeasurable
      measurableSet_Ioi
  have h_bound : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᵐ r : ℝ ∂(volume.restrict (Ioi 0)),
      ‖r ^ k * Real.exp (-(ψ r + η * r) / δ)‖ ≤ r ^ k * Real.exp (-ψ r / δ) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := (mem_Ioi.mp hr).le
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 k) (Real.exp_pos _).le)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hr0 k)
    exact div_le_div_of_nonneg_right (neg_le_neg (le_add_of_nonneg_right (mul_nonneg hη.1.le hr0)))
      hδ.le
  have h_lim : ∀ᵐ r : ℝ ∂(volume.restrict (Ioi 0)),
      Tendsto (fun η : ℝ ↦ r ^ k * Real.exp (-(ψ r + η * r) / δ)) (𝓝[>] 0)
        (𝓝 (r ^ k * Real.exp (-ψ r / δ))) := Eventually.of_forall fun r ↦ by
    have hcont : Continuous (fun η : ℝ ↦ r ^ k * Real.exp (-(ψ r + η * r) / δ)) :=
      continuous_const.mul (Real.continuous_exp.comp
        (((continuous_const.add (continuous_id.mul continuous_const)).neg).div_const δ))
    simpa only [zero_mul, add_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_integral_filter_of_dominated_convergence (fun r ↦ r ^ k * Real.exp (-ψ r / δ))
    hF_meas h_bound hk h_lim

/-- Asymptotic sharpness of the radial dominance bound within the class of proper, lower
semicontinuous, radially `ψ`-dominated potentials with strict unique minimizer at `0` and positive
Gibbs partition integral. -/
theorem exists_sharp_gibbsBarycenter [Nontrivial E] {ψ : ℝ → ℝ} {δ : ℝ}
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : E → EReal,
      VariationalAnalysis.IsProperPotential G ∧
      LowerSemicontinuous G ∧
      G 0 = 0 ∧
      (∀ z ≠ 0, 0 < G z) ∧
      IsRadialDominated ψ G ∧
      0 < gibbsPartition G δ ∧
      (∫ r : ℝ, r ∂(comparisonRadialMeasure (Module.finrank ℝ E) δ ψ)) - ε <
        ‖gibbsBarycenter G δ‖ := by
  set n := Module.finrank ℝ E
  set M : ℝ := ∫ r : ℝ, r ∂(comparisonRadialMeasure n δ ψ)
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq E zero_le_one
  let v : Metric.sphere (0 : E) 1 := ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀⟩
  have hcos_tend : Tendsto (fun α : ℝ ↦ Real.cos α * M) (𝓝[>] 0) (𝓝 M) := by
    simpa only [Real.cos_zero, one_mul] using
      ((Real.continuous_cos.tendsto 0).mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  obtain ⟨α, hα_gt, hα_mem⟩ :=
    ((hcos_tend.eventually (Ioi_mem_nhds (a := M - ε) (by linarith))).and
      (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2))).exists
  have hM_eq : M = (∫ r in Ioi (0 : ℝ), r ^ n * Real.exp (-ψ r / δ)) /
      ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-ψ r / δ) :=
    integral_id_comparisonRadialMeasure (Nat.succ_le_of_lt Module.finrank_pos) hψ
  have hden_ne : (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-ψ r / δ)) ≠ 0 := by
    rw [← comparisonMass_def]; exact (comparisonMass_pos hψ).ne'
  have hmean_tend : Tendsto
      (fun η : ℝ ↦ Real.cos α *
        ∫ r : ℝ, r ∂(comparisonRadialMeasure n δ (fun r ↦ ψ r + η * r)))
      (𝓝[>] 0) (𝓝 (Real.cos α * M)) := by
    have hdiv : Tendsto
        (fun η : ℝ ↦ (∫ r in Ioi (0 : ℝ), r ^ n * Real.exp (-(ψ r + η * r) / δ)) /
          ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * Real.exp (-(ψ r + η * r) / δ))
        (𝓝[>] 0) (𝓝 M) := by
      rw [hM_eq]
      exact (tendsto_integral_pow_exp_neg_add_mul hψ n hψ.integrableOn_pow_exp_neg).div
        (tendsto_integral_pow_exp_neg_add_mul hψ (n - 1) hψ.2.2.2) hden_ne
    refine (tendsto_const_nhds.mul hdiv).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
    rw [integral_id_comparisonRadialMeasure (Nat.succ_le_of_lt Module.finrank_pos)
      (isAdmissibleRadial_add_mul hψ hη.1.le)]
  obtain ⟨η, hη_gt, hη_mem⟩ :=
    ((hmean_tend.eventually (Ioi_mem_nhds (a := M - ε) (by linarith))).and
      (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨hprop, hlsc, h0, hstrict, hdom, hZ, hinner, hcs⟩ :=
    coneSharpness_inner_le_norm_gibbsBarycenter hψ v hα_mem hη_mem.1
  exact ⟨_, hprop, hlsc, h0, hstrict, hdom, hZ, hη_gt.trans_le (hinner.trans hcs)⟩

end ConeSharpness

end AbstractRadialDominance

section ErratumWitnesses

/-- Zero-partition counterexample: on any nontrivial finite-dimensional real inner product space,
`G := VariationalAnalysis.charIndicator {0}` is proper, lower semicontinuous, has `G 0 = 0`, has
strict unique minimizer at `0`, and is radially `r ^ 2 / 2`-dominated (an admissible profile), yet
`gibbsPartition G δ = 0` and `gibbsMeasure G δ` is not a probability measure. -/
theorem erratum_zero_partition_counterexample (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] {δ : ℝ} (hδ : 0 < δ) :
    let G : E → EReal := VariationalAnalysis.charIndicator ({0} : Set E)
    let ψ : ℝ → ℝ := fun r ↦ r ^ 2 / 2
    VariationalAnalysis.IsProperPotential G ∧
      LowerSemicontinuous G ∧
      G 0 = 0 ∧
      (∀ z ≠ 0, 0 < G z) ∧
      IsAdmissibleRadial (Module.finrank ℝ E) δ ψ ∧
      IsRadialDominated ψ G ∧
      gibbsPartition G δ = 0 ∧
      ¬ IsProbabilityMeasure (gibbsMeasure G δ) := by
  intro G ψ
  have hψ_adm : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ := by
    simpa only [ψ, one_div, inv_mul_eq_div] using
      isAdmissibleRadial_half_mul_sq (Nat.succ_le_of_lt Module.finrank_pos) hδ one_pos
  have hdom : IsRadialDominated ψ G := by
    intro ω hω r₁ r₂ hr₁ hr₁₂
    rcases eq_or_lt_of_le (hr₁.trans hr₁₂) with hr₂_zero | hr₂_pos
    · subst hr₂_zero
      have hr₁_zero : r₁ = 0 := le_antisymm hr₁₂ hr₁
      subst hr₁_zero; simp [G, ψ]
    · have hne : r₂ • ω ≠ 0 := fun h0 ↦ by
        have hn : ‖r₂ • ω‖ = 0 := by rw [h0, norm_zero]
        rw [norm_smul, Real.norm_of_nonneg (hr₁.trans hr₁₂), hω, mul_one] at hn; linarith
      simp [G, VariationalAnalysis.charIndicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)]
  have hZ_zero : gibbsPartition G δ = 0 := by
    rw [gibbsPartition_def]
    have hae : gibbsWeight G δ =ᵐ[volume] 0 := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with z hz
      rw [gibbsWeight_charIndicator _ hδ z, Set.indicator_of_notMem hz, Pi.zero_apply]
    rw [integral_congr_ae hae]; exact integral_zero E ℝ
  refine ⟨⟨VariationalAnalysis.charIndicator_ne_bot _, 0, by simp [G]⟩,
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr isClosed_singleton,
    by simp [G],
    fun z hz ↦ by simp [G, VariationalAnalysis.charIndicator_of_notMem
      (Set.mem_singleton_iff.not.mpr hz)],
    hψ_adm, hdom, hZ_zero, fun hprob ↦ ?_⟩
  have h1 := hprob.measure_univ
  rw [gibbsMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    hZ_zero, inv_zero] at h1
  simp at h1

private lemma isAdmissibleRadial_hinge_sq {n : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ) :
    IsAdmissibleRadial n δ (fun r : ℝ ↦ (max (r - 1) 0) ^ 2) := by
  set ψ : ℝ → ℝ := fun r ↦ (max (r - 1) 0) ^ 2
  have hlin_conv : ConvexOn ℝ (Ici 0) (fun r : ℝ ↦ max (r - 1) 0) :=
    ((convexOn_id (convex_Ici 0)).sub (concaveOn_const 1 (convex_Ici 0))).sup
      (convexOn_const 0 (convex_Ici 0))
  refine ⟨⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩,
    fun x _ y _ hxy ↦ pow_le_pow_left₀ (le_max_right (x - 1) 0)
      (max_le_max (sub_le_sub_right hxy 1) le_rfl) 2,
    by simp [ψ], ?_⟩
  · have hlin : max (a * x + b * y - 1) 0 ≤ a * max (x - 1) 0 + b * max (y - 1) 0 := by
      simpa only [smul_eq_mul] using hlin_conv.2 hx hy ha hb hab
    have hsq_mono : (max (a * x + b * y - 1) 0) ^ 2 ≤
        (a * max (x - 1) 0 + b * max (y - 1) 0) ^ 2 :=
      pow_le_pow_left₀ (le_max_right (a * x + b * y - 1) 0) hlin 2
    have hsq_conv : (a * max (x - 1) 0 + b * max (y - 1) 0) ^ 2 ≤
        a * (max (x - 1) 0) ^ 2 + b * (max (y - 1) 0) ^ 2 := by
      have hid : a * (max (x - 1) 0) ^ 2 + b * (max (y - 1) 0) ^ 2 -
          (a * max (x - 1) 0 + b * max (y - 1) 0) ^ 2 =
          a * b * (max (x - 1) 0 - max (y - 1) 0) ^ 2 := by
        linear_combination (a * (max (x - 1) 0) ^ 2 + b * (max (y - 1) 0) ^ 2) * hab.symm
      nlinarith [sq_nonneg (max (x - 1) 0 - max (y - 1) 0), mul_nonneg ha hb]
    simpa only [ψ, smul_eq_mul] using hsq_mono.trans hsq_conv
  · rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2), integrableOn_union]
    have hcont_fun : Continuous (fun r : ℝ ↦ r ^ (n - 1) * Real.exp (-ψ r / δ)) :=
      (continuous_id.pow _).mul (Real.continuous_exp.comp
        ((((continuous_id.sub continuous_const).max continuous_const).pow 2).neg.div_const δ))
    refine ⟨hcont_fun.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
    set b : ℝ := 1 / (4 * δ)
    have hb : 0 < b := by positivity
    have hn1 : (-1 : ℝ) < (n : ℝ) - 1 := by
      have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
    refine ((integrableOn_rpow_mul_exp_neg_mul_rpow hn1 zero_lt_two hb).mono_set
      (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2))).mono'
      (hcont_fun.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr2 : 2 < r := mem_Ioi.mp hr
    have hr0 : 0 < r := zero_lt_two.trans hr2
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0.le _) (Real.exp_pos _).le),
      ← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hr0.le _)
    have hsq : (r / 2) ^ 2 ≤ ψ r := sq_le_sq' (by linarith [le_max_right (r - 1) 0])
      (le_trans (by linarith) (le_max_left _ 0))
    have hdiv : b * r ^ (2 : ℝ) ≤ ψ r / δ := by
      rw [Real.rpow_two, show b * r ^ 2 = (r / 2) ^ 2 / δ by simp only [b]; ring]
      exact div_le_div_of_nonneg_right hsq hδ.le
    rw [neg_div, neg_mul]; exact neg_le_neg hdiv

/-- Non-unique minimizer cone counterexample: `ψ(r) := (max (r - 1) 0) ^ 2` is an admissible
radial majorant, yet `G_α(z) := ψ ‖z‖ + ι_{C_α}(z)` vanishes everywhere on
`Metric.closedBall 0 1 ∩ coneCap (v : E) α`, so `0` is not the unique minimizer of `G_α`. -/
theorem erratum_cone_nonunique_minimizer (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {δ : ℝ} (hδ : 0 < δ)
    (v : Metric.sphere (0 : E) 1) (α : ℝ) :
    let ψ : ℝ → ℝ := fun r ↦ (max (r - 1) 0) ^ 2
    let G : E → EReal := fun z ↦
      (ψ ‖z‖ : EReal) + VariationalAnalysis.charIndicator (coneCap (v : E) α) z
    IsAdmissibleRadial (Module.finrank ℝ E) δ ψ ∧
      VariationalAnalysis.IsProperPotential G ∧
      LowerSemicontinuous G ∧
      G 0 = 0 ∧
      IsRadialDominated ψ G ∧
      (∀ z ∈ Metric.closedBall (0 : E) 1 ∩ coneCap (v : E) α, G z = 0) ∧
      ∃ z ≠ 0, G z = 0 := by
  intro ψ G
  have hψ_adm : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ :=
    isAdmissibleRadial_hinge_sq (Nat.succ_le_of_lt Module.finrank_pos) hδ
  have hG_lsc : LowerSemicontinuous G := by
    have heq : G = fun z : E ↦
        ((ψ ‖z‖ + 0 * ‖z‖ : ℝ) : EReal) +
          VariationalAnalysis.charIndicator (coneCap (v : E) α) z := by
      ext z; simp [G]
    rw [heq]
    exact lowerSemicontinuous_coneSharpnessPotential hψ_adm (v : E) α 0
  have hvanish : ∀ z ∈ Metric.closedBall (0 : E) 1 ∩ coneCap (v : E) α, G z = 0 := fun z hz ↦ by
    have hz_norm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
    have hψz : ψ ‖z‖ = 0 := by simp [ψ, max_eq_right (sub_nonpos.mpr hz_norm)]
    simp [G, hψz, VariationalAnalysis.charIndicator_of_mem hz.2]
  have hv_mem : (v : E) ∈ Metric.closedBall (0 : E) 1 ∩ coneCap (v : E) α := by
    refine ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (norm_eq_of_mem_sphere v).le),
      ?_⟩
    rw [mem_coneCap, norm_eq_of_mem_sphere v, one_mul, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere v, one_pow]
    exact Real.cos_le_one α
  have hv_ne : (v : E) ≠ 0 := fun h0 ↦ by
    have hn := norm_eq_of_mem_sphere v; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  refine ⟨hψ_adm,
    ⟨fun z ↦ by dsimp only [G]; simp [VariationalAnalysis.charIndicator_ne_bot], 0, by simp [G, ψ]⟩,
    hG_lsc, by simp [G, ψ], ?_, hvanish, ⟨(v : E), hv_ne, hvanish _ hv_mem⟩⟩
  simpa only [zero_mul, add_zero] using
    isRadialDominated_coneSharpnessPotential (ψ := ψ) (v : E) α (η₁ := 0) (η₂ := 0) le_rfl

end ErratumWitnesses

/-! ### General Proximal Reduction (`Theorem \ref{general-theorem}`) -/

section GeneralProximalReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma proxEnergy_resolvent_finite {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) {lam : ℝ} (hlam : 0 < lam) {x p : E}
    (hp : p ∈ TauCeti.moreauYosidaResolvent f ⟨lam, hlam.le⟩ x) :
    proxEnergy f lam x p ≠ ⊤ ∧ proxEnergy f lam x p ≠ ⊥ := by
  have hbot : proxEnergy f lam x p ≠ ⊥ := proxEnergy_ne_bot (hprop.ne_bot p) lam x
  have hmin : IsMinOn (proxEnergy f lam x) Set.univ p := by
    have hmin' := (TauCeti.mem_moreauYosidaResolvent_iff_isMinOn).mp hp
    rw [proxEnergy_def]
    intro y hy
    have h := hmin' hy
    simp only [Set.mem_ofPred_eq,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (τ := (⟨lam, hlam.le⟩ : ℝ≥0)) hlam,
      dist_eq_norm] at h ⊢
    exact h
  obtain ⟨z₀, hz₀⟩ := hprop.exists_ne_top
  have hz₀_top : proxEnergy f lam x z₀ ≠ ⊤ := by
    rw [proxEnergy_apply]; exact EReal.add_ne_top hz₀ (EReal.coe_ne_top _)
  exact ⟨ne_top_of_le_ne_top hz₀_top (hmin (mem_univ z₀)), hbot⟩

private lemma reduced_proxEnergy_props {f : E → EReal}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    {lam : ℝ} (hlam : 0 < lam) {x p : E}
    (hp : p ∈ TauCeti.moreauYosidaResolvent f ⟨lam, hlam.le⟩ x) (δ : ℝ) :
    let G : E → EReal := fun z ↦
      proxEnergy f lam x (p + z) - ((proxEnergy f lam x p).toReal : EReal)
    (∀ z, G z ≠ ⊥) ∧ LowerSemicontinuous G ∧ G 0 = 0 ∧
      gibbsPartition G δ = Real.exp ((proxEnergy f lam x p).toReal / δ) *
        gibbsPartition (proxEnergy f lam x) δ := by
  intro G
  obtain ⟨hFp_top, hFp_bot⟩ := proxEnergy_resolvent_finite hprop hlam hp
  set c : ℝ := (proxEnergy f lam x p).toReal
  have hG_add : G = fun z ↦ proxEnergy f lam x (p + z) + ((-c : ℝ) : EReal) := by
    ext z; dsimp only [G]; rw [sub_eq_add_neg, EReal.coe_neg]
  refine ⟨fun z ↦ ?_, ?_, ?_, ?_⟩
  · rw [hG_add]; simp [hprop.ne_bot (p + z)]
  · rw [hG_add]
    exact lowerSemicontinuous_add_continuous_coe
      ((lowerSemicontinuous_proxEnergy hlsc lam x).comp (continuous_const.add continuous_id))
      continuous_const
  · simp only [G, add_zero]
    rw [EReal.coe_toReal hFp_top hFp_bot]
    exact EReal.sub_self hFp_top hFp_bot
  · rw [hG_add, gibbsPartition_add_coe, gibbsPartition_def, gibbsPartition_def]
    change Real.exp (- -c / δ) * ∫ y : E, gibbsWeight (proxEnergy f lam x) δ (p + y) =
      Real.exp ((proxEnergy f lam x p).toReal / δ) *
        ∫ y : E, gibbsWeight (proxEnergy f lam x) δ y
    rw [integral_add_left_eq_self (gibbsWeight (proxEnergy f lam x) δ) p]
    simp only [neg_neg, c]

/-- Without assuming weak convexity, if `(interior {y | f y ≠ ⊤}).Nonempty` and the reduced
potential `G(z) = F_x(p + z) - F_x(p)` is radially `ψ`-dominated with `ψ` admissible, then
`0 < gibbsPartition (proxEnergy f lam x) δ`. -/
theorem proxEnergy_sub_gibbsPartition_pos_of_nonempty_interior [Nontrivial E] {f : E → EReal}
    {ψ : ℝ → ℝ} {δ lam : ℝ} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) (hlam : 0 < lam) {x p : E}
    (hp : p ∈ TauCeti.moreauYosidaResolvent f ⟨lam, hlam.le⟩ x)
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ)
    (hG : IsRadialDominated ψ (fun z ↦
      proxEnergy f lam x (p + z) - ((proxEnergy f lam x p).toReal : EReal)))
    (hint : (interior {y : E | f y ≠ ⊤}).Nonempty) :
    0 < gibbsPartition (proxEnergy f lam x) δ := by
  have hδ := hψ.delta_pos
  obtain ⟨_, hG_lsc, hG₀, _⟩ := reduced_proxEnergy_props hprop hlsc hlam hp δ
  set c : ℝ := (proxEnergy f lam x p).toReal
  set G : E → EReal := fun z ↦ proxEnergy f lam x (p + z) - (c : EReal)
  have hint_G : Integrable (gibbsWeight G δ) volume :=
    integrable_gibbsWeight_of_isRadialDominated hG_lsc hG₀ hψ hG
  have hint_F : Integrable (gibbsWeight (proxEnergy f lam x) δ) volume := by
    have htr : Integrable (fun z ↦ gibbsWeight (proxEnergy f lam x) δ (p + z)) volume := by
      have hG_eq : G = fun z ↦ proxEnergy f lam x (p + z) + ((-c : ℝ) : EReal) := by
        ext z; dsimp only [G]; rw [sub_eq_add_neg, EReal.coe_neg]
      have heq : (fun z ↦ gibbsWeight (proxEnergy f lam x) δ (p + z)) =
          fun z ↦ Real.exp (-c / δ) * gibbsWeight G δ z := by
        ext z
        rw [hG_eq, gibbsWeight_add_coe, neg_neg, ← mul_assoc, ← Real.exp_add]
        simp only [neg_div, neg_add_cancel, Real.exp_zero, one_mul]
        rfl
      rw [heq]; exact hint_G.const_mul _
    simpa only [add_neg_cancel_left] using htr.comp_add_left (-p)
  rw [gibbsPartition_def]
  have hsupp_pos : 0 < volume (Function.support (gibbsWeight (proxEnergy f lam x) δ)) := by
    have hsub : interior {y : E | f y ≠ ⊤} ⊆
        Function.support (gibbsWeight (proxEnergy f lam x) δ) := by
      intro y hy
      have hFy_top : proxEnergy f lam x y ≠ ⊤ := by
        rw [proxEnergy_apply]; exact EReal.add_ne_top (interior_subset hy) (EReal.coe_ne_top _)
      rw [Function.mem_support,
        gibbsWeight_eq_exp_neg_div hFy_top (proxEnergy_ne_bot (hprop.ne_bot y) lam x) δ]
      exact (Real.exp_pos _).ne'
    exact (isOpen_interior.measure_pos volume hint).trans_le (measure_mono hsub)
  exact (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (gibbsWeight_nonneg _ δ)) hint_F).mpr hsupp_pos

/-- Translation identity `proxEstimator f δ lam x - p = gibbsBarycenter G δ` derived directly from
radial dominance of `G(z) := proxEnergy f lam x (p + z) - F_x(p)` without requiring weak
convexity. -/
theorem proxEstimator_sub_eq_gibbsBarycenter [Nontrivial E] {f : E → EReal} {ψ : ℝ → ℝ}
    {δ lam : ℝ} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) (hlam : 0 < lam) {x p : E}
    (hp : p ∈ TauCeti.moreauYosidaResolvent f ⟨lam, hlam.le⟩ x)
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ)
    (hG : IsRadialDominated ψ (fun z ↦
      proxEnergy f lam x (p + z) - ((proxEnergy f lam x p).toReal : EReal)))
    (hZ : 0 < gibbsPartition (proxEnergy f lam x) δ) :
    proxEstimator f δ lam x - p =
      gibbsBarycenter (fun z ↦
        proxEnergy f lam x (p + z) - ((proxEnergy f lam x p).toReal : EReal)) δ := by
  obtain ⟨_, hG_lsc, hG₀, hZ_eq⟩ := reduced_proxEnergy_props hprop hlsc hlam hp δ
  set c : ℝ := (proxEnergy f lam x p).toReal
  set G : E → EReal := fun z ↦ proxEnergy f lam x (p + z) - (c : EReal)
  have hZ_G : 0 < gibbsPartition G δ := by rw [hZ_eq]; exact mul_pos (Real.exp_pos _) hZ
  have : IsProbabilityMeasure (gibbsMeasure G δ) :=
    isProbabilityMeasure_gibbsMeasure_of_isRadialDominated hG_lsc hG₀ hψ hG hZ_G
  have hint_id : Integrable (id : E → E) (gibbsMeasure G δ) :=
    integrable_id_gibbsMeasure_of_isRadialDominated hG_lsc hG₀ hψ hG hZ_G
  rw [proxEstimator_eq_integral_gibbsMeasure hlsc hψ.delta_pos hlam x,
    ← gibbsMeasure_map_add (proxEnergy f lam x) p c δ]
  change (∫ y : E, id y ∂(gibbsMeasure G δ).map (fun z ↦ p + z)) - p = gibbsBarycenter G δ
  rw [integral_map (by fun_prop) aestronglyMeasurable_id]
  change (∫ z : E, (fun _ ↦ p) z + id z ∂(gibbsMeasure G δ)) - p = gibbsBarycenter G δ
  rw [integral_add (integrable_const p) hint_id, integral_const, probReal_univ, one_smul,
    add_sub_cancel_left, gibbsBarycenter_def]
  rfl

/-- General proximal reduction bound `‖m_δ(x) - p‖ ≤ E[R̃]` for any resolvent point `p` whose
recentered proximal energy `G(z) = F_x(p + z) - F_x(p)` is radially `ψ`-dominated. -/
theorem norm_proxEstimator_sub_le [Nontrivial E] {f : E → EReal} {ψ : ℝ → ℝ} {δ lam : ℝ}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hlam : 0 < lam) {x p : E}
    (hp : p ∈ TauCeti.moreauYosidaResolvent f ⟨lam, hlam.le⟩ x)
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ)
    (hG : IsRadialDominated ψ (fun z ↦
      proxEnergy f lam x (p + z) - ((proxEnergy f lam x p).toReal : EReal)))
    (hZ : 0 < gibbsPartition (proxEnergy f lam x) δ) :
    ‖proxEstimator f δ lam x - p‖ ≤
      ∫ r : ℝ, r ∂(comparisonRadialMeasure (Module.finrank ℝ E) δ ψ) := by
  obtain ⟨hG_bot, hG_lsc, hG₀, hZ_eq⟩ := reduced_proxEnergy_props hprop hlsc hlam hp δ
  rw [proxEstimator_sub_eq_gibbsBarycenter hprop hlsc hlam hp hψ hG hZ]
  exact norm_gibbsBarycenter_le hG_bot hG_lsc hG₀ hψ hG
    (by rw [hZ_eq]; exact mul_pos (Real.exp_pos _) hZ)

/-- Explicit radial integral-ratio form of the general proximal reduction bound. -/
theorem norm_proxEstimator_sub_le_div [Nontrivial E] {f : E → EReal} {ψ : ℝ → ℝ} {δ lam : ℝ}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hlam : 0 < lam) {x p : E}
    (hp : p ∈ TauCeti.moreauYosidaResolvent f ⟨lam, hlam.le⟩ x)
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ)
    (hG : IsRadialDominated ψ (fun z ↦
      proxEnergy f lam x (p + z) - ((proxEnergy f lam x p).toReal : EReal)))
    (hZ : 0 < gibbsPartition (proxEnergy f lam x) δ) :
    ‖proxEstimator f δ lam x - p‖ ≤
      (∫ r in Ioi (0 : ℝ), r ^ Module.finrank ℝ E * Real.exp (-ψ r / δ)) /
        ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * Real.exp (-ψ r / δ) :=
  (norm_proxEstimator_sub_le hprop hlsc hlam hp hψ hG hZ).trans_eq
    (integral_id_comparisonRadialMeasure (Nat.succ_le_of_lt Module.finrank_pos) hψ)

/-- General proximal reduction bound deriving `0 < gibbsPartition (proxEnergy f lam x) δ` from
`(interior {y | f y ≠ ⊤}).Nonempty`. -/
theorem norm_proxEstimator_sub_le_of_nonempty_interior [Nontrivial E] {f : E → EReal}
    {ψ : ℝ → ℝ} {δ lam : ℝ} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) (hlam : 0 < lam) {x p : E}
    (hp : p ∈ TauCeti.moreauYosidaResolvent f ⟨lam, hlam.le⟩ x)
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ)
    (hG : IsRadialDominated ψ (fun z ↦
      proxEnergy f lam x (p + z) - ((proxEnergy f lam x p).toReal : EReal)))
    (hint : (interior {y : E | f y ≠ ⊤}).Nonempty) :
    ‖proxEstimator f δ lam x - p‖ ≤
      ∫ r : ℝ, r ∂(comparisonRadialMeasure (Module.finrank ℝ E) δ ψ) :=
  norm_proxEstimator_sub_le hprop hlsc hlam hp hψ hG
    (proxEnergy_sub_gibbsPartition_pos_of_nonempty_interior hprop hlsc hlam hp hψ hG hint)

/-- General proximal reduction bound formulated with `VariationalAnalysis.proximalOp` assuming
`(TauCeti.moreauYosidaResolvent f ⟨lam, hlam.le⟩ x).Nonempty`. -/
theorem norm_proxEstimator_sub_proximalOp_le [Nontrivial E] {f : E → EReal} {ψ : ℝ → ℝ}
    {δ lam : ℝ} (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hlam : 0 < lam) {x : E}
    (hp_ne : (TauCeti.moreauYosidaResolvent f ⟨lam, hlam.le⟩ x).Nonempty)
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ)
    (hG : IsRadialDominated ψ (fun z ↦
      proxEnergy f lam x (VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x + z) -
        ((proxEnergy f lam x (VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x)).toReal :
          EReal)))
    (hZ : 0 < gibbsPartition (proxEnergy f lam x) δ) :
    ‖proxEstimator f δ lam x - VariationalAnalysis.proximalOp f ⟨lam, hlam.le⟩ x‖ ≤
      ∫ r : ℝ, r ∂(comparisonRadialMeasure (Module.finrank ℝ E) δ ψ) :=
  norm_proxEstimator_sub_le hprop hlsc hlam
    (VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent_of_nonempty hp_ne) hψ hG hZ

/-- Optimality of the comparison bound `E[R̃]` within the class of proper, lower semicontinuous,
radially `ψ`-dominated potentials. -/
theorem general_theorem_sharpness [Nontrivial E] {ψ : ℝ → ℝ} {δ : ℝ}
    (hψ : IsAdmissibleRadial (Module.finrank ℝ E) δ ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : E → EReal,
      VariationalAnalysis.IsProperPotential G ∧
      LowerSemicontinuous G ∧
      G 0 = 0 ∧
      (∀ z ≠ 0, 0 < G z) ∧
      IsRadialDominated ψ G ∧
      0 < gibbsPartition G δ ∧
      (∫ r : ℝ, r ∂(comparisonRadialMeasure (Module.finrank ℝ E) δ ψ)) - ε <
        ‖gibbsBarycenter G δ‖ :=
  exists_sharp_gibbsBarycenter hψ hε

/-- Explicit Gamma-function proximal error bound for the power-law profile
`ψ(r) = (μ / q) * r ^ q` (`1 < q`, `0 < μ`). -/
theorem norm_proxEstimator_sub_le_rpow [Nontrivial E] {f : E → EReal} {δ lam μ q : ℝ}
    (hprop : VariationalAnalysis.IsProperPotential f) (hlsc : LowerSemicontinuous f)
    (hδ : 0 < δ) (hlam : 0 < lam) (hμ : 0 < μ) (hq : 1 < q) {x p : E}
    (hp : p ∈ TauCeti.moreauYosidaResolvent f ⟨lam, hlam.le⟩ x)
    (hG : IsRadialDominated (fun r ↦ (μ / q) * r ^ q) (fun z ↦
      proxEnergy f lam x (p + z) - ((proxEnergy f lam x p).toReal : EReal)))
    (hZ : 0 < gibbsPartition (proxEnergy f lam x) δ) :
    ‖proxEstimator f δ lam x - p‖ ≤
      (q * δ / μ) ^ (1 / q) * Real.Gamma (((Module.finrank ℝ E : ℝ) + 1) / q) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / q) :=
  (norm_proxEstimator_sub_le hprop hlsc hlam hp
    (isAdmissibleRadial_rpow (Nat.succ_le_of_lt (Module.finrank_pos (R := ℝ) (M := E))) hδ hμ hq)
    hG hZ).trans_eq
    (integral_id_comparisonRadialMeasure_rpow (n := Module.finrank ℝ E)
      (Nat.succ_le_of_lt (Module.finrank_pos (R := ℝ) (M := E))) hδ hμ hq)

end GeneralProximalReduction

end Papers.arxiv_2607_08670
