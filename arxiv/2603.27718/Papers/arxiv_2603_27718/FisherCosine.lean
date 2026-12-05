module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2603_27718.Defs
public import TauCeti.Analysis.Normed.Module.Normalize
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import PaperLib.Statistics.LinearModel.GaussianProjection
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Beta.Square
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Post-Reduction Spherical Cosine Angles and Normal Linear-Model Replicates

This module formalizes the normal linear-model orthogonal-complement Fisher cosine-angle
distribution, Basu-type polar sufficiency independence, probability integral transform calibration,
and the `eqFisherDist1915` prefactor discrepancy counterexample from H. S. Battey and N. Reid,
*Induced replication and the assessment of models* (`arXiv:2603.27718v3`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2603.27718».fisherCosinePDFReal`, `fisherCosineMeasure`: Fisher cosine density on
  `(-1, 1)` and probability measure.
* `Papers.«arxiv-2603.27718».hasLaw_inner_indep_uniformSphereMeasure`,
  `hasLaw_inner_orthogonal_uniformSphereMeasure`, `cdf_fisherCosineMeasure_eq`,
  `cdf_inner_orthogonal_eq`, `hasLaw_cdf_inner_orthogonal_uniformMeasure`,
  `hasLaw_inner_orthogonal_linearModel`: spherical inner-product law, repaired CDF on `[-1, 1]`,
  `Uniform(0, 1)` probability integral transform, and full normal linear-model theorem.
* `Papers.«arxiv-2603.27718».fisherCosineLiteralCDF`, `fisherCosineLiteralCDF_counterexample`:
  printed display formula and four-dimensional counterexample (`EuclideanSpace ℝ (Fin 4)`).

## Source correspondence

* `inducedRepl20261115.tex` Section 2.2 (`secLinearReg`, `exampleRegression`, `eqQ`), lines
  156–175.
* `inducedRepl20261115.tex` Section 7 (`secSynthetic`, `exampleBRT`, `eqFisher1915`,
  `eqFisherDist1915`), lines 661–677 (`eqFisher1915` at lines 666–668; `eqFisherDist1915` at
  lines 672–674).

## Source discrepancy notes

See `Papers/arxiv-2603.27718/README.md` (`## Formalization Notes`, Item 6). In Section 7
(`exampleBRT`, `eqFisherDist1915`, `inducedRepl20261115.tex`, lines 672–674), the printed factor
`2` in the numerator of the incomplete-beta integral (persisting in v3) is four times too large
(`2` belongs in the denominator from `u = t ^ 2`, `du = 2 t dt`); both the repaired cumulative
distribution function (`cdf_inner_orthogonal_eq`) and a counterexample on
`EuclideanSpace ℝ (Fin 4)` (`fisherCosineLiteralCDF_counterexample`) are proved below.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal RealInnerProductSpace

private lemma uniformMeasure_zero_one_eq_restrict_Icc :
    uniformMeasure 0 1 = volume.restrict (Icc (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma nullSingletonClass_withDensity_volume (f : ℝ → ℝ≥0∞) :
    NullSingletonClass (volume.withDensity f) :=
  ⟨fun x ↦ withDensity_absolutelyContinuous volume f (measure_singleton x)⟩

private lemma hasLaw_cdf_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hX : HasLaw X μ P) : HasLaw (fun ω ↦ cdf (P.map X) (X ω)) (uniformMeasure 0 1) P := by
  have hcdf : HasLaw (cdf μ) (uniformMeasure 0 1) μ := ⟨(monotone_cdf μ).measurable.aemeasurable,
    by rw [Measure.cdf_map_eq_volume_restrict μ, uniformMeasure_zero_one_eq_restrict_Icc]⟩
  rw [hX.map_eq]; exact hcdf.fun_comp hX

/-! ### Post-reduction spherical cosine angles & Formalization Note 6 (`secSynthetic`) -/

/-- Orthogonal-complement dimension `finrank ℝ (X_subᗮ) = n - finrank ℝ X_sub` in `ℝ^n`. -/
private theorem finrank_orthogonal_covSubspace {n : ℕ}
    (X_sub : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Module.finrank ℝ (X_subᗮ) = n - Module.finrank ℝ X_sub := by
  have h := Submodule.finrank_add_finrank_orthogonal X_sub
  rw [finrank_euclideanSpace, Fintype.card_fin] at h; omega

/-- Fisher cosine-angle probability density on `(-1, 1)` for dimension `p = n - d₀ ≥ 2`. -/
noncomputable def fisherCosinePDFReal (p : ℕ) (z : ℝ) : ℝ :=
  if z ∈ Ioo (-1 : ℝ) 1 then
    Real.Gamma ((p : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((p : ℝ) - 1) / 2)) *
      (1 - z ^ 2) ^ (((p : ℝ) - 3) / 2)
  else 0
theorem fisherCosinePDFReal_def (p : ℕ) : fisherCosinePDFReal p = fun z ↦
    if z ∈ Ioo (-1 : ℝ) 1 then
      Real.Gamma ((p : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((p : ℝ) - 1) / 2)) *
        (1 - z ^ 2) ^ (((p : ℝ) - 3) / 2)
    else 0 := by rfl
@[simp] theorem fisherCosinePDFReal_apply (p : ℕ) (z : ℝ) : fisherCosinePDFReal p z =
    if z ∈ Ioo (-1 : ℝ) 1 then
      Real.Gamma ((p : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((p : ℝ) - 1) / 2)) *
        (1 - z ^ 2) ^ (((p : ℝ) - 3) / 2)
    else 0 := by rfl

/-- Closed-form expression for `fisherCosinePDFReal` on `(-1, 1)`. -/
theorem fisherCosinePDFReal_of_mem (p : ℕ) {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    fisherCosinePDFReal p z =
      Real.Gamma ((p : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((p : ℝ) - 1) / 2)) *
        (1 - z ^ 2) ^ (((p : ℝ) - 3) / 2) := by simp [hz]

/-- Probability measure on `ℝ` with Lebesgue density `fisherCosinePDFReal p`. -/
noncomputable def fisherCosineMeasure (p : ℕ) : Measure ℝ :=
  volume.withDensity (fun z ↦ ENNReal.ofReal (fisherCosinePDFReal p z))
theorem fisherCosineMeasure_def (p : ℕ) : fisherCosineMeasure p =
    volume.withDensity (fun z ↦ ENNReal.ofReal (fisherCosinePDFReal p z)) := by rfl

private lemma one_div_beta_one_half_eq (p : ℕ) :
    1 / beta (1 / 2) (((p : ℝ) - 1) / 2) =
      Real.Gamma ((p : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((p : ℝ) - 1) / 2)) := by
  rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq, one_div_div]; congr 2; ring

private lemma map_centered_betaMeasure_eq_fisherCosineMeasure {p : ℕ} (_hp : 2 ≤ p) :
    (betaMeasure (((p : ℝ) - 1) / 2) (((p : ℝ) - 1) / 2)).map (fun x ↦ -1 + 2 * x) =
      fisherCosineMeasure p := by
  let a := ((p : ℝ) - 1) / 2
  rw [betaMeasure_eq_withDensity_ofReal a a, map_affine_withDensity_volume _ two_ne_zero,
    fisherCosineMeasure_def]
  refine withDensity_congr_ae (Eventually.of_forall fun z ↦ ?_)
  rw [affineDensity_apply, abs_of_pos two_pos,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2⁻¹)]; congr 1
  have hsub : (z - -1) / 2 = (z + 1) / 2 := by ring
  rw [hsub]
  by_cases hz : z ∈ Ioo (-1 : ℝ) 1
  · rw [betaPDFReal_self_add_one_div_two a hz, fisherCosinePDFReal_of_mem p hz,
      ← one_div_beta_one_half_eq p]
    have hexp : a - 1 = ((p : ℝ) - 3) / 2 := by simp only [a]; ring
    rw [hexp]; ring
  · have hxn : ¬ (0 < (z + 1) / 2 ∧ (z + 1) / 2 < 1) := fun hx ↦
      hz ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hb0 : betaPDFReal a a ((z + 1) / 2) = 0 := by
      rw [ProbabilityTheory.betaPDFReal, ite_eq_right_iff.mpr fun h ↦ absurd h hxn]
    rw [hb0, mul_zero, fisherCosinePDFReal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hz]

/-- Inner product of two independent uniform random vectors on the unit sphere of an inner product
space `E` of dimension `p ≥ 2` has law `fisherCosineMeasure p`. -/
theorem hasLaw_inner_indep_uniformSphereMeasure {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hd : 2 ≤ Module.finrank ℝ E) {Q₁ Q₂ : Ω → Metric.sphere (0 : E) 1}
    (hIndep : IndepFun Q₁ Q₂ P) (hQ₁ : HasLaw Q₁ (uniformSphereMeasure E) P)
    (hQ₂ : HasLaw Q₂ (uniformSphereMeasure E) P) :
    HasLaw (fun ω ↦ ⟪(Q₁ ω : E), (Q₂ ω : E)⟫) (fisherCosineMeasure (Module.finrank ℝ E)) P := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le zero_lt_two hd)
  have _ : IsProbabilityMeasure P := hQ₁.isProbabilityMeasure
  have hprod := (indepFun_iff_hasLaw_prodMk_prod hQ₁ hQ₂).mp hIndep
  have him : Measurable
      (fun q : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 ↦ ⟪(q.1 : E), (q.2 : E)⟫) := by
    fun_prop
  have hmap : ((uniformSphereMeasure E).prod (uniformSphereMeasure E)).map
      (fun q ↦ ⟪(q.1 : E), (q.2 : E)⟫) = fisherCosineMeasure (Module.finrank ℝ E) := by
    rw [← map_centered_betaMeasure_eq_fisherCosineMeasure hd]
    ext A hA; rw [Measure.map_apply him hA, Measure.prod_apply (him hA)]
    have hc : ∀ v : Metric.sphere (0 : E) 1,
        uniformSphereMeasure E (Prod.mk v ⁻¹'
          ((fun q : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 ↦
            ⟪(q.1 : E), (q.2 : E)⟫) ⁻¹' A)) =
          ((betaMeasure (((Module.finrank ℝ E : ℝ) - 1) / 2)
            (((Module.finrank ℝ E : ℝ) - 1) / 2)).map (fun x ↦ -1 + 2 * x)) A := fun v ↦ by
      have hv : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
      change uniformSphereMeasure E
        ((fun u : Metric.sphere (0 : E) 1 ↦ ⟪(v : E), (u : E)⟫) ⁻¹' A) = _
      rw [← Measure.map_apply (by fun_prop) hA, map_inner_uniformSphereMeasure hd (v : E)]
      simp [hv]
    simp_rw [hc, lintegral_const, measure_univ, mul_one]
  exact (⟨him.aemeasurable, hmap⟩ :
    HasLaw (fun q : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 ↦ ⟪(q.1 : E), (q.2 : E)⟫)
      (fisherCosineMeasure (Module.finrank ℝ E)) _).fun_comp hprod

/-- Inner product of two independent synthetic replicates on `X_subᗮ` has Fisher cosine law. -/
theorem hasLaw_inner_orthogonal_uniformSphereMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (X_sub : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hd : Module.finrank ℝ X_sub + 2 ≤ n) {Q₁ Q₂ : Ω → Metric.sphere (0 : X_subᗮ) 1}
    (hIndep : IndepFun Q₁ Q₂ P) (hQ₁ : HasLaw Q₁ (uniformSphereMeasure X_subᗮ) P)
    (hQ₂ : HasLaw Q₂ (uniformSphereMeasure X_subᗮ) P) :
    HasLaw (fun ω ↦ ⟪(Q₁ ω : X_subᗮ), (Q₂ ω : X_subᗮ)⟫)
      (fisherCosineMeasure (n - Module.finrank ℝ X_sub)) P := by
  rw [← finrank_orthogonal_covSubspace X_sub]
  exact hasLaw_inner_indep_uniformSphereMeasure
    (by rw [finrank_orthogonal_covSubspace]; omega) hIndep hQ₁ hQ₂

/-- Repaired cumulative distribution function of `fisherCosineMeasure p` on `[-1, 1]`. -/
theorem cdf_fisherCosineMeasure_eq {p : ℕ} (hp : 2 ≤ p) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    cdf (fisherCosineMeasure p) z = 1 / 2 + (Real.Gamma ((p : ℝ) / 2) * Real.sign z) /
        (2 * Real.sqrt Real.pi * Real.Gamma (((p : ℝ) - 1) / 2)) *
        ∫ u in (0 : ℝ)..(z ^ 2), u ^ ((1 : ℝ) / 2 - 1) * (1 - u) ^ (((p : ℝ) - 1) / 2 - 1) := by
  let a := ((p : ℝ) - 1) / 2
  have ha : 0 < a :=
    div_pos (sub_pos.mpr (by exact_mod_cast lt_of_lt_of_le one_lt_two hp)) two_pos
  have h12 : (0 : ℝ) < 1 / 2 := by positivity
  let μ := fisherCosineMeasure p
  have hμ_eq : μ = (betaMeasure a a).map (fun x ↦ -1 + 2 * x) :=
    (map_centered_betaMeasure_eq_fisherCosineMeasure hp).symm
  have _ : IsProbabilityMeasure (betaMeasure a a) := isProbabilityMeasureBeta ha ha
  have _ : IsProbabilityMeasure μ := by
    rw [hμ_eq]; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have _ : NullSingletonClass μ := nullSingletonClass_withDensity_volume _
  have hneg_inv : μ.IsNegInvariant := by
    constructor; rw [hμ_eq, neg_map_affine]
    have hrefl : (betaMeasure a a).map (1 - ·) = betaMeasure a a := by
      have h1 : (fun x : ℝ ↦ 1 - x) = fun x ↦ 1 + (-1 : ℝ) * x := by ext x; ring
      rw [betaMeasure_eq_withDensity_ofReal a a, h1,
        map_affine_withDensity_volume _ (by norm_num)]
      refine withDensity_congr_ae (Eventually.of_forall fun y ↦ ?_)
      rw [affineDensity_apply]; have hy : (y - 1) / (-1 : ℝ) = 1 - y := by ring
      simp [hy, betaPDFReal_one_sub]
    have h2 : (fun x : ℝ ↦ - -1 + -2 * x) = (fun y : ℝ ↦ -1 + 2 * y) ∘ (1 - ·) := by
      ext x; simp; ring
    rw [h2, ← Measure.map_map (by fun_prop) (by fun_prop), hrefl]
  have hsq_map : μ.map (fun t : ℝ ↦ t ^ 2) = betaMeasure (1 / 2) a := by
    rw [hμ_eq, Measure.map_map (by fun_prop) (by fun_prop)]; exact betaMeasure_map_centered_sq a
  have hcdf_symm : ∀ x : ℝ, cdf μ (-x) = 1 - cdf μ x := fun x ↦ by
    have h := Measure.cdf_neg_of_measure_singleton_eq_zero (μ := μ) (x := -x)
      (by simp [measure_singleton])
    rw [hneg_inv.neg_eq_self, neg_neg] at h; exact h
  have hnn : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → cdf μ w = 1 / 2 + 1 / (2 * beta (1 / 2) a) *
      ∫ u in (0 : ℝ)..(w ^ 2), u ^ ((1 : ℝ) / 2 - 1) * (1 - u) ^ (a - 1) := fun w hw0 hw1 ↦ by
    have hw2_1 : w ^ 2 ≤ 1 := by nlinarith
    have hpre : (fun t : ℝ ↦ t ^ 2) ⁻¹' Iic (w ^ 2) = Icc (-w) w := by
      ext t; simp only [mem_preimage, mem_Iic, mem_Icc, sq_le_sq, abs_of_nonneg hw0, abs_le]
    have hlhs : (μ.map (fun t : ℝ ↦ t ^ 2)).real (Iic (w ^ 2)) = 2 * cdf μ w - 1 := by
      rw [map_measureReal_apply (by fun_prop) measurableSet_Iic, hpre,
        measureReal_congr Ioc_ae_eq_Icc.symm, Measure.measureReal_Ioc_eq_cdf_sub μ (by linarith),
        hcdf_symm w]; ring
    have hrhs : (betaMeasure (1 / 2) a).real (Iic (w ^ 2)) = (1 / beta (1 / 2) a) *
        ∫ u in (0 : ℝ)..(w ^ 2), u ^ ((1 : ℝ) / 2 - 1) * (1 - u) ^ (a - 1) := by
      have hind := integral_betaMeasure_eq_one_div_beta_smul h12 ha
        ((Iic (w ^ 2)).indicator (1 : ℝ → ℝ))
      rw [integral_indicator_one measurableSet_Iic, smul_eq_mul] at hind; rw [hind]; congr 1
      have hsm : (fun x : ℝ ↦ (x ^ ((1 : ℝ) / 2 - 1) * (1 - x) ^ (a - 1)) •
            (Iic (w ^ 2)).indicator (1 : ℝ → ℝ) x) =
          (Iic (w ^ 2)).indicator (fun u ↦ u ^ ((1 : ℝ) / 2 - 1) * (1 - u) ^ (a - 1)) := by
        ext u; simp only [indicator_apply, Pi.one_apply, smul_eq_mul]; split_ifs <;> ring
      have hint : Iic (w ^ 2) ∩ Ioc 0 1 = Ioc 0 (w ^ 2) := by
        ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, le_trans h2 hw2_1⟩⟩
      rw [hsm, Measure.restrict_congr_set Ioo_ae_eq_Ioc, integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, hint,
        ← intervalIntegral.integral_of_le (sq_nonneg w)]
    rw [hsq_map] at hlhs
    calc cdf μ w = (1 + (2 * cdf μ w - 1)) / 2 := by ring
      _ = _ := by rw [hlhs.symm.trans hrhs]; ring
  have hc_eq : 1 / (2 * beta (1 / 2) a) =
      Real.Gamma ((p : ℝ) / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (((p : ℝ) - 1) / 2)) := by
    calc 1 / (2 * beta (1 / 2) a) = (1 / 2) * (1 / beta (1 / 2) a) := by ring
      _ = _ := by rw [one_div_beta_one_half_eq p]; ring
  rcases lt_trichotomy z 0 with hlt | rfl | hgt
  · have hz' : cdf μ z = 1 - cdf μ (-z) := by simpa using hcdf_symm (-z)
    rw [hz', hnn (-z) (by linarith) (by linarith [hz.1]), neg_sq, Real.sign_of_neg hlt, hc_eq]
    ring
  · rw [hnn 0 (le_refl 0) zero_le_one, Real.sign_zero, zero_pow two_ne_zero]; simp
  · rw [hnn z hgt.le hz.2, Real.sign_of_pos hgt, hc_eq]; ring

/-- Repaired cumulative distribution function of `Z = ⟪Q₁, Q₂⟫` on `X_subᗮ`. -/
theorem cdf_inner_orthogonal_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (X_sub : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hd : Module.finrank ℝ X_sub + 2 ≤ n)
    {Q₁ Q₂ : Ω → Metric.sphere (0 : X_subᗮ) 1} (hIndep : IndepFun Q₁ Q₂ P)
    (hQ₁ : HasLaw Q₁ (uniformSphereMeasure X_subᗮ) P)
    (hQ₂ : HasLaw Q₂ (uniformSphereMeasure X_subᗮ) P) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    let p := n - Module.finrank ℝ X_sub
    cdf (P.map (fun ω ↦ ⟪(Q₁ ω : X_subᗮ), (Q₂ ω : X_subᗮ)⟫)) z =
      1 / 2 + (Real.Gamma ((p : ℝ) / 2) * Real.sign z) /
        (2 * Real.sqrt Real.pi * Real.Gamma (((p : ℝ) - 1) / 2)) *
        ∫ u in (0 : ℝ)..(z ^ 2), u ^ ((1 : ℝ) / 2 - 1) * (1 - u) ^ (((p : ℝ) - 1) / 2 - 1) := by
  intro p; rw [(hasLaw_inner_orthogonal_uniformSphereMeasure X_sub hd hIndep hQ₁ hQ₂).map_eq]
  exact cdf_fisherCosineMeasure_eq (by omega) hz

/-- Probability integral transform of `Z = ⟪Q₁, Q₂⟫` on `X_subᗮ` has law `uniformMeasure 0 1`. -/
theorem hasLaw_cdf_inner_orthogonal_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (X_sub : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hd : Module.finrank ℝ X_sub + 2 ≤ n)
    {Q₁ Q₂ : Ω → Metric.sphere (0 : X_subᗮ) 1} (hIndep : IndepFun Q₁ Q₂ P)
    (hQ₁ : HasLaw Q₁ (uniformSphereMeasure X_subᗮ) P)
    (hQ₂ : HasLaw Q₂ (uniformSphereMeasure X_subᗮ) P) :
    let Z := fun ω ↦ ⟪(Q₁ ω : X_subᗮ), (Q₂ ω : X_subᗮ)⟫
    HasLaw (fun ω ↦ cdf (P.map Z) (Z ω)) (uniformMeasure 0 1) P := by
  intro Z
  have hZ := hasLaw_inner_orthogonal_uniformSphereMeasure X_sub hd hIndep hQ₁ hQ₂
  let p := n - Module.finrank ℝ X_sub
  have hp : 2 ≤ p := by omega
  let a := ((p : ℝ) - 1) / 2
  have ha : 0 < a :=
    div_pos (sub_pos.mpr (by exact_mod_cast lt_of_lt_of_le one_lt_two hp)) two_pos
  have _ : IsProbabilityMeasure (betaMeasure a a) := isProbabilityMeasureBeta ha ha
  have _ : IsProbabilityMeasure (fisherCosineMeasure p) := by
    rw [← map_centered_betaMeasure_eq_fisherCosineMeasure hp]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have _ : NullSingletonClass (fisherCosineMeasure p) := nullSingletonClass_withDensity_volume _
  exact hasLaw_cdf_uniformMeasure hZ

/-- In the normal linear model `Y_j = μ_j + σ_j • U_j` (`μ_j ∈ X_sub`, `0 < σ_j`,
`U₁, U₂ ~ stdGaussian (EuclideanSpace ℝ (Fin n))` independent), each normalized orthogonal
residual direction `Q_j = sphereDirection e (X_subᗮ.orthogonalProjectionOnto (Y_j ω))` follows
`uniformSphereMeasure X_subᗮ` independently of the sufficient statistic
`(X_sub.starProjection (Y_j ω), ‖X_subᗮ.starProjection (Y_j ω)‖)`, their inner product follows
`fisherCosineMeasure (n - finrank ℝ X_sub)`, and its probability integral transform is
`uniformMeasure 0 1`. -/
theorem hasLaw_inner_orthogonal_linearModel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (X_sub : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hd : Module.finrank ℝ X_sub + 2 ≤ n) (e : Metric.sphere (0 : X_subᗮ) 1)
    {U₁ U₂ : Ω → EuclideanSpace ℝ (Fin n)} (hIndep : IndepFun U₁ U₂ P)
    (hU₁ : HasLaw U₁ (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    (hU₂ : HasLaw U₂ (stdGaussian (EuclideanSpace ℝ (Fin n))) P)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin n)} (hμ₁ : μ₁ ∈ X_sub) (hμ₂ : μ₂ ∈ X_sub)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    let Y₁ := fun ω ↦ μ₁ + σ₁ • U₁ ω
    let Y₂ := fun ω ↦ μ₂ + σ₂ • U₂ ω
    let Q₁ := fun ω ↦ TauCeti.sphereDirection e (X_subᗮ.orthogonalProjectionOnto (Y₁ ω))
    let Q₂ := fun ω ↦ TauCeti.sphereDirection e (X_subᗮ.orthogonalProjectionOnto (Y₂ ω))
    let Z := fun ω ↦ ⟪(Q₁ ω : X_subᗮ), (Q₂ ω : X_subᗮ)⟫
    HasLaw Q₁ (uniformSphereMeasure X_subᗮ) P ∧
    HasLaw Q₂ (uniformSphereMeasure X_subᗮ) P ∧
    IndepFun (fun ω ↦ (X_sub.starProjection (Y₁ ω), ‖X_subᗮ.starProjection (Y₁ ω)‖)) Q₁ P ∧
    HasLaw Z (fisherCosineMeasure (n - Module.finrank ℝ X_sub)) P ∧
    HasLaw (fun ω ↦ cdf (P.map Z) (Z ω)) (uniformMeasure 0 1) P := by
  intro Y₁ Y₂ Q₁ Q₂ Z
  have hQ₁ := hU₁.sphereDirection_orthogonalProjectionOnto_linearModel X_sub e hμ₁ hσ₁
  have hQ₂ := hU₂.sphereDirection_orthogonalProjectionOnto_linearModel X_sub e hμ₂ hσ₂
  have hBasu := hU₁.indepFun_starProjection_norm_sphereDirection_linearModel X_sub e hμ₁ hσ₁
  let φ₁ : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : X_subᗮ) 1 :=
    fun x ↦ TauCeti.sphereDirection e (X_subᗮ.orthogonalProjectionOnto (μ₁ + σ₁ • x))
  let φ₂ : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : X_subᗮ) 1 :=
    fun x ↦ TauCeti.sphereDirection e (X_subᗮ.orthogonalProjectionOnto (μ₂ + σ₂ • x))
  have hφ₁ : Measurable φ₁ :=
    (TauCeti.measurable_sphereDirection e).comp (Continuous.measurable (by fun_prop))
  have hφ₂ : Measurable φ₂ :=
    (TauCeti.measurable_sphereDirection e).comp (Continuous.measurable (by fun_prop))
  have hIndepQ : IndepFun Q₁ Q₂ P := by
    change IndepFun (φ₁ ∘ U₁) (φ₂ ∘ U₂) P
    exact hIndep.comp hφ₁ hφ₂
  exact ⟨hQ₁, hQ₂, hBasu,
    hasLaw_inner_orthogonal_uniformSphereMeasure X_sub hd hIndepQ hQ₁ hQ₂,
    hasLaw_cdf_inner_orthogonal_uniformMeasure X_sub hd hIndepQ hQ₁ hQ₂⟩

/-- Literal display expression printed for the cosine-angle cumulative distribution function with
factor `2` in the numerator instead of the denominator. -/
noncomputable def fisherCosineLiteralCDF (p : ℕ) (z : ℝ) : ℝ :=
  1 / 2 + (2 * Real.Gamma ((p : ℝ) / 2) * Real.sign z) /
    (Real.sqrt Real.pi * Real.Gamma (((p : ℝ) - 1) / 2)) *
    ∫ u in (0 : ℝ)..(z ^ 2), u ^ ((1 : ℝ) / 2 - 1) * (1 - u) ^ (((p : ℝ) - 1) / 2 - 1)
theorem fisherCosineLiteralCDF_def (p : ℕ) : fisherCosineLiteralCDF p = fun z ↦
    1 / 2 + (2 * Real.Gamma ((p : ℝ) / 2) * Real.sign z) /
      (Real.sqrt Real.pi * Real.Gamma (((p : ℝ) - 1) / 2)) *
      ∫ u in (0 : ℝ)..(z ^ 2), u ^ ((1 : ℝ) / 2 - 1) * (1 - u) ^ (((p : ℝ) - 1) / 2 - 1) := by rfl
@[simp] theorem fisherCosineLiteralCDF_apply (p : ℕ) (z : ℝ) : fisherCosineLiteralCDF p z =
    1 / 2 + (2 * Real.Gamma ((p : ℝ) / 2) * Real.sign z) /
      (Real.sqrt Real.pi * Real.Gamma (((p : ℝ) - 1) / 2)) *
      ∫ u in (0 : ℝ)..(z ^ 2), u ^ ((1 : ℝ) / 2 - 1) * (1 - u) ^ (((p : ℝ) - 1) / 2 - 1) := by rfl

/-- Genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 4)` (`n = 4`, `d₀ = 1`, `p = 3`):
at `z = 1 / 2`, `cdf (P.map Z) (1 / 2) = 3 / 4`, while `fisherCosineLiteralCDF 3 (1 / 2) = 3 / 2`.
-/
theorem fisherCosineLiteralCDF_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    let X_sub : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := ℝ ∙ e₀
    let P := (uniformSphereMeasure X_subᗮ).prod (uniformSphereMeasure X_subᗮ)
    let Q₁ : Metric.sphere (0 : X_subᗮ) 1 × Metric.sphere (0 : X_subᗮ) 1 →
      Metric.sphere (0 : X_subᗮ) 1 := Prod.fst
    let Q₂ : Metric.sphere (0 : X_subᗮ) 1 × Metric.sphere (0 : X_subᗮ) 1 →
      Metric.sphere (0 : X_subᗮ) 1 := Prod.snd
    let Z := fun ω ↦ ⟪(Q₁ ω : X_subᗮ), (Q₂ ω : X_subᗮ)⟫
    Module.finrank ℝ X_sub = 1 ∧ Module.finrank ℝ X_sub + 2 ≤ 4 ∧ IndepFun Q₁ Q₂ P ∧
      HasLaw Q₁ (uniformSphereMeasure X_subᗮ) P ∧ HasLaw Q₂ (uniformSphereMeasure X_subᗮ) P ∧
      cdf (P.map Z) (1 / 2) = 3 / 4 ∧
      fisherCosineLiteralCDF (4 - Module.finrank ℝ X_sub) (1 / 2) = 3 / 2 ∧
      1 < fisherCosineLiteralCDF (4 - Module.finrank ℝ X_sub) (1 / 2) ∧
      cdf (P.map Z) (1 / 2) ≠ fisherCosineLiteralCDF (4 - Module.finrank ℝ X_sub) (1 / 2) := by
  intro e₀ X_sub P Q₁ Q₂ Z
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    have h10 : (1 : ℝ) = 0 := by
      simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 0) h0
    norm_num at h10
  have hdim : Module.finrank ℝ X_sub = 1 := finrank_span_singleton he₀
  have hdim_le : Module.finrank ℝ X_sub + 2 ≤ 4 := by omega
  have hperp_dim : Module.finrank ℝ X_subᗮ = 3 := by rw [finrank_orthogonal_covSubspace, hdim]
  have _ : Nontrivial X_subᗮ := Module.nontrivial_of_finrank_pos (by rw [hperp_dim]; norm_num)
  have hQ₁ : HasLaw Q₁ (uniformSphereMeasure X_subᗮ) P :=
    ⟨measurable_fst.aemeasurable, by simp [P, Q₁, Measure.map_fst_prod]⟩
  have hQ₂ : HasLaw Q₂ (uniformSphereMeasure X_subᗮ) P :=
    ⟨measurable_snd.aemeasurable, by simp [P, Q₂, Measure.map_snd_prod]⟩
  have hIndep : IndepFun Q₁ Q₂ P := (indepFun_iff_hasLaw_prodMk_prod hQ₁ hQ₂).mpr HasLaw.id
  have hint : ∫ u in (0 : ℝ)..((1 / 2 : ℝ) ^ 2),
      u ^ ((1 : ℝ) / 2 - 1) * (1 - u) ^ (((3 : ℝ) - 1) / 2 - 1) = 1 := by
    have hexp0 : ((3 : ℝ) - 1) / 2 - 1 = 0 := by norm_num
    have hexp1 : (1 : ℝ) / 2 - 1 = -(1 / 2) := by norm_num
    have hsq14 : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
    rw [hexp0, hexp1, hsq14]; simp only [Real.rpow_zero, mul_one]
    rw [integral_rpow (Or.inl (by norm_num))]
    have h1 : (-(1 / 2 : ℝ) + 1) = 1 / 2 := by norm_num
    have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 :=
      (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr (by norm_num)
    rw [h1, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow, hsq]; norm_num
  have hG32 : Real.Gamma ((3 : ℝ) / 2) = (1 / 2) * Real.sqrt Real.pi := by
    have h32 : (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hG1 : Real.Gamma (((3 : ℝ) - 1) / 2) = 1 := by
    have : ((3 : ℝ) - 1) / 2 = 1 := by norm_num
    rw [this, Real.Gamma_one]
  have hπ_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hp3 : 4 - Module.finrank ℝ X_sub = 3 := by omega
  have hcdf_val : cdf (P.map Z) (1 / 2) = 3 / 4 := by
    rw [cdf_inner_orthogonal_eq X_sub hdim_le hIndep hQ₁ hQ₂ ⟨by norm_num, by norm_num⟩, hp3]
    simp only [Nat.cast_ofNat]
    rw [Real.sign_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hint, hG32, hG1]
    field_simp [hπ_ne]; ring
  have hlit_val : fisherCosineLiteralCDF (4 - Module.finrank ℝ X_sub) (1 / 2) = 3 / 2 := by
    rw [hp3, fisherCosineLiteralCDF_apply]; simp only [Nat.cast_ofNat]
    rw [Real.sign_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hint, hG32, hG1]
    field_simp [hπ_ne]; ring
  exact ⟨hdim, hdim_le, hIndep, hQ₁, hQ₂, hcdf_val, hlit_val, by rw [hlit_val]; norm_num,
    by rw [hcdf_val, hlit_val]; norm_num⟩

end Papers.arxiv_2603_27718
