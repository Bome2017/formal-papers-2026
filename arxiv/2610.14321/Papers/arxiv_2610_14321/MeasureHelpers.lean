module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs, "The
   Liouville property for entire local minimizers from the space $BV_{\mathrm{loc}}(\R^2,\R^N)$
   of variational integrals with linear growth", arXiv:2610.14321,
   https://arxiv.org/abs/2610.14321. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.14321/README.md.
-/

public import PaperLib.Analysis.BoundedDeformation.LebesgueDecomposition
public import PaperLib.Analysis.BoundedDeformation.StrainMeasure
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import TauCeti.Analysis.BoundedVariation.LebesgueDecomposition

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.BoundedVariation.PolarDecomposition
import TauCeti.Analysis.Distribution.Constancy.Basic
import TauCeti.MeasureTheory.VectorMeasure.Integral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Measure-Theoretic, Cutoff, Constancy, and Scalar–Vector BV Bridges

This module provides reusable analytic and measure-theoretic infrastructure on `ℝ²` and `ℝᴺ`
for variational integrals of linear growth on `BV_{\mathrm{loc}}(\mathbb{R}^2, \mathbb{R}^N)`,
verified under standard Lean axioms:

1. **Total variation of weighted vector measures**: identification of the variation measure and
   real set-integral of a Banach-valued or Euclidean-valued vector measure weighted by a
   nonnegative integrable scalar density.
2. **Polar-density integrals under scalar weighting**: transformation of integrals of measurable
   functions of linear growth evaluated on the unit polar density of a scalar-weighted
   matrix-valued measure, both for nonnegative weights and for even integrands.
3. **Scaled radial smooth cutoffs**: an explicit family of smooth compactly supported radial
   cutoffs `radialCutoff R` on `ℝ²` with uniform scale-invariant gradient and Dirichlet-energy
   bounds.
4. **Distributional constancy on `ℝ²`**: any locally integrable `ℝᴺ`-valued function whose
   coordinate distributional derivatives vanish against smooth compactly supported test functions on
   all open balls is almost everywhere constant.
5. **Scalar–vector BV bridge for `N = 1`**: equivalence of `MeasureTheory.MemBVVec` and
   `TauCeti.MemBV`, equality of the total variation measures, and identification of the entrywise
   singular part variation and Radon–Nikodym derivative norm with `TauCeti`'s singular variation
   and `TauCeti.acDerivativeDensity`.

## Main declarations

* `Papers.«arxiv-2610.14321».variation_withDensity_nonneg`,
  `Papers.«arxiv-2610.14321».variation_real_withDensity_nonneg`,
  `Papers.«arxiv-2610.14321».variation_withDensity_nonneg_euclidean`.
* `Papers.«arxiv-2610.14321».integral_polar_withDensity_nonneg`,
  `Papers.«arxiv-2610.14321».integral_polar_withDensity_even`.
* `Papers.«arxiv-2610.14321».radialCutoff`,
  `Papers.«arxiv-2610.14321».exists_radialCutoff_bounds`.
* `Papers.«arxiv-2610.14321».exists_ae_eq_const_of_forall_testFunction_integral_eq_zero`.
* `Papers.«arxiv-2610.14321».matrixSingularPart`, `Papers.«arxiv-2610.14321».matrixRnDeriv`,
  `Papers.«arxiv-2610.14321».memBVVec_fin_one_iff_memBV`,
  `Papers.«arxiv-2610.14321».variation_distributionalDeriv_fin_one`,
  `Papers.«arxiv-2610.14321».singularPart_distributionalDeriv_fin_one`.

## Source correspondence

* Total variation of scalar-weighted vector measures: `variation_withDensity_nonneg`,
  `variation_real_withDensity_nonneg`, and `variation_withDensity_nonneg_euclidean`.
* Polar-density integral identities under scalar weighting: `integral_polar_withDensity_nonneg` and
  `integral_polar_withDensity_even`.
* Scaled radial cutoff family and uniform energy estimates: `radialCutoff` and
  `exists_radialCutoff_bounds`.
* Distributional constancy on the plane:
  `exists_ae_eq_const_of_forall_testFunction_integral_eq_zero`.
* Scalar–vector BV identification for `N = 1`: `memBVVec_fin_one_iff_memBV`,
  `variation_distributionalDeriv_fin_one`, and `singularPart_distributionalDeriv_fin_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_14321

open Filter LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius
  NNReal Topology

/-! ### 1. Total Variation of Weighted Vector Measures -/

section WeightedVariation

/-- The total variation measure of a Banach-valued vector measure weighted by a nonnegative
integrable scalar density `g` equals the measure with density `ENNReal.ofReal ∘ g` with respect
to `μ.variation`. -/
theorem variation_withDensity_nonneg {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : VectorMeasure X E) {g : X → ℝ} (hg_int : Integrable g μ.variation)
    (hg_nonneg : ∀ᵐ x ∂μ.variation, 0 ≤ g x) :
    (μ.withDensity g (ContinuousLinearMap.lsmul ℝ ℝ)).variation =
      μ.variation.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  have hB : ∀ (c : ℝ) (y : E),
      ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) c y‖₊ = ‖c‖₊ * ‖y‖₊ :=
    fun c y ↦ Subtype.ext (norm_smul c y)
  rw [VectorMeasure.variation_withDensity hg_int hB,
    VectorMeasure.variation_transpose_eq μ (ContinuousLinearMap.lsmul ℝ ℝ) hB]
  refine withDensity_congr_ae ?_
  filter_upwards [hg_nonneg] with x hx
  exact Real.eNorm_of_nonneg hx

/-- Set-level real integral formula for the total variation of a Banach-valued vector measure
weighted by a nonnegative integrable scalar density `g`. -/
theorem variation_real_withDensity_nonneg {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : VectorMeasure X E) {g : X → ℝ} (hg_int : Integrable g μ.variation)
    (hg_nonneg : ∀ᵐ x ∂μ.variation, 0 ≤ g x) {B : Set X} (hB : MeasurableSet B) :
    (μ.withDensity g (ContinuousLinearMap.lsmul ℝ ℝ)).variation.real B =
      ∫ x in B, g x ∂μ.variation := by
  rw [variation_withDensity_nonneg μ hg_int hg_nonneg, measureReal_def,
    MeasureTheory.withDensity_apply _ hB]
  have hnonneg : ∀ᵐ x ∂(μ.variation.restrict B), 0 ≤ g x := ae_restrict_of_ae hg_nonneg
  have hofReal : ENNReal.ofReal (∫ x in B, g x ∂μ.variation) =
      ∫⁻ x in B, ENNReal.ofReal (g x) ∂μ.variation :=
    ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn hnonneg
  rw [← hofReal, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg)]

/-- Specialization of `variation_withDensity_nonneg` to `ℝ^m`-valued measures. -/
theorem variation_withDensity_nonneg_euclidean {X : Type*} [MeasurableSpace X] {m : ℕ}
    (μ : VectorMeasure X (EuclideanSpace ℝ (Fin m))) {g : X → ℝ}
    (hg_int : Integrable g μ.variation) (hg_nonneg : ∀ᵐ x ∂μ.variation, 0 ≤ g x) :
    (μ.withDensity g (ContinuousLinearMap.lsmul ℝ ℝ)).variation =
      μ.variation.withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
  variation_withDensity_nonneg μ hg_int hg_nonneg

end WeightedVariation

/-! ### 2. Polar-Density Integrals Under Scalar Weighting -/

section PolarWeightedIntegral

private def signNonzero (r : ℝ) : ℝ :=
  if 0 ≤ r then 1 else -1

private lemma abs_mul_signNonzero (r : ℝ) : |r| * signNonzero r = r := by
  by_cases hr : 0 ≤ r
  · simp [signNonzero, hr, abs_of_nonneg hr]
  · have hlt : r < 0 := lt_of_not_ge hr
    simp [signNonzero, hr, abs_of_neg hlt]

private lemma abs_signNonzero (r : ℝ) : |signNonzero r| = 1 := by
  by_cases hr : 0 ≤ r <;> simp [signNonzero, hr]

private lemma signNonzero_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (r : ℝ) (p : E) : signNonzero r • p = if 0 ≤ r then p else -p := by
  by_cases hr : 0 ≤ r <;> simp [signNonzero, hr]

private lemma aestronglyMeasurable_signNonzero_comp {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {h : Ω → ℝ} (hh : AEStronglyMeasurable h ν) :
    AEStronglyMeasurable (fun x ↦ signNonzero (h x)) ν := by
  have hmeas_snz : Measurable signNonzero :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hmeas_comp : Measurable (fun x ↦ signNonzero (hh.aemeasurable.mk h x)) :=
    hmeas_snz.comp hh.aemeasurable.measurable_mk
  refine hmeas_comp.aestronglyMeasurable.congr ?_
  filter_upwards [hh.aemeasurable.ae_eq_mk] with x hx
  rw [hx]

private lemma withDensity_lsmul_eq_of_withDensityᵥ {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (ν : Measure Ω) (μ : VectorMeasure Ω (Matrix (Fin 2) (Fin N) ℝ))
    (ξ : Ω → Matrix (Fin 2) (Fin N) ℝ) (hμ : μ = ν.withDensityᵥ ξ)
    (h : Ω → ℝ) :
    μ.withDensity h (ContinuousLinearMap.lsmul ℝ ℝ) =
      (ν.withDensityᵥ ξ).withDensity h (ContinuousLinearMap.lsmul ℝ ℝ) := by
  obtain rfl := hμ
  rfl

private lemma ae_polar_withDensity_of_withDensityᵥ {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (ν : Measure Ω) [IsFiniteMeasure ν] {ξ : Ω → Matrix (Fin 2) (Fin N) ℝ}
    (hξ_int : Integrable ξ ν) (hξ_norm : ∀ᵐ x ∂ν, ‖ξ x‖ = 1)
    {h : Ω → ℝ} (hh_meas : AEStronglyMeasurable h ν)
    (hh_bdd : ∃ C, ∀ x, |h x| ≤ C)
    {ξ_h : Ω → Matrix (Fin 2) (Fin N) ℝ} (hξh_meas : Measurable ξ_h)
    (hμh : (ν.withDensityᵥ ξ).withDensity h (ContinuousLinearMap.lsmul ℝ ℝ) =
      ((ν.withDensityᵥ ξ).withDensity h
        (ContinuousLinearMap.lsmul ℝ ℝ)).variation.withDensityᵥ ξ_h)
    (hξh_norm : ∀ᵐ x ∂((ν.withDensityᵥ ξ).withDensity h
      (ContinuousLinearMap.lsmul ℝ ℝ)).variation, ‖ξ_h x‖ = 1) :
    ((ν.withDensityᵥ ξ).withDensity h (ContinuousLinearMap.lsmul ℝ ℝ)).variation =
        ν.withDensity (fun x ↦ ENNReal.ofReal |h x|) ∧
      ξ_h =ᵐ[((ν.withDensityᵥ ξ).withDensity h
        (ContinuousLinearMap.lsmul ℝ ℝ)).variation]
        fun x ↦ signNonzero (h x) • ξ x := by
  obtain ⟨C, hC⟩ := hh_bdd
  let B : ℝ →L[ℝ] Matrix (Fin 2) (Fin N) ℝ →L[ℝ] Matrix (Fin 2) (Fin N) ℝ :=
    ContinuousLinearMap.lsmul ℝ ℝ
  let μ₀ : VectorMeasure Ω (Matrix (Fin 2) (Fin N) ℝ) := ν.withDensityᵥ ξ
  let μ_h := μ₀.withDensity h B
  have hμ₀_var : μ₀.variation = ν := by
    change (ν.withDensityᵥ ξ).variation = ν
    rw [Measure.variation_withDensityᵥ hξ_int]
    have hdens : (fun x ↦ ‖ξ x‖ₑ) =ᵐ[ν] 1 := by
      filter_upwards [hξ_norm] with x hx
      simp [← ofReal_norm, hx]
    rw [withDensity_congr_ae hdens, withDensity_one]
  have hh_int : Integrable h μ₀.variation := by
    rw [hμ₀_var]
    exact Integrable.of_bound hh_meas C
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  have hhξ_int : Integrable (fun x ↦ h x • ξ x) ν := by
    refine (hξ_int.norm.const_mul C).mono' (hh_meas.smul hξ_int.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg (ξ x))
  have hμh_eq : μ_h = ν.withDensityᵥ (fun x ↦ h x • ξ x) := by
    refine VectorMeasure.ext fun s hs ↦ ?_
    rw [VectorMeasure.withDensity_apply hh_int, withDensityᵥ_apply hhξ_int hs,
      VectorMeasure.restrict_withDensityᵥ hξ_int hs,
      VectorMeasure.integral_withDensityᵥ B hξ_int.restrict]
    · simp only [B, ContinuousLinearMap.lsmul_apply]
    · have : IsFiniteMeasure ((ν.restrict s).withDensity fun x ↦ ‖ξ x‖ₑ) :=
        isFiniteMeasure_withDensity hξ_int.restrict.2.ne
      rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ hξ_int.restrict]
      exact Integrable.of_bound
        (hh_meas.mono_ac ((withDensity_absolutelyContinuous _ _).trans
          Measure.restrict_le_self.absolutelyContinuous))
        C (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  have hvar_eq : μ_h.variation = ν.withDensity (fun x ↦ ENNReal.ofReal |h x|) := by
    rw [hμh_eq, Measure.variation_withDensityᵥ hhξ_int]
    refine withDensity_congr_ae ?_
    filter_upwards [hξ_norm] with x hx
    rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, ← ofReal_norm, hx, ENNReal.ofReal_one, mul_one]
  refine ⟨hvar_eq, ?_⟩
  let σ : Ω → Matrix (Fin 2) (Fin N) ℝ := fun x ↦ signNonzero (h x) • ξ x
  have hac : μ_h.variation ≪ ν :=
    hvar_eq ▸ withDensity_absolutelyContinuous _ _
  have hσ_meas : AEStronglyMeasurable σ μ_h.variation :=
    ((aestronglyMeasurable_signNonzero_comp hh_meas).smul hξ_int.aestronglyMeasurable).mono_ac hac
  have hσ_norm : ∀ᵐ x ∂μ_h.variation, ‖σ x‖ ≤ 1 := by
    filter_upwards [hac.ae_le hξ_norm] with x hx
    rw [norm_smul, Real.norm_eq_abs, abs_signNonzero, one_mul, hx]
  have hσ_int : Integrable σ μ_h.variation := Integrable.of_bound hσ_meas 1 hσ_norm
  have hξh_decomp : ξ_h = fun x : Ω ↦ ∑ i : Fin 2, ∑ j : Fin N,
      ξ_h x i j • Matrix.single i j (1 : ℝ) := by
    ext x a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [hb']
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ ↦ ?_
      simp [ha']
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  have hξh_aem : AEStronglyMeasurable ξ_h μ_h.variation := by
    rw [hξh_decomp]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    exact hξh_meas.eval_matrix.aestronglyMeasurable.smul_const (Matrix.single i j 1)
  have hξh_int : Integrable ξ_h μ_h.variation :=
    Integrable.of_bound hξh_aem 1 (hξh_norm.mono fun x hx ↦ hx.le)
  have hσ_int' : Integrable σ (ν.withDensity fun x ↦ ENNReal.ofReal |h x|) :=
    hvar_eq ▸ hσ_int
  have hvar_nnnorm : ν.withDensity (fun x ↦ ENNReal.ofReal |h x|) =
      ν.withDensity (fun x ↦ (‖h x‖₊ : ℝ≥0∞)) :=
    withDensity_congr_ae (ae_of_all _ fun x ↦
      (ofReal_norm (h x)).trans (eNorm_eq_nnNorm (h x)))
  have hμh_eq_σ : μ_h = μ_h.variation.withDensityᵥ σ := by
    rw [hvar_eq]
    refine VectorMeasure.ext fun s hs ↦ ?_
    rw [hμh_eq, withDensityᵥ_apply hhξ_int hs, withDensityᵥ_apply hσ_int' hs, hvar_nnnorm,
      setIntegral_withDensity_eq_setIntegral_smul₀
        (hh_meas.aemeasurable.nnNorm.mono_ac Measure.restrict_le_self.absolutelyContinuous)
        σ hs]
    refine setIntegral_congr_fun hs fun x _ ↦ ?_
    simp only [σ, NNReal.smul_def, coe_nnNorm, Real.norm_eq_abs, smul_smul,
      abs_mul_signNonzero]
  have hdens_eq : μ_h.variation.withDensityᵥ ξ_h = μ_h.variation.withDensityᵥ σ :=
    hμh.symm.trans hμh_eq_σ
  exact (Integrable.withDensityᵥ_eq_iff hξh_int hσ_int).1 hdens_eq

/-- Under a nonnegative bounded measurable weight `h`, integrating a function `F` against the polar
density of `μ.withDensity h lsmul` equals integrating `h * (F ∘ ξ)` against `μ.variation`. -/
theorem integral_polar_withDensity_nonneg {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : VectorMeasure Ω (Matrix (Fin 2) (Fin N) ℝ))
    {ξ : Ω → Matrix (Fin 2) (Fin N) ℝ}
    (hξ_int : Integrable ξ μ.variation)
    (hμ : μ = μ.variation.withDensityᵥ ξ)
    (hξ_norm : ∀ᵐ x ∂μ.variation, ‖ξ x‖ = 1)
    {h : Ω → ℝ} (hh_meas : AEStronglyMeasurable h μ.variation)
    (hh_bdd : ∃ C, ∀ x, |h x| ≤ C)
    (hh_nonneg : ∀ x, 0 ≤ h x)
    (F : Matrix (Fin 2) (Fin N) ℝ → ℝ)
    {ξ_h : Ω → Matrix (Fin 2) (Fin N) ℝ}
    (hξh_meas : Measurable ξ_h)
    (hμh : μ.withDensity h (ContinuousLinearMap.lsmul ℝ ℝ) =
      (μ.withDensity h (ContinuousLinearMap.lsmul ℝ ℝ)).variation.withDensityᵥ ξ_h)
    (hξh_norm : ∀ᵐ x ∂(μ.withDensity h
      (ContinuousLinearMap.lsmul ℝ ℝ)).variation, ‖ξ_h x‖ = 1) :
    ∫ x, F (ξ_h x) ∂(μ.withDensity h (ContinuousLinearMap.lsmul ℝ ℝ)).variation =
      ∫ x, h x * F (ξ x) ∂μ.variation := by
  have hμ_with := withDensity_lsmul_eq_of_withDensityᵥ μ.variation μ ξ hμ h
  rw [hμ_with] at hμh hξh_norm ⊢
  obtain ⟨hvar_eq, hae_eq⟩ := ae_polar_withDensity_of_withDensityᵥ μ.variation hξ_int hξ_norm
    hh_meas hh_bdd hξh_meas hμh hξh_norm
  have hcongr : ∫ x, F (ξ_h x) ∂((μ.variation.withDensityᵥ ξ).withDensity h
      (ContinuousLinearMap.lsmul ℝ ℝ)).variation =
      ∫ x, F (ξ x) ∂((μ.variation.withDensityᵥ ξ).withDensity h
        (ContinuousLinearMap.lsmul ℝ ℝ)).variation := by
    refine integral_congr_ae ?_
    filter_upwards [hae_eq] with x hx
    simp only [hx, signNonzero, hh_nonneg x, ↓reduceIte, one_smul]
  have hvar_enorm : μ.variation.withDensity (fun x ↦ ENNReal.ofReal |h x|) =
      μ.variation.withDensity (fun x ↦ ‖h x‖ₑ) :=
    withDensity_congr_ae (ae_of_all _ fun x ↦ (Real.eNorm_eq_ofReal_abs (h x)).symm)
  rw [hcongr, hvar_eq, hvar_enorm, integral_withDensity_eq_integral_toReal_smul₀
    hh_meas.aemeasurable.eNorm (ae_of_all _ fun _ ↦ eNorm_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [toReal_eNorm, Real.norm_of_nonneg (hh_nonneg x), smul_eq_mul]

/-- Under an arbitrary bounded measurable weight `h`, if `F` is even (`F (-p) = F p`), integrating
`F` against the polar density of `μ.withDensity h lsmul` equals integrating `|h| * (F ∘ ξ)` against
`μ.variation`. -/
theorem integral_polar_withDensity_even {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : VectorMeasure Ω (Matrix (Fin 2) (Fin N) ℝ))
    {ξ : Ω → Matrix (Fin 2) (Fin N) ℝ}
    (hξ_int : Integrable ξ μ.variation)
    (hμ : μ = μ.variation.withDensityᵥ ξ)
    (hξ_norm : ∀ᵐ x ∂μ.variation, ‖ξ x‖ = 1)
    {h : Ω → ℝ} (hh_meas : AEStronglyMeasurable h μ.variation)
    (hh_bdd : ∃ C, ∀ x, |h x| ≤ C)
    {F : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    (hF_even : ∀ p, F (-p) = F p)
    {ξ_h : Ω → Matrix (Fin 2) (Fin N) ℝ}
    (hξh_meas : Measurable ξ_h)
    (hμh : μ.withDensity h (ContinuousLinearMap.lsmul ℝ ℝ) =
      (μ.withDensity h (ContinuousLinearMap.lsmul ℝ ℝ)).variation.withDensityᵥ ξ_h)
    (hξh_norm : ∀ᵐ x ∂(μ.withDensity h
      (ContinuousLinearMap.lsmul ℝ ℝ)).variation, ‖ξ_h x‖ = 1) :
    ∫ x, F (ξ_h x) ∂(μ.withDensity h (ContinuousLinearMap.lsmul ℝ ℝ)).variation =
      ∫ x, |h x| * F (ξ x) ∂μ.variation := by
  have hμ_with := withDensity_lsmul_eq_of_withDensityᵥ μ.variation μ ξ hμ h
  rw [hμ_with] at hμh hξh_norm ⊢
  obtain ⟨hvar_eq, hae_eq⟩ := ae_polar_withDensity_of_withDensityᵥ μ.variation hξ_int hξ_norm
    hh_meas hh_bdd hξh_meas hμh hξh_norm
  have hcongr : ∫ x, F (ξ_h x) ∂((μ.variation.withDensityᵥ ξ).withDensity h
      (ContinuousLinearMap.lsmul ℝ ℝ)).variation =
      ∫ x, F (ξ x) ∂((μ.variation.withDensityᵥ ξ).withDensity h
        (ContinuousLinearMap.lsmul ℝ ℝ)).variation := by
    refine integral_congr_ae ?_
    filter_upwards [hae_eq] with x hx
    rw [hx, signNonzero_smul_eq]
    split_ifs
    · rfl
    · exact hF_even (ξ x)
  have hvar_enorm : μ.variation.withDensity (fun x ↦ ENNReal.ofReal |h x|) =
      μ.variation.withDensity (fun x ↦ ‖h x‖ₑ) :=
    withDensity_congr_ae (ae_of_all _ fun x ↦ (Real.eNorm_eq_ofReal_abs (h x)).symm)
  rw [hcongr, hvar_eq, hvar_enorm, integral_withDensity_eq_integral_toReal_smul₀
    hh_meas.aemeasurable.eNorm (ae_of_all _ fun _ ↦ eNorm_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [toReal_eNorm, Real.norm_eq_abs, smul_eq_mul]

end PolarWeightedIntegral

/-! ### 3. Scaled Radial Smooth Cutoffs on `ℝ²` -/

section RadialCutoff

private def baseBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨1, 3 / 2, zero_lt_one, by norm_num⟩

/-- Scaled radial smooth cutoff function on `ℝ²`, equal to `1` on `B_R(0)`, taking values in
`[0, 1]`, and compactly supported inside `B_{2R}(0)` for `R > 0`. -/
def radialCutoff (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  baseBump (R⁻¹ • x)

@[simp]
theorem radialCutoff_nonneg (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ radialCutoff R x :=
  baseBump.nonneg

@[simp]
theorem radialCutoff_le_one (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    radialCutoff R x ≤ 1 :=
  baseBump.le_one

theorem contDiff_radialCutoff (R : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radialCutoff R) :=
  (baseBump.contDiff (n := ⊤)).comp (contDiff_id.const_smul R⁻¹)

theorem radialCutoff_eq_one_of_mem_ball {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) :
    radialCutoff R x = 1 := by
  refine baseBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
  rw [Metric.mem_ball, dist_zero_right] at hx
  change R⁻¹ * ‖x‖ ≤ 1
  exact ((inv_mul_lt_one₀ hR).2 hx).le

theorem tsupport_radialCutoff_subset_closedBall {R : ℝ} (hR : 0 < R) :
    tsupport (radialCutoff R) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((3 / 2 : ℝ) * R) := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  have hscaled : R⁻¹ • x ∉ tsupport (baseBump : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    rw [baseBump.tsupport_eq, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hR.le), not_le]
    change (3 / 2 : ℝ) < R⁻¹ * ‖x‖
    rwa [lt_inv_mul_iff₀ hR, mul_comm]
  change (baseBump : EuclideanSpace ℝ (Fin 2) → ℝ) (R⁻¹ • x) ≠ 0 at hx
  exact hx (image_eq_zero_of_notMem_tsupport hscaled)

theorem tsupport_radialCutoff_subset {R : ℝ} (hR : 0 < R) :
    tsupport (radialCutoff R) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) :=
  (tsupport_radialCutoff_subset_closedBall hR).trans
    (Metric.closedBall_subset_ball (by linarith))

theorem hasCompactSupport_radialCutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (radialCutoff R) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((3 / 2 : ℝ) * R))
    (subset_closure.trans (tsupport_radialCutoff_subset_closedBall hR))

theorem fderiv_radialCutoff_eq_zero_of_mem_ball {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) :
    fderiv ℝ (radialCutoff R) x = 0 := by
  have heq : radialCutoff R =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy ↦
      radialCutoff_eq_one_of_mem_ball hR hy
  simp [heq.fderiv_eq]

private lemma exists_bound_fderiv_baseBump :
    ∃ C_grad : ℝ, 0 ≤ C_grad ∧
      ∀ y : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (baseBump : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ ≤
        C_grad := by
  have hcont : ContinuousOn
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ‖fderiv ℝ (baseBump : EuclideanSpace ℝ (Fin 2) → ℝ) y‖)
      (Metric.closedBall 0 (3 / 2)) :=
    ((baseBump.contDiff (n := ⊤)).continuous_fderiv (by simp)).norm.continuousOn
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2)).exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right C 0, fun y ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2)
  · have hnorm := hC y hy
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hnorm
    exact hnorm.trans (le_max_left C 0)
  · have heq : (baseBump : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2))ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl
      refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) fun z hz ↦ ?_
      refine image_eq_zero_of_notMem_tsupport ?_
      rwa [baseBump.tsupport_eq]
    simp [heq.fderiv_eq]

private lemma norm_fderiv_radialCutoff_le_of_baseBound {C_grad : ℝ}
    (hC : ∀ y : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (baseBump : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ ≤
      C_grad)
    {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (radialCutoff R) x‖ ≤ C_grad / R := by
  have hcomp : fderiv ℝ (radialCutoff R) x =
      (fderiv ℝ (baseBump : EuclideanSpace ℝ (Fin 2) → ℝ) (R⁻¹ • x)).comp
        (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
    have hdiff1 : DifferentiableAt ℝ (baseBump : EuclideanSpace ℝ (Fin 2) → ℝ) (R⁻¹ • x) :=
      (baseBump.contDiff (n := ⊤)).differentiable (by simp) (R⁻¹ • x)
    have hdiff2 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ R⁻¹ • z) x :=
      differentiableAt_id.const_smul R⁻¹
    have hfd2 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ R⁻¹ • z) x =
        R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ((hasFDerivAt_id x).const_smul R⁻¹).fderiv
    have hfun : radialCutoff R =
        (baseBump : EuclideanSpace ℝ (Fin 2) → ℝ) ∘
          fun z : EuclideanSpace ℝ (Fin 2) ↦ R⁻¹ • z := rfl
    rw [hfun, fderiv_comp x hdiff1 hdiff2, hfd2]
  rw [hcomp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hid : ‖R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ R⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hR.le) ContinuousLinearMap.norm_id_le
  rw [div_eq_mul_inv]
  exact mul_le_mul (hC (R⁻¹ • x)) hid (norm_nonneg _)
    ((norm_nonneg _).trans (hC (R⁻¹ • x)))

/-- There exist universal constants `C_grad ≥ 0` and `C_energy ≥ 0` independent of `R > 0`
such that `radialCutoff R` satisfies the smooth cutoff, gradient, and Dirichlet-energy estimates
on `ℝ²`. -/
theorem exists_radialCutoff_bounds :
    ∃ C_grad ≥ 0, ∃ C_energy ≥ 0, ∀ R : ℝ, 0 < R →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radialCutoff R) ∧
      HasCompactSupport (radialCutoff R) ∧
      tsupport (radialCutoff R) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) ∧
      (∀ x, 0 ≤ radialCutoff R x ∧ radialCutoff R x ≤ 1) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, radialCutoff R x = 1) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, fderiv ℝ (radialCutoff R) x = 0) ∧
      (∀ x, ‖fderiv ℝ (radialCutoff R) x‖ ≤ C_grad / R) ∧
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) \
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        ‖fderiv ℝ (radialCutoff R) x‖ ^ 2 ≤ C_energy := by
  obtain ⟨C_grad, hC_nonneg, hC_bound⟩ := exists_bound_fderiv_baseBump
  let V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hV₁ : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let C_energy : ℝ := 4 * V₁ * C_grad ^ 2
  have hE_nonneg : 0 ≤ C_energy := by positivity
  refine ⟨C_grad, hC_nonneg, C_energy, hE_nonneg, fun R hR ↦ ?_⟩
  refine ⟨contDiff_radialCutoff R, hasCompactSupport_radialCutoff hR,
    tsupport_radialCutoff_subset hR,
    fun x ↦ ⟨radialCutoff_nonneg R x, radialCutoff_le_one R x⟩,
    fun x hx ↦ radialCutoff_eq_one_of_mem_ball hR hx,
    fun x hx ↦ fderiv_radialCutoff_eq_zero_of_mem_ball hR hx,
    fun x ↦ norm_fderiv_radialCutoff_le_of_baseBound hC_bound hR x, ?_⟩
  let S := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) \
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
  have hS_meas : MeasurableSet S :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hS_fin : volume S < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
  have hS_fin_inst : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS_fin⟩
  have hpt : ∀ x, ‖fderiv ℝ (radialCutoff R) x‖ ^ 2 ≤ (C_grad / R) ^ 2 := fun x ↦ by
    gcongr
    exact norm_fderiv_radialCutoff_le_of_baseBound hC_bound hR x
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (C_grad / R) ^ 2) S volume :=
    integrable_const ((C_grad / R) ^ 2)
  have hint_lhs : IntegrableOn (fun x ↦ ‖fderiv ℝ (radialCutoff R) x‖ ^ 2) S volume := by
    have hcont_fd : Continuous (fun x ↦ ‖fderiv ℝ (radialCutoff R) x‖ ^ 2) :=
      ((contDiff_radialCutoff R).continuous_fderiv
        (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).norm.pow 2
    refine Integrable.of_bound hcont_fd.aestronglyMeasurable ((C_grad / R) ^ 2)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x
  have hle_int : ∫ x in S, ‖fderiv ℝ (radialCutoff R) x‖ ^ 2 ≤
      ∫ _ in S, (C_grad / R) ^ 2 :=
    setIntegral_mono_on hint_lhs hint_const hS_meas fun x _ ↦ hpt x
  rw [setIntegral_const, smul_eq_mul] at hle_int
  have hvol_S : volume.real S ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)) :=
    ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.sdiff_subset)
  have hvol_ball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)) =
      4 * R ^ 2 * V₁ := by
    rw [measureReal_def, Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin 2)) (by positivity),
      finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    change (2 * R) ^ 2 * V₁ = 4 * R ^ 2 * V₁
    ring
  calc ∫ x in S, ‖fderiv ℝ (radialCutoff R) x‖ ^ 2
      ≤ volume.real S * (C_grad / R) ^ 2 := hle_int
    _ ≤ (4 * R ^ 2 * V₁) * (C_grad / R) ^ 2 := by
        rw [← hvol_ball]
        exact mul_le_mul_of_nonneg_right hvol_S (sq_nonneg _)
    _ = C_energy := by
        have hR0 : R ≠ 0 := hR.ne'
        simp only [C_energy]
        field_simp [hR0]

end RadialCutoff

/-! ### 4. Distributional Constancy on `ℝ²` -/

section Constancy

/-- If a locally integrable function `w : ℝ² → ℝᴺ` has vanishing coordinate distributional
derivatives against smooth compactly supported test functions on every open ball `B_R(0)`,
then `w` is almost everywhere equal to a constant vector `c : ℝᴺ`. -/
theorem exists_ae_eq_const_of_forall_testFunction_integral_eq_zero {N : ℕ}
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hw : LocallyIntegrable w volume)
    (hderiv : ∀ (R : ℝ), 0 < R →
      ∀ (φ : 𝓓(⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Metric.isOpen_ball⟩, ℝ))
        (k : Fin N) (j : Fin 2),
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          w x k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1) = 0) :
    ∃ c : EuclideanSpace ℝ (Fin N), w =ᵐ[volume] fun _ ↦ c := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hcoord : ∀ k : Fin N, ∃ c_k : ℝ, (fun x ↦ w x k) =ᵐ[volume] fun _ ↦ c_k := by
    intro k
    let proj_k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
      innerSL ℝ (EuclideanSpace.single k (1 : ℝ))
    have hproj_k : ∀ v : EuclideanSpace ℝ (Fin N), proj_k v = v k := fun v ↦ by
      simp [proj_k, EuclideanSpace.inner_single_left]
    have hwk_loc : LocallyIntegrable (fun x ↦ w x k) volume := by
      refine locallyIntegrable_iff.2 fun K hK ↦ ?_
      have hint := proj_k.integrable_comp (hw.integrableOn_isCompact hK)
      exact hint.congr (ae_of_all _ fun x ↦ hproj_k (w x))
    let T : 𝓓'((⊤ : Opens E₂), ℝ) :=
      Distribution.ofFun (⊤ : Opens E₂) (fun x ↦ w x k) volume ⊤
    have hT_zero : ∀ v : E₂, ∂_{v} T = 0 := by
      intro v
      ext ψ
      rw [Distribution.lineDerivOp_apply_apply,
        Distribution.ofFun_apply (hwk_loc.locallyIntegrableOn _), zero_apply]
      obtain ⟨R₀, hR₀⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_ball (0 : E₂)
      let R : ℝ := max R₀ 1
      have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
      have htsupp : tsupport (ψ : E₂ → ℝ) ⊆ Metric.ball (0 : E₂) R :=
        hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
      let B_R : Opens E₂ := ⟨Metric.ball (0 : E₂) R, Metric.isOpen_ball⟩
      let φ : 𝓓(B_R, ℝ) := ⟨(ψ : E₂ → ℝ), ψ.contDiff, ψ.hasCompactSupport, htsupp⟩
      have hv : v = ∑ j : Fin 2, v j • EuclideanSpace.single j (1 : ℝ) := by
        simpa [b] using (b.sum_repr v).symm
      have hld_sum : ∀ x : E₂,
          lineDeriv ℝ (⇑ψ) x v =
            ∑ j : Fin 2, v j * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1) := by
        intro x
        have hdiff : DifferentiableAt ℝ (⇑ψ) x :=
          ψ.contDiff.differentiable (by simp) x
        conv_lhs => rw [hv]
        rw [hdiff.lineDeriv_eq_fderiv, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul, ← hdiff.lineDeriv_eq_fderiv]
        rfl
      have hint_j : ∀ j : Fin 2,
          Integrable (fun x : E₂ ↦ w x k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1))
            volume := by
        intro j
        have hsupp : Function.support
            (fun x : E₂ ↦ w x k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1)) ⊆
            tsupport (φ : E₂ → ℝ) := by
          intro x hx
          by_contra hnot
          have hzero : lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1) = 0 := by
            have hev : (⇑φ : E₂ → ℝ) =ᶠ[𝓝 x] 0 :=
              Filter.eventuallyEq_of_mem
                ((isClosed_tsupport (f := (φ : E₂ → ℝ))).isOpen_compl.mem_nhds hnot)
                fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
            rw [hev.lineDeriv_eq]
            simp
          exact hx (by simp [hzero])
        refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
        have hint_on : IntegrableOn (fun x ↦ w x k) (tsupport (φ : E₂ → ℝ)) volume :=
          hwk_loc.integrableOn_isCompact φ.hasCompactSupport.isCompact
        have hcont_ld :
            Continuous (fun x : E₂ ↦ lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1)) := by
          have hfd := (φ.contDiff.continuous_fderiv (by simp)).clm_apply
            (continuous_const : Continuous fun _ : E₂ ↦ EuclideanSpace.single j (1 : ℝ))
          refine hfd.congr fun x ↦ ?_
          exact (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv.symm
        obtain ⟨M, hM⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
          hcont_ld.continuousOn
        refine (hint_on.bdd_mul hcont_ld.aestronglyMeasurable
          (ae_restrict_of_forall_mem (isClosed_tsupport (f := (φ : E₂ → ℝ))).measurableSet
            fun x hx ↦ hM x hx)).congr (ae_of_all _ fun x ↦ mul_comm _ _)
      have hpair : ∫ x : E₂, (∂_{v} ψ) x * w x k = 0 := by
        have hpt : (fun x : E₂ ↦ (∂_{v} ψ) x * w x k) =
            fun x : E₂ ↦ ∑ j : Fin 2,
              v j * (w x k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1)) := by
          ext x
          rw [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
            TestFunction.lineDerivCLM_apply_of_le le_top, hld_sum x, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hpt, integral_finsetSum Finset.univ fun j _ ↦ (hint_j j).const_mul (v j)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [integral_const_mul]
        have hset : ∫ x : E₂, w x k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1) =
            ∫ x in Metric.ball (0 : E₂) R,
              w x k * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1) := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
          have hnot : x ∉ tsupport (φ : E₂ → ℝ) := fun hm ↦ hx (htsupp hm)
          have hev : (⇑φ : E₂ → ℝ) =ᶠ[𝓝 x] 0 :=
            Filter.eventuallyEq_of_mem
              ((isClosed_tsupport (f := (φ : E₂ → ℝ))).isOpen_compl.mem_nhds hnot)
              fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
          rw [hev.lineDeriv_eq]
          simp
        rw [hset, hderiv R hR φ k j, mul_zero]
      have hneg_pt : (fun x : E₂ ↦ (-∂_{v} ψ) x • w x k) =
          fun x : E₂ ↦ -((∂_{v} ψ) x * w x k) := by
        ext x
        rw [FunLike.coe_neg, Pi.neg_apply, neg_smul, smul_eq_mul]
      rw [hneg_pt, integral_neg, neg_eq_zero]
      exact hpair
    obtain ⟨c_k, hc_k, -⟩ :=
      T.existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero volume isConnected_univ hT_zero
    refine ⟨c_k, ?_⟩
    have hdiff_loc : LocallyIntegrable (fun x : E₂ ↦ w x k - c_k) volume :=
      hwk_loc.sub (locallyIntegrable_const c_k)
    have hae_sub : ∀ᵐ x ∂volume, w x k - c_k = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun g hg_diff hg_supp ↦ ?_
      let φ : 𝓓((⊤ : Opens E₂), ℝ) := ⟨g, hg_diff, hg_supp, by simp⟩
      have hev := congrArg (fun S : 𝓓'((⊤ : Opens E₂), ℝ) ↦ S φ) hc_k
      rw [Distribution.ofFun_apply (hwk_loc.locallyIntegrableOn _),
        Distribution.ofFun_apply ((locallyIntegrable_const c_k).locallyIntegrableOn _)] at hev
      simp only [smul_eq_mul] at hev
      have hg_int1 : Integrable (fun x : E₂ ↦ g x * w x k) volume := by
        convert TestFunction.integrable_smul φ (hwk_loc.locallyIntegrableOn _) using 1
      have hg_int2 : Integrable (fun x : E₂ ↦ g x * c_k) volume := by
        convert TestFunction.integrable_smul φ ((locallyIntegrable_const c_k).locallyIntegrableOn _)
          using 1
        exact inferInstance
      have hsub_eq : (fun x : E₂ ↦ g x • (w x k - c_k)) =
          fun x : E₂ ↦ g x * w x k - g x * c_k := by
        ext x; rw [smul_eq_mul, mul_sub]
      rw [hsub_eq, integral_sub hg_int1 hg_int2]
      exact sub_eq_zero.2 hev
    filter_upwards [hae_sub] with x hx
    exact sub_eq_zero.mp hx
  choose c_k hc_k using hcoord
  refine ⟨WithLp.toLp 2 c_k, ?_⟩
  have hall : ∀ᵐ x ∂volume, ∀ k : Fin N, w x k = c_k k := ae_all_iff.2 hc_k
  filter_upwards [hall] with x hx
  ext k
  exact hx k

end Constancy

/-! ### 5. Scalar–Vector BV Bridge for `N = 1` -/

section ScalarVectorBVBridge

private noncomputable def finOneEquivReal : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ where
  toFun v := v 0
  invFun r := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  left_inv v := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  continuous_invFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)

private lemma integrableOn_fin_one_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)} :
    IntegrableOn u Ω volume ↔ IntegrableOn (fun x ↦ u x 0) Ω volume := by
  refine ⟨fun hu ↦ ?_, fun hu₀ ↦ ?_⟩
  · exact (finOneEquivReal.toContinuousLinearMap.integrable_comp hu).congr
      (Eventually.of_forall fun _ ↦ rfl)
  · have hu_eq : u = fun x ↦ finOneEquivReal.symm (u x 0) := by
      ext x i
      fin_cases i
      rfl
    rw [hu_eq]
    exact finOneEquivReal.symm.toContinuousLinearMap.integrable_comp hu₀

private lemma norm_matrix_row_eq {v : EuclideanSpace ℝ (Fin 2)} :
    ‖(Matrix.of fun _ (j : Fin 2) ↦ v j : Matrix (Fin 1) (Fin 2) ℝ)‖ = ‖v‖ := by
  rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq, ← Real.sqrt_eq_rpow]
  congr 1
  simp

private lemma norm_matrix_col_eq {v : EuclideanSpace ℝ (Fin 2)} :
    ‖(Matrix.of fun (j : Fin 2) _ ↦ v j : Matrix (Fin 2) (Fin 1) ℝ)‖ = ‖v‖ := by
  rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq, ← Real.sqrt_eq_rpow]
  congr 1
  simp

private noncomputable def rowToVecCLM :
    Matrix (Fin 1) (Fin 2) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ A 0 j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma norm_rowToVecCLM (A : Matrix (Fin 1) (Fin 2) ℝ) :
    ‖rowToVecCLM A‖ = ‖A‖ := by
  rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq, ← Real.sqrt_eq_rpow]
  congr 1
  change ∑ j : Fin 2, ‖A 0 j‖ ^ 2 = ∑ x : Fin 1, ∑ j : Fin 2, ‖A x j‖ ^ (2 : ℝ)
  simp

private lemma norm_innerSL_euclidean_le (n : ℕ) :
    ‖(innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  rw [one_mul, innerSL_apply_apply]
  exact abs_real_inner_le_norm x y

private lemma matrixEntry_withDensityᵥ_eq {α : Type*} [MeasurableSpace α] {N n : ℕ}
    {ν : Measure α} {H : α → Matrix (Fin N) (Fin n) ℝ} (hH : Integrable H ν)
    (k : Fin N) (j : Fin n) :
    (ν.withDensityᵥ H : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)).matrixEntry k j =
      ν.withDensityᵥ (fun x ↦ H x k j) :=
  VectorMeasure.matrixEntry_withDensityᵥ hH k j

private lemma variation_withDensityᵥ_of_eq {α : Type*} [MeasurableSpace α] {N n : ℕ}
    (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ))
    {ν : Measure α} {H : α → Matrix (Fin N) (Fin n) ℝ} (hH : Integrable H ν)
    (hμ : μ = ν.withDensityᵥ H) :
    μ.variation = ν.withDensity (fun x ↦ ‖H x‖ₑ) := by
  obtain rfl := hμ
  exact Measure.variation_withDensityᵥ hH

private lemma integrableOn_coord_mul_lineDeriv_rect {n N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    (hu : IntegrableOn u Ω volume) (φ : 𝓓(Ω, ℝ)) (k : Fin N) (v : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (fun x ↦ u x k * lineDeriv ℝ (⇑φ) x v) Ω volume := by
  have hline : ∀ x, lineDeriv ℝ (⇑φ) x v = fderiv ℝ (⇑φ) x v :=
    fun x ↦ (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
  simp_rw [hline]
  have hcont : Continuous (fun x ↦ fderiv ℝ (⇑φ) x v) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport (fun x ↦ fderiv ℝ (⇑φ) x v) :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v) (zero_apply v)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  have huk : IntegrableOn (fun x ↦ u x k) Ω volume :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin N ↦ ℝ) k).integrable_comp hu
  exact (huk.bdd_mul hcont.aestronglyMeasurable (ae_of_all _ hC)).congr
    (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma totalVariationOn_le_of_hasDistributionalDeriv
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    {Du : VectorMeasure Ω (Matrix (Fin 1) (Fin 2) ℝ)}
    (hDu : HasDistributionalDeriv Ω u Du) :
    TauCeti.totalVariationOn volume Ω (fun x ↦ u x 0) ≤ Du.variation Set.univ := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  obtain ⟨hu_int, htest⟩ := hasDistributionalDeriv_iff_testFunction.1 hDu
  refine TauCeti.totalVariationOn_le_iff.2 fun φ hφ ↦ ?_
  let φj : Fin 2 → 𝓓(Ω, ℝ) := fun j ↦
    TestFunction.postcompCLM (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) φ
  have hφj_apply : ∀ j x, φj j x = φ x j := fun j x ↦ by
    simp [φj, EuclideanSpace.inner_single_left]
  have hdiv_eq : ∀ x, TestFunction.divergenceCLM φ x =
      ∑ j : Fin 2, lineDeriv ℝ (⇑(φj j)) x (EuclideanSpace.single j 1) := by
    intro x
    rw [TestFunction.divergenceCLM_apply_eq_sum b.toBasis φ x]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbj : b.toBasis j = EuclideanSpace.single j (1 : ℝ) :=
      EuclideanSpace.basisFun_apply (Fin 2) ℝ j
    rw [hbj]
    congr 1
    ext y
    exact (hφj_apply j y).symm
  have hint_j : ∀ j : Fin 2,
      Integrable (fun x : E₂ ↦ u x 0 * lineDeriv ℝ (⇑(φj j)) x (EuclideanSpace.single j 1))
        volume := by
    intro j
    have hsupp : Function.support
        (fun x : E₂ ↦ u x 0 * lineDeriv ℝ (⇑(φj j)) x (EuclideanSpace.single j 1)) ⊆ Ω := by
      intro x hx
      by_contra hnot
      have hzero : lineDeriv ℝ (⇑(φj j)) x (EuclideanSpace.single j 1) = 0 :=
        TauCeti.lineDeriv_of_notMem_tsupport (v := EuclideanSpace.single j 1) fun hm ↦
          hnot ((φj j).tsupport_subset hm)
      exact hx (by simp [hzero])
    exact (integrableOn_iff_integrable_of_support_subset hsupp).1
      (integrableOn_coord_mul_lineDeriv_rect hu_int (φj j) 0 (EuclideanSpace.single j 1))
  have hint_pair : ∫ x : E₂, TestFunction.divergenceCLM φ x * u x 0 =
      - ∑ j : Fin 2,
          ∫ᵛ x : Ω, φj j x ∂[ContinuousLinearMap.mul ℝ ℝ; Du.matrixEntry 0 j] := by
    have hpt : (fun x : E₂ ↦ TestFunction.divergenceCLM φ x * u x 0) =
        fun x : E₂ ↦ ∑ j : Fin 2, u x 0 * lineDeriv ℝ (⇑(φj j)) x (EuclideanSpace.single j 1) := by
      ext x
      rw [hdiv_eq x, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hpt, integral_finsetSum Finset.univ fun j _ ↦ hint_j j, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hset : ∫ x : E₂, u x 0 * lineDeriv ℝ (⇑(φj j)) x (EuclideanSpace.single j 1) =
        ∫ x in Ω, u x 0 * lineDeriv ℝ (⇑(φj j)) x (EuclideanSpace.single j 1) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
      have hzero : lineDeriv ℝ (⇑(φj j)) x (EuclideanSpace.single j 1) = 0 :=
        TauCeti.lineDeriv_of_notMem_tsupport (v := EuclideanSpace.single j 1) fun hm ↦
          hx ((φj j).tsupport_subset hm)
      simp [hzero]
    rw [hset]
    exact htest (φj j) 0 j
  let DuVec : VectorMeasure Ω E₂ := VectorMeasure.mapRangeL rowToVecCLM Du
  have hDuVec_var : DuVec.variation ≤ Du.variation := by
    refine VectorMeasure.variation_le_of_forall_eNorm_le fun s _ ↦ ?_
    have henorm : ‖DuVec s‖ₑ = ‖Du s‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact congrArg ENNReal.ofReal (norm_rowToVecCLM (Du s))
    rw [henorm]
    exact VectorMeasure.eNorm_measure_le_variation Du s
  have hDuVec_fin : IsFiniteMeasure DuVec.variation :=
    isFiniteMeasure_of_le Du.variation hDuVec_var
  have hsum_eq : ∑ j : Fin 2,
      ∫ᵛ x : Ω, φj j x ∂[ContinuousLinearMap.mul ℝ ℝ; Du.matrixEntry 0 j] =
      ∫ᵛ x : Ω, φ x.1 ∂[innerSL ℝ; DuVec] := by
    have hφ_decomp : ∀ x : Ω, φ x.1 =
        ∑ j : Fin 2, φj j x.1 • EuclideanSpace.single j (1 : ℝ) := by
      intro x
      ext i
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        hφj_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j' _ hj'
        simp [hj'.symm]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    have hbdd_j : ∀ j : Fin 2, DuVec.Integrable (fun x : Ω ↦ φj j x.1) := by
      intro j
      have hmeas_j : AEStronglyMeasurable (fun x : Ω ↦ φj j x.1) DuVec.variation :=
        ((φj j).continuous.measurable.comp measurable_subtype_coe).aestronglyMeasurable
      exact Integrable.of_bound hmeas_j 1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, hφj_apply]
        exact (PiLp.norm_apply_le (φ x.1) j).trans (hφ x.1))
    have hint_term : ∀ j : Fin 2,
        DuVec.Integrable (fun x : Ω ↦ φj j x.1 • EuclideanSpace.single j (1 : ℝ)) := fun j ↦
      (hbdd_j j).smul_const (EuclideanSpace.single j 1)
    simp_rw [hφ_decomp]
    rw [VectorMeasure.integral_finsetSum Finset.univ fun j _ ↦ hint_term j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let L : ℝ →L[ℝ] E₂ := ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single j (1 : ℝ))
    let P : E₂ →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single j (1 : ℝ))
    have hcompat : ∀ (r : ℝ) (v : E₂),
        (ContinuousLinearMap.id ℝ ℝ) ((innerSL ℝ : E₂ →L[ℝ] E₂ →L[ℝ] ℝ) (L r) v) =
          (ContinuousLinearMap.mul ℝ ℝ) r (P v) := by
      intro r v
      simp [L, P]
    have hnat := VectorMeasure.map_integral_comp_eq_integral_mapRangeL DuVec (hbdd_j j) L P
      (ContinuousLinearMap.id ℝ ℝ) hcompat
    simp only [ContinuousLinearMap.id_apply, L, ContinuousLinearMap.toSpanSingleton_apply] at hnat
    have hmap_eq : VectorMeasure.mapRangeL P DuVec = Du.matrixEntry 0 j := by
      ext s
      have h1 : (VectorMeasure.mapRangeL P DuVec) s =
          ⟪EuclideanSpace.single j (1 : ℝ), rowToVecCLM (Du s)⟫_ℝ := rfl
      have h2 : rowToVecCLM (Du s) = WithLp.toLp 2 (fun i : Fin 2 ↦ Du s 0 i) := rfl
      rw [h1, h2, EuclideanSpace.inner_single_left]
      simp
    rw [hnat, hmap_eq]
  rw [hint_pair, hsum_eq]
  have hvm := VectorMeasure.norm_integral_le_of_norm_le_const (μ := DuVec)
    (B := (innerSL ℝ : E₂ →L[ℝ] E₂ →L[ℝ] ℝ)) (Eventually.of_forall fun x ↦ hφ x.1)
  have hle_real : - ∫ᵛ x : Ω, φ x.1 ∂[innerSL ℝ; DuVec] ≤ Du.variation.real Set.univ := by
    refine (neg_le_abs _).trans ?_
    rw [← Real.norm_eq_abs]
    have hvar_real : DuVec.variation.real Set.univ ≤ Du.variation.real Set.univ :=
      ENNReal.toReal_mono (measure_ne_top Du.variation Set.univ) (hDuVec_var Set.univ)
    calc ‖∫ᵛ x : Ω, φ x.1 ∂[innerSL ℝ; DuVec]‖
        ≤ 1 * ‖(innerSL ℝ : E₂ →L[ℝ] E₂ →L[ℝ] ℝ)‖ * DuVec.variation.real Set.univ := hvm
      _ ≤ 1 * 1 * Du.variation.real Set.univ := by
          gcongr
          exact norm_innerSL_euclidean_le 2
      _ = Du.variation.real Set.univ := by ring
  refine (ENNReal.ofReal_le_ofReal hle_real).trans ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top Du.variation Set.univ)]

private def polarRowMat (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) : Ω → Matrix (Fin 1) (Fin 2) ℝ :=
  fun x ↦ Matrix.of fun _ j ↦ TauCeti.polarDensity volume Ω u₀ x j

private def polarColMat (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ) : Ω → Matrix (Fin 2) (Fin 1) ℝ :=
  fun x ↦ Matrix.of fun j _ ↦ TauCeti.polarDensity volume Ω u₀ x j

private lemma locallyFinite_totalVariationOn_of_memBV {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hu₀ : TauCeti.MemBV volume Ω u₀) :
    ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens (EuclideanSpace ℝ (Fin 2)),
        K ⊆ (U : Set (EuclideanSpace ℝ (Fin 2))) ∧
        TauCeti.totalVariationOn volume U u₀ ≠ ⊤ :=
  fun _ _ hK ↦ ⟨Ω, hK, hu₀.totalVariationOn_lt_top.ne⟩

private lemma isFiniteMeasure_variationMeasure_of_memBV
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hu₀ : TauCeti.MemBV volume Ω u₀) :
    IsFiniteMeasure (TauCeti.variationMeasure volume Ω u₀) := ⟨by
  rw [TauCeti.variationMeasure_univ hu₀.integrableOn.locallyIntegrableOn
    (locallyFinite_totalVariationOn_of_memBV hu₀)]
  exact hu₀.totalVariationOn_lt_top⟩

private lemma ae_norm_polarDensity_of_memBV
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hu₀ : TauCeti.MemBV volume Ω u₀) :
    ∀ᵐ x ∂TauCeti.variationMeasure volume Ω u₀,
      ‖TauCeti.polarDensity volume Ω u₀ x‖ = 1 :=
  TauCeti.ae_norm_polarDensity_eq_one hu₀.integrableOn.locallyIntegrableOn
    (locallyFinite_totalVariationOn_of_memBV hu₀)

private lemma integrable_polarDensity_coord
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hu₀ : TauCeti.MemBV volume Ω u₀) (j : Fin 2) :
    Integrable (fun x : Ω ↦ TauCeti.polarDensity volume Ω u₀ x j)
      (TauCeti.variationMeasure volume Ω u₀) := by
  have hfin := isFiniteMeasure_variationMeasure_of_memBV hu₀
  have hmeas : AEStronglyMeasurable (fun x : Ω ↦ TauCeti.polarDensity volume Ω u₀ x j)
      (TauCeti.variationMeasure volume Ω u₀) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).measurable.comp
      TauCeti.measurable_polarDensity).aestronglyMeasurable
  refine Integrable.of_bound hmeas 1 ?_
  filter_upwards [ae_norm_polarDensity_of_memBV hu₀] with x hx
  rw [Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (TauCeti.polarDensity volume Ω u₀ x) j).trans hx.le

private lemma integrable_polarRowMat
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hu₀ : TauCeti.MemBV volume Ω u₀) :
    Integrable (polarRowMat Ω u₀) (TauCeti.variationMeasure volume Ω u₀) := by
  have hdecomp : polarRowMat Ω u₀ = ∑ j : Fin 2,
      fun x : Ω ↦ TauCeti.polarDensity volume Ω u₀ x j • Matrix.single (0 : Fin 1) j (1 : ℝ) := by
    ext x k j
    obtain rfl : k = 0 := Fin.eq_zero k
    simp only [polarRowMat, Matrix.of_apply, Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [hdecomp, Fin.sum_univ_two]
  exact ((integrable_polarDensity_coord hu₀ 0).smul_const (Matrix.single 0 0 1)).add
    ((integrable_polarDensity_coord hu₀ 1).smul_const (Matrix.single 0 1 1))

private lemma integrable_polarColMat
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hu₀ : TauCeti.MemBV volume Ω u₀) :
    Integrable (polarColMat Ω u₀) (TauCeti.variationMeasure volume Ω u₀) := by
  have hdecomp : polarColMat Ω u₀ = ∑ j : Fin 2,
      fun x : Ω ↦ TauCeti.polarDensity volume Ω u₀ x j • Matrix.single j (0 : Fin 1) (1 : ℝ) := by
    ext x j k
    obtain rfl : k = 0 := Fin.eq_zero k
    simp only [polarColMat, Matrix.of_apply, Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [hdecomp, Fin.sum_univ_two]
  exact ((integrable_polarDensity_coord hu₀ 0).smul_const (Matrix.single 0 0 1)).add
    ((integrable_polarDensity_coord hu₀ 1).smul_const (Matrix.single 1 0 1))

private lemma hasDistributionalDeriv_of_memBV {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hu₀ : TauCeti.MemBV volume Ω (fun x ↦ u x 0)) :
    HasDistributionalDeriv Ω u
      ((TauCeti.variationMeasure volume Ω (fun x ↦ u x 0)).withDensityᵥ
        (polarRowMat Ω (fun y ↦ u y 0))) := by
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ u x 0
  let ν := TauCeti.variationMeasure volume Ω u₀
  have hrowMat_int : Integrable (polarRowMat Ω u₀) ν := integrable_polarRowMat hu₀
  refine hasDistributionalDeriv_iff_testFunction.2 ⟨integrableOn_fin_one_iff.2 hu₀.integrableOn, ?_⟩
  intro φ k j
  obtain rfl : k = 0 := Fin.eq_zero k
  change ∫ x in Ω, u x 0 * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1) =
    -∫ᵛ x : Ω, φ x.1 ∂[ContinuousLinearMap.mul ℝ ℝ;
      (ν.withDensityᵥ (polarRowMat Ω u₀) :
        VectorMeasure Ω (Matrix (Fin 1) (Fin 2) ℝ)).matrixEntry 0 j]
  have hrow_entry : (fun x : Ω ↦ polarRowMat Ω u₀ x 0 j) =
      fun x : Ω ↦ TauCeti.polarDensity volume Ω u₀ x j := rfl
  rw [matrixEntry_withDensityᵥ_eq hrowMat_int 0 j, hrow_entry,
    VectorMeasure.integral_mul_withDensityᵥ (integrable_polarDensity_coord hu₀ j)]
  have hibp := TauCeti.integral_lineDeriv_mul_eq_neg_integral_mul_inner_polarDensity
    hu₀.integrableOn.locallyIntegrableOn (locallyFinite_totalVariationOn_of_memBV hu₀)
    φ (EuclideanSpace.single j (1 : ℝ))
  have hset : ∫ x in Ω, u x 0 * lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1) =
      ∫ x, lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1) * u₀ x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).trans
      (integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _))
    have hzero : lineDeriv ℝ (⇑φ) x (EuclideanSpace.single j 1) = 0 :=
      TauCeti.lineDeriv_of_notMem_tsupport (v := EuclideanSpace.single j 1) fun hm ↦
        hx (φ.tsupport_subset hm)
    simp [hzero]
  rw [hset, hibp]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [EuclideanSpace.inner_single_left]

/-- For `N = 1`, a vector field `u : ℝ² → ℝ¹` belongs to `MeasureTheory.MemBVVec Ω u` if and only
if its scalar coordinate `fun x ↦ u x 0` belongs to `TauCeti.MemBV volume Ω`. -/
theorem memBVVec_fin_one_iff_memBV
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)) :
    MeasureTheory.MemBVVec Ω u ↔ TauCeti.MemBV volume Ω (fun x ↦ u x 0) := by
  rw [memBVVec_def]
  refine ⟨fun ⟨Du, hDu⟩ ↦ TauCeti.memBV_iff.2 ⟨integrableOn_fin_one_iff.1
      (hasDistributionalDeriv_iff_testFunction.1 hDu).1, ?_⟩,
    fun hu₀ ↦ ⟨_, hasDistributionalDeriv_of_memBV hu₀⟩⟩
  exact (totalVariationOn_le_of_hasDistributionalDeriv hDu).trans_lt
    (measure_lt_top Du.variation Set.univ)

/-- For `N = 1` and `u ∈ BV(Ω; ℝ¹)`, the Frobenius total variation measure of
`MeasureTheory.distributionalDeriv Ω u` equals
`TauCeti.variationMeasure volume Ω (fun x ↦ u x 0)`. -/
theorem variation_distributionalDeriv_fin_one
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hu : MeasureTheory.MemBVVec Ω u) :
    (MeasureTheory.distributionalDeriv Ω u).variation =
      TauCeti.variationMeasure volume Ω (fun x ↦ u x 0) := by
  have hu₀ := (memBVVec_fin_one_iff_memBV Ω u).1 hu
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ u x 0
  let ν := TauCeti.variationMeasure volume Ω u₀
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_variationMeasure_of_memBV hu₀
  rw [variation_withDensityᵥ_of_eq (MeasureTheory.distributionalDeriv Ω u)
    (integrable_polarRowMat hu₀) (distributionalDeriv_eq (hasDistributionalDeriv_of_memBV hu₀))]
  have hdens : (fun x ↦ ‖polarRowMat Ω u₀ x‖ₑ) =ᵐ[ν] 1 := by
    filter_upwards [ae_norm_polarDensity_of_memBV hu₀] with x hx
    simp [polarRowMat, ← ofReal_norm, norm_matrix_row_eq, hx]
  rw [withDensity_congr_ae hdens, withDensity_one]

/-- Entrywise Lebesgue singular part of a matrix-valued vector measure `μ` with respect to a
positive measure `ν`. -/
@[expose]
def matrixSingularPart {α : Type*} [MeasurableSpace α] {N n : ℕ}
    (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) (ν : Measure α) :
    VectorMeasure α (Matrix (Fin N) (Fin n) ℝ) :=
  ∑ j : Fin N, ∑ k : Fin n,
    VectorMeasure.mapRangeL (VectorMeasure.singleMatrixCLM j k) ((μ.matrixEntry j k).singularPart ν)

theorem matrixSingularPart_def {α : Type*} [MeasurableSpace α] {N n : ℕ}
    (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) (ν : Measure α) :
    matrixSingularPart μ ν = ∑ j : Fin N, ∑ k : Fin n,
      VectorMeasure.mapRangeL (VectorMeasure.singleMatrixCLM j k)
        ((μ.matrixEntry j k).singularPart ν) := rfl

private lemma matrixEntry_finsetSum_gen {α : Type*} [MeasurableSpace α] {N n : ℕ} {ι : Type*}
    (t : Finset ι) (f : ι → VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) (j : Fin N) (k : Fin n) :
    (∑ i ∈ t, f i).matrixEntry j k = ∑ i ∈ t, (f i).matrixEntry j k := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, VectorMeasure.matrixEntry_add, ih]

@[simp, grind =]
theorem matrixEntry_matrixSingularPart {α : Type*} [MeasurableSpace α] {N n : ℕ}
    (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) (ν : Measure α) (j : Fin N) (k : Fin n) :
    (matrixSingularPart μ ν).matrixEntry j k = (μ.matrixEntry j k).singularPart ν := by
  simp only [matrixSingularPart_def, matrixEntry_finsetSum_gen]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single k]
  · ext s; simp [Matrix.single_apply_same]
  · intro b _ hb; ext s; simp [Matrix.single_apply_of_col_ne j j hb]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))
  · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ ?_
    ext s; simp [Matrix.single_apply_of_row_ne ha b k]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Entrywise Radon–Nikodym derivative of a matrix-valued vector measure `μ` with respect to a
positive measure `ν`. -/
@[expose]
def matrixRnDeriv {α : Type*} [MeasurableSpace α] {N n : ℕ}
    (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) (ν : Measure α)
    (x : α) : Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of fun j k ↦ (μ.matrixEntry j k).rnDeriv ν x

theorem matrixRnDeriv_def {α : Type*} [MeasurableSpace α] {N n : ℕ}
    (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) (ν : Measure α) (x : α) :
    matrixRnDeriv μ ν x = Matrix.of fun j k ↦ (μ.matrixEntry j k).rnDeriv ν x := rfl

@[simp, grind =]
theorem matrixRnDeriv_apply {α : Type*} [MeasurableSpace α] {N n : ℕ}
    (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) (ν : Measure α)
    (x : α) (j : Fin N) (k : Fin n) :
    matrixRnDeriv μ ν x j k = (μ.matrixEntry j k).rnDeriv ν x := rfl

private lemma withDensityᵥ_mutuallySingular_toENNReal {α : Type*} [MeasurableSpace α]
    {ν₁ ν₂ : Measure α} (hmut : ν₁ ⟂ₘ ν₂) {f : α → ℝ} (hf : Integrable f ν₁) :
    ν₁.withDensityᵥ f ⟂ᵥ ν₂.toENNRealVectorMeasure := by
  obtain ⟨S, hS_meas, hS₁, hS₂⟩ := hmut
  refine VectorMeasure.MutuallySingular.mk S hS_meas (fun A hAS hA ↦ ?_) (fun A hAS hA ↦ ?_)
  · rw [withDensityᵥ_apply hf hA, Measure.restrict_eq_zero.2 (measure_mono_null hAS hS₁),
      integral_zero_measure]
  · rw [Measure.toENNRealVectorMeasure_apply_measurable hA, measure_mono_null hAS hS₂]

/-- For `N = 1` and `u ∈ BV(Ω; ℝ¹)`, if
`Du := (MeasureTheory.distributionalDeriv Ω u).matrixTranspose`, then the entrywise singular part
of `Du` with respect to `volumeΩ Ω` has variation equal to
`(TauCeti.variationMeasure volume Ω u₀).singularPart (Measure.comap Subtype.val volume)`, and the
entrywise Radon–Nikodym derivative of `Du` with respect to `volumeΩ Ω` has Frobenius norm equal
`volume`-a.e. on `Ω` to
`‖TauCeti.acDerivativeDensity volume Ω u₀ (Measure.comap Subtype.val volume) ⟨x, hx⟩‖`. -/
theorem singularPart_distributionalDeriv_fin_one
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)}
    (hu : MeasureTheory.MemBVVec Ω u) :
    (matrixSingularPart (MeasureTheory.distributionalDeriv Ω u).matrixTranspose
        (MeasureTheory.volumeΩ Ω)).variation =
        (TauCeti.variationMeasure volume Ω (fun x ↦ u x 0)).singularPart
          (Measure.comap Subtype.val volume) ∧
      ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
        ‖matrixRnDeriv (MeasureTheory.distributionalDeriv Ω u).matrixTranspose
            (MeasureTheory.volumeΩ Ω) ⟨x, hx⟩‖ =
          ‖TauCeti.acDerivativeDensity volume Ω (fun x ↦ u x 0)
            (Measure.comap Subtype.val volume) ⟨x, hx⟩‖ := by
  have hu₀ := (memBVVec_fin_one_iff_memBV Ω u).1 hu
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ u x 0
  let ν := TauCeti.variationMeasure volume Ω u₀
  let μΩ := MeasureTheory.volumeΩ Ω
  let σ := TauCeti.polarDensity volume Ω u₀
  let ac := TauCeti.acDerivativeDensity volume Ω u₀ μΩ
  let ν_s := ν.singularPart μΩ
  let Du := (MeasureTheory.distributionalDeriv Ω u).matrixTranspose
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_variationMeasure_of_memBV hu₀
  have hνs_fin : IsFiniteMeasure ν_s :=
    isFiniteMeasure_of_le ν (Measure.singularPart_le ν μΩ)
  have hac_int : Integrable ac μΩ :=
    TauCeti.integrable_acDerivativeDensity hu₀.integrableOn.locallyIntegrableOn μΩ
      hu₀.totalVariationOn_lt_top.ne
  have hσj_ν : ∀ j : Fin 2, Integrable (fun x ↦ σ x j) ν :=
    integrable_polarDensity_coord hu₀
  have hσj_νs : ∀ j : Fin 2, Integrable (fun x ↦ σ x j) ν_s :=
    fun j ↦ (hσj_ν j).mono_measure (Measure.singularPart_le ν μΩ)
  have hcolMat_int_ν : Integrable (polarColMat Ω u₀) ν := integrable_polarColMat hu₀
  have hcolMat_int_νs : Integrable (polarColMat Ω u₀) ν_s :=
    hcolMat_int_ν.mono_measure (Measure.singularPart_le ν μΩ)
  have hDu_eq :
      Du = (ν.withDensityᵥ (polarColMat Ω u₀) : VectorMeasure Ω (Matrix (Fin 2) (Fin 1) ℝ)) := by
    have hderiv_eq : MeasureTheory.distributionalDeriv Ω u =
        (ν.withDensityᵥ (polarRowMat Ω u₀) : VectorMeasure Ω (Matrix (Fin 1) (Fin 2) ℝ)) :=
      distributionalDeriv_eq (hasDistributionalDeriv_of_memBV hu₀)
    refine VectorMeasure.ext_matrixEntry fun j k ↦ ?_
    obtain rfl : k = 0 := Fin.eq_zero k
    rw [VectorMeasure.matrixEntry_matrixTranspose, hderiv_eq,
      matrixEntry_withDensityᵥ_eq (integrable_polarRowMat hu₀) 0 j,
      matrixEntry_withDensityᵥ_eq hcolMat_int_ν j 0]
    rfl
  have hentry_decomp : ∀ j : Fin 2,
      Du.matrixEntry j 0 = ν_s.withDensityᵥ (fun x ↦ σ x j) + μΩ.withDensityᵥ (fun x ↦ ac x j) := by
    intro j
    have hcol_entry : (fun x : Ω ↦ polarColMat Ω u₀ x j 0) = fun x : Ω ↦ σ x j := rfl
    rw [hDu_eq, matrixEntry_withDensityᵥ_eq hcolMat_int_ν j 0, hcol_entry]
    have hacj_μΩ : Integrable (fun x ↦ ac x j) μΩ :=
      ((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).integrable_comp hac_int).congr
        (Eventually.of_forall fun x ↦ by simp [EuclideanSpace.inner_single_left])
    ext s hs
    rw [withDensityᵥ_apply (hσj_ν j) hs, _root_.add_apply, withDensityᵥ_apply (hσj_νs j) hs,
      withDensityᵥ_apply hacj_μΩ hs]
    have hsplit_meas : ν = μΩ.withDensity (ν.rnDeriv μΩ) + ν_s :=
      (Measure.rnDeriv_add_singularPart ν μΩ).symm
    have hσj_ac : Integrable (fun x ↦ σ x j) (μΩ.withDensity (ν.rnDeriv μΩ)) :=
      (hσj_ν j).mono_measure (Measure.withDensity_rnDeriv_le ν μΩ)
    have hset_add : ∫ x in s, σ x j ∂ν =
        (∫ x in s, σ x j ∂(μΩ.withDensity (ν.rnDeriv μΩ))) + ∫ x in s, σ x j ∂ν_s := by
      nth_rw 1 [hsplit_meas, Measure.restrict_add]
      exact integral_add_measure hσj_ac.integrableOn (hσj_νs j).integrableOn
    have hset_ac : ∫ x in s, σ x j ∂(μΩ.withDensity (ν.rnDeriv μΩ)) =
        ∫ x in s, ac x j ∂μΩ := by
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
        (Measure.measurable_rnDeriv ν μΩ).aemeasurable.restrict
        (ae_restrict_of_ae (Measure.rnDeriv_lt_top ν μΩ)) _ hs]
      refine setIntegral_congr_fun hs fun x _ ↦ ?_
      simp [ac, TauCeti.acDerivativeDensity_def, ν, σ]
    rw [hset_add, hset_ac, add_comm]
  have hsing_entry : ∀ j : Fin 2,
      (Du.matrixEntry j 0).singularPart μΩ = ν_s.withDensityᵥ (fun x ↦ σ x j) := by
    intro j
    have hmut : ν_s.withDensityᵥ (fun x ↦ σ x j) ⟂ᵥ μΩ.toENNRealVectorMeasure :=
      withDensityᵥ_mutuallySingular_toENNReal
        (Measure.mutuallySingular_singularPart ν μΩ) (hσj_νs j)
    exact (SignedMeasure.eq_singularPart _ (fun x ↦ ac x j) hmut (hentry_decomp j)).symm
  have hrn_entry : ∀ j : Fin 2,
      (fun x ↦ ac x j) =ᵐ[μΩ] (Du.matrixEntry j 0).rnDeriv μΩ := by
    intro j
    have hacj_μΩ : Integrable (fun x ↦ ac x j) μΩ :=
      ((innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).integrable_comp hac_int).congr
        (Eventually.of_forall fun x ↦ by simp [EuclideanSpace.inner_single_left])
    have hmut : ν_s.withDensityᵥ (fun x ↦ σ x j) ⟂ᵥ μΩ.toENNRealVectorMeasure :=
      withDensityᵥ_mutuallySingular_toENNReal
        (Measure.mutuallySingular_singularPart ν μΩ) (hσj_νs j)
    exact SignedMeasure.eq_rnDeriv _ (fun x ↦ ac x j) hacj_μΩ hmut (hentry_decomp j)
  refine ⟨?_, ?_⟩
  · have hsing_eq : matrixSingularPart Du μΩ =
        (ν_s.withDensityᵥ (polarColMat Ω u₀) : VectorMeasure Ω (Matrix (Fin 2) (Fin 1) ℝ)) := by
      refine VectorMeasure.ext_matrixEntry fun j k ↦ ?_
      obtain rfl : k = 0 := Fin.eq_zero k
      have hcol_entry : (fun x : Ω ↦ polarColMat Ω u₀ x j 0) = fun x : Ω ↦ σ x j := rfl
      rw [matrixEntry_matrixSingularPart, hsing_entry j,
        matrixEntry_withDensityᵥ_eq hcolMat_int_νs j 0, hcol_entry]
    rw [variation_withDensityᵥ_of_eq (matrixSingularPart Du μΩ) hcolMat_int_νs hsing_eq]
    have hνs_ac : ν_s ≪ ν := Measure.absolutelyContinuous_of_le (Measure.singularPart_le ν μΩ)
    have hdens : (fun x ↦ ‖polarColMat Ω u₀ x‖ₑ) =ᵐ[ν_s] 1 := by
      filter_upwards [hνs_ac.ae_le (ae_norm_polarDensity_of_memBV hu₀)] with x hx
      simp [polarColMat, ← ofReal_norm, norm_matrix_col_eq, hx]
    rw [withDensity_congr_ae hdens, withDensity_one]
    dsimp [ν_s, ν, u₀, μΩ]
    rw [MeasureTheory.volumeΩ_def]
  · have hall : ∀ᵐ x : Ω ∂μΩ, ∀ j : Fin 2, ac x j = (Du.matrixEntry j 0).rnDeriv μΩ x :=
      ae_all_iff.2 hrn_entry
    have hnorm_ae : ∀ᵐ x : Ω ∂μΩ, ‖matrixRnDeriv Du μΩ x‖ = ‖ac x‖ := by
      filter_upwards [hall] with x hx
      rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_eq, ← Real.sqrt_eq_rpow]
      congr 1
      simp [hx]
    have hemb : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
      MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
    have hmap : ∀ᵐ x ∂(μΩ.map Subtype.val), ∀ hx : x ∈ Ω,
        ‖matrixRnDeriv Du μΩ ⟨x, hx⟩‖ = ‖ac ⟨x, hx⟩‖ := by
      rw [hemb.ae_map_iff]
      filter_upwards [hnorm_ae] with x hx _
      exact hx
    rw [MeasureTheory.map_subtype_val_volumeΩ Ω, ae_restrict_iff' Ω.isOpen.measurableSet] at hmap
    filter_upwards [hmap] with x hx hmem
    simpa [Du, μΩ, ac, u₀, MeasureTheory.volumeΩ_def] using hx hmem hmem

end ScalarVectorBVBridge

end Papers.arxiv_2610_14321

