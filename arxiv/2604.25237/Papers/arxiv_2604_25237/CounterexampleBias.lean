module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaniv Shulman, "Generalized Local
   Polynomial Regression with Decomposed Context-Aware Kernels", arXiv:2604.25237 (v1),
   https://arxiv.org/abs/2604.25237. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2604_25237.BiasAndVariance
public import Papers.arxiv_2604_25237.CounterexampleMoments
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Generalized Context-Aware LPR: Counterexample 3 (Proposition 1 Without Assumption 5)

This module constructs **Counterexample 3**, proving that Proposition 1 (`gclpr.tex:425-455`)
cannot hold under Assumptions 1–4 (`IsDesignSmoothAt`, `IsObservationRegressionModel`,
`IsEuclideanKernelRegular`, `IsContextKernelRegularAt`, `IsContextWeightPositiveAt`) and
`HasCompactSupport` alone without local residual moment regularity (such as Assumption 5,
`IsResidualMomentRegularAt`, or local `L¹` residual boundedness).

Specifically, with `d = 1`, `p = 1`, `J = 0` (`ce3Kernel`), compactly supported Epanechnikov
kernel `epanechnikovKernel`, `Uniform(-1, 1)` design `Z_i`, constant conditional regression
function `m_C(Z) ≡ 1`, and symmetric heavy-variance conditional noise `Y_i - 1 = ± |Z_i|⁻¹` for
`Z_i ≠ 0` (`0` at `Z_i = 0`):

- Every condition of Assumptions 1–4, `IsObservationRegressionModel`, and `HasCompactSupport` holds
  at `z = 0` (`ce3_assumptions`), with `m_W(u; 0) = 1` identically.
- Yet `linearizedEstimator` fails to be `L¹`-integrable for every `n ≥ 1`
  (`ce3_not_integrable_linearizedEstimator`), so `𝔼[L_n(0)]` fails to exist due to infinite
  expectation of both positive and negative parts (and `¬ ∀ᶠ n in atTop, Integrable ...` in
  `ce3_not_eventually_integrable`).
- Likewise, the unmodified `sampleEstimator` fails to be `L¹`-integrable for every `n ≥ 2`
  (`ce3_not_integrable_sampleEstimator`), so `𝔼[m̂_n(0)]` also fails to exist
  (`ce3_not_eventually_integrable`).

See `Papers/arxiv_2604_25237/CounterexampleMoments.lean` for Counterexample 1,
`Papers/arxiv_2604_25237/Counterexamples.lean` for Counterexample 2, and
`README.md#formalization-notes` for mathematical discussion.

## Main declarations

- `Papers.arxiv_2604_25237.ce3Measure`, `Papers.arxiv_2604_25237.ce3Kernel`,
  `Papers.arxiv_2604_25237.ce3X`, `Papers.arxiv_2604_25237.ce3Y`,
  `Papers.arxiv_2604_25237.ce3CondKernelX`, `Papers.arxiv_2604_25237.ce3CondKernelY`,
  `Papers.arxiv_2604_25237.ce3CondKernel`:
  Counterexample 3 data-generating process, kernel, and conditional kernels.
- `Papers.arxiv_2604_25237.ce3_assumptions`:
  joint verification of Assumptions 1–4, `IsObservationRegressionModel`, and `HasCompactSupport`.
- `Papers.arxiv_2604_25237.ce3_not_integrable_linearizedEstimator`,
  `Papers.arxiv_2604_25237.ce3_not_integrable_sampleEstimator`,
  `Papers.arxiv_2604_25237.ce3_not_eventually_integrable`:
  disproof of `L¹`-integrability (existence of `𝔼[L_n(0)]` and `𝔼[m̂_n(0)]`) without
  Assumption 5 / local `L¹` residual regularity.

## Source correspondence

- Section 5.1 (`gclpr.tex:331-378`, Assumptions 1–5)
- Section 5.2 Proposition 1 (`gclpr.tex:425-455`, Proposition 1)
-/

public section

namespace Papers.arxiv_2604_25237

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped BigOperators Matrix ENNReal

private abbrev E₁ := EuclideanSpace ℝ (Fin 1)

/-! ### Measure space, kernel, and data-generating process for Counterexample 3 -/

private noncomputable def ce3BoolMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private instance instIsProbabilityMeasureCe3Bool : IsProbabilityMeasure ce3BoolMeasure := by
  refine ⟨?_⟩
  rw [ce3BoolMeasure, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, ← two_mul, mul_one]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private lemma ce3BoolMeasure_singleton (b : Bool) : ce3BoolMeasure {b} = 2⁻¹ := by
  rw [ce3BoolMeasure, smul_apply, add_apply, Measure.dirac_apply' _ (measurableSet_singleton b),
    Measure.dirac_apply' _ (measurableSet_singleton b)]
  cases b <;> simp

private lemma ce3BoolMeasure_integral (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂ce3BoolMeasure = (1 / 2 : ℝ) * (f false + f true) := by
  rw [ce3BoolMeasure, integral_smul_measure, integral_add_measure
    Integrable.of_finite Integrable.of_finite]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private noncomputable def ce3StepMeasure : Measure (ℝ × Bool) :=
  (TauCeti.Probability.uniformMeasure (-1) 1).prod ce3BoolMeasure

private instance instIsProbabilityMeasureCe3Step : IsProbabilityMeasure ce3StepMeasure := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  unfold ce3StepMeasure
  infer_instance

/-- Canonical i.i.d. probability measure for Counterexample 3 on `ℕ → ℝ × Bool`. -/
noncomputable def ce3Measure : Measure (ℕ → ℝ × Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ ce3StepMeasure)

instance instIsProbabilityMeasureCe3Measure : IsProbabilityMeasure ce3Measure := by
  unfold ce3Measure
  infer_instance

/-- Classical local-linear Epanechnikov kernel (`J = 0`) for Counterexample 3. -/
noncomputable def ce3Kernel :
    DecomposedKernel (EuclideanSpace ℝ (Fin 1)) 1 0
      (Fin.elim0 : Fin 0 → Type) (Fin.elim0 : Fin 0 → Type) :=
  standardLprKernel.{0, 0} 1 epanechnikovKernel

@[simp]
lemma ce3Kernel_baseKernel : ce3Kernel.baseKernel = epanechnikovKernel :=
  standardLprKernel_baseKernel.{0, 0} 1 epanechnikovKernel

@[simp]
lemma ce3Kernel_chart : ce3Kernel.chart = id :=
  standardLprKernel_chart.{0, 0} 1 epanechnikovKernel

lemma ce3Kernel_contextWeight (x y : EuclideanSpace ℝ (Fin 1)) : ce3Kernel.contextWeight x y = 1 :=
  standardLprKernel_contextWeight.{0, 0} 1 epanechnikovKernel x y

/-- Predictor sample `X_i(ω) ∈ ℝ^1` for Counterexample 3, distributed `Uniform(-1, 1)`. -/
def ce3X (i : ℕ) (ω : ℕ → ℝ × Bool) : EuclideanSpace ℝ (Fin 1) :=
  toE₁ (ω i).1

private noncomputable def ce3RespVal (r : ℝ) (b : Bool) : ℝ :=
  if r = 0 then 1 else 1 + (if b then 1 else -1) * |r|⁻¹

/-- Response sample `Y_i(ω) = 1 ± |Z_i|⁻¹` (or `1` at `Z_i = 0`) for Counterexample 3. -/
noncomputable def ce3Y (i : ℕ) (ω : ℕ → ℝ × Bool) : ℝ :=
  ce3RespVal (ω i).1 (ω i).2

private lemma measurable_ce3RespVal : Measurable (fun p : ℝ × Bool ↦ ce3RespVal p.1 p.2) := by
  have h1 : Measurable (fun p : ℝ × Bool ↦ p.1) := measurable_fst
  have h2 : Measurable (fun p : ℝ × Bool ↦ if p.2 then (1 : ℝ) else -1) :=
    (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp measurable_snd
  have hEq : (fun p : ℝ × Bool ↦ ce3RespVal p.1 p.2) =
      fun p ↦ if p.1 = 0 then 1 else 1 + (if p.2 then (1 : ℝ) else -1) * |p.1|⁻¹ := rfl
  rw [hEq]
  exact Measurable.ite (measurableSet_eq.preimage h1) measurable_const
    (measurable_const.add (h2.mul (continuous_abs.measurable.comp h1).inv))

/-- Conditional predictor kernel `κ_X(u) = δ_u` for Counterexample 3. -/
noncomputable def ce3CondKernelX :
    Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
  Kernel.deterministic id measurable_id

private noncomputable def ce3AuxKernel : Kernel E₁ (E₁ × Bool) :=
  (Kernel.deterministic id measurable_id) ⊗ₖ Kernel.const (E₁ × E₁) ce3BoolMeasure

/-- Conditional response kernel `κ_Y(x')` for Counterexample 3: `1` at `x' = 0`, and uniform on
`{1 - |x'_0|⁻¹, 1 + |x'_0|⁻¹}` for `x'_0 ≠ 0`. -/
noncomputable def ce3CondKernelY : Kernel (EuclideanSpace ℝ (Fin 1)) ℝ :=
  ce3AuxKernel.map (fun p : E₁ × Bool ↦ ce3RespVal (p.1.ofLp 0) p.2)

/-- Joint conditional distribution kernel `κ = κ_X ⊗ₖ (κ_Y ∘ snd)` for Counterexample 3. -/
noncomputable def ce3CondKernel :
    Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1) × ℝ) :=
  ce3CondKernelX ⊗ₖ (ce3CondKernelY.comap Prod.snd measurable_snd)

instance instIsMarkovKernelCe3CondKernelX : IsMarkovKernel ce3CondKernelX := by
  unfold ce3CondKernelX; infer_instance

private instance instIsMarkovKernelCe3Aux : IsMarkovKernel ce3AuxKernel := by
  unfold ce3AuxKernel; infer_instance

instance instIsMarkovKernelCe3CondKernelY : IsMarkovKernel ce3CondKernelY := by
  unfold ce3CondKernelY
  refine Kernel.IsMarkovKernel.map _ ?_
  exact measurable_ce3RespVal.comp ((measurable_ofLp₀.comp measurable_fst).prodMk measurable_snd)

instance instIsMarkovKernelCe3CondKernel : IsMarkovKernel ce3CondKernel := by
  unfold ce3CondKernel; infer_instance

private lemma ce3CondKernelY_apply (x' : E₁) :
    ce3CondKernelY x' = ce3BoolMeasure.map (fun b : Bool ↦ ce3RespVal (x'.ofLp 0) b) := by
  have hm : Measurable (fun p : E₁ × Bool ↦ ce3RespVal (p.1.ofLp 0) p.2) :=
    measurable_ce3RespVal.comp ((measurable_ofLp₀.comp measurable_fst).prodMk measurable_snd)
  rw [ce3CondKernelY, Kernel.map_apply _ hm]
  have hAux : ce3AuxKernel x' = (Measure.dirac x').prod ce3BoolMeasure := by
    ext s hs
    rw [ce3AuxKernel, Kernel.compProd_apply hs, Measure.prod_apply hs, Kernel.deterministic_apply,
      id_eq, lintegral_dirac, lintegral_dirac, Kernel.const_apply]
  rw [hAux]
  ext s hs
  rw [Measure.map_apply hm hs, Measure.map_apply (measurable_of_finite _) hs,
    Measure.prod_apply (hm hs), lintegral_dirac]
  rfl

private lemma ce3CondKernelY_integrable (x' : E₁) {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable f (ce3CondKernelY x') := by
  rw [ce3CondKernelY_apply]
  exact (integrable_map_measure hf.aestronglyMeasurable
    (measurable_of_finite _).aemeasurable).mpr Integrable.of_finite

private lemma ce3CondKernelY_integral (x' : E₁) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ y : ℝ, f y ∂(ce3CondKernelY x') =
      (1 / 2 : ℝ) * (f (ce3RespVal (x'.ofLp 0) false) + f (ce3RespVal (x'.ofLp 0) true)) := by
  rw [ce3CondKernelY_apply, integral_map (measurable_of_finite _).aemeasurable
    hf.aestronglyMeasurable, ce3BoolMeasure_integral]

private lemma ce3CondKernelY_mean (x' : E₁) :
    ∫ y : ℝ, y ∂(ce3CondKernelY x') = 1 := by
  rw [ce3CondKernelY_integral x' (f := fun y : ℝ ↦ y) measurable_id]
  by_cases h0 : x'.ofLp 0 = 0
  · simp [ce3RespVal, h0]; norm_num
  · simp [ce3RespVal, h0]; ring

private lemma ce3CondKernelY_var (x' : E₁) :
    ∫ y : ℝ, (y - 1) ^ 2 ∂(ce3CondKernelY x') =
      if x'.ofLp 0 = 0 then 0 else (x'.ofLp 0) ^ (-2 : ℤ) := by
  rw [ce3CondKernelY_integral x' (f := fun y : ℝ ↦ (y - 1) ^ 2)
    ((measurable_id.sub measurable_const).pow_const 2)]
  by_cases h0 : x'.ofLp 0 = 0
  · simp [ce3RespVal, h0]
  · simp only [ce3RespVal, h0, ↓reduceIte, Bool.false_eq_true, add_sub_cancel_left, neg_mul,
      one_mul, neg_sq]
    rw [inv_pow, sq_abs, zpow_neg, zpow_two]
    ring

private lemma ce3CondKernel_apply (u : E₁) :
    ce3CondKernel u = (Measure.dirac u).prod (ce3CondKernelY u) := by
  ext s hs
  rw [ce3CondKernel, Kernel.compProd_apply hs, Measure.prod_apply hs]
  simp [ce3CondKernelX, Kernel.deterministic_apply]

private lemma ce3_condWeight (u : E₁) :
    ce3Kernel.condWeight ce3CondKernel 0 u = 1 := by
  rw [DecomposedKernel.condWeight_apply]
  have h1 : (fun xy : E₁ × ℝ ↦ ce3Kernel.contextWeight 0 xy.1) = fun _ ↦ (1 : ℝ) := by
    ext xy; simp
  rw [h1]
  simp [probReal_univ]

private lemma ce3_smoothedMean (u : E₁) :
    ce3Kernel.smoothedMean ce3CondKernel 0 u = 1 := by
  rw [DecomposedKernel.smoothedMean_apply, ce3_condWeight, div_one,
    DecomposedKernel.condWeightedResponse_apply, ce3CondKernel_apply]
  have h1 : (fun xy : E₁ × ℝ ↦ xy.2 * ce3Kernel.contextWeight 0 xy.1) = fun xy ↦ xy.2 := by
    ext xy; simp
  have hint : Integrable (fun xy : E₁ × ℝ ↦ xy.2) ((Measure.dirac u).prod (ce3CondKernelY u)) :=
    (ce3CondKernelY_integrable u measurable_id).comp_snd (μ := Measure.dirac u)
  rw [h1, integral_prod_symm _ hint]
  simp [ce3CondKernelY_mean]

private lemma ce3_hasCondDistrib :
    HasCondDistrib (fun ω ↦ (ce3X 0 ω, ce3Y 0 ω)) (fun ω ↦ ce3Kernel.chart (ce3X 0 ω))
      ce3CondKernel ce3Measure := by
  have hmX : Measurable (ce3X 0) :=
    measurable_toE₁.comp (measurable_fst.comp (continuous_apply 0).measurable)
  have hmY : Measurable (ce3Y 0) :=
    measurable_ce3RespVal.comp (continuous_apply 0).measurable
  have hmChart : Measurable (fun ω ↦ ce3Kernel.chart (ce3X 0 ω)) := by
    rw [ce3Kernel_chart]; exact hmX
  refine ⟨(hmChart.prodMk (hmX.prodMk hmY)).aemeasurable, ?_⟩
  have hm0 : Measurable (fun ω : ℕ → ℝ × Bool ↦ ω 0) := (continuous_apply 0).measurable
  have hEval0 : ce3Measure.map (fun ω ↦ ω 0) = ce3StepMeasure := by
    rw [ce3Measure, Measure.infinitePi_map_eval]
  have hMapX : ce3Measure.map (fun ω ↦ ce3Kernel.chart (ce3X 0 ω)) =
      (TauCeti.Probability.uniformMeasure (-1) 1).map toE₁ := by
    rw [ce3Kernel_chart]
    have hComp : (fun ω : ℕ → ℝ × Bool ↦ id (ce3X 0 ω)) =
        toE₁ ∘ Prod.fst ∘ (fun ω ↦ ω 0) := rfl
    rw [hComp, ← Measure.map_map measurable_toE₁ (measurable_fst.comp hm0),
      ← Measure.map_map measurable_fst hm0, hEval0, ce3StepMeasure]
    rw [show Measure.map Prod.fst
          ((TauCeti.Probability.uniformMeasure (-1) 1).prod ce3BoolMeasure) =
        ((TauCeti.Probability.uniformMeasure (-1) 1).prod ce3BoolMeasure).fst from rfl,
      Measure.fst_prod]
  let ψ : ℝ × Bool → E₁ × (E₁ × ℝ) := fun p ↦ (toE₁ p.1, (toE₁ p.1, ce3RespVal p.1 p.2))
  have hψ_meas : Measurable ψ :=
    (measurable_toE₁.comp measurable_fst).prodMk
      ((measurable_toE₁.comp measurable_fst).prodMk measurable_ce3RespVal)
  have hLHS : ce3Measure.map (fun ω ↦ (ce3Kernel.chart (ce3X 0 ω), (ce3X 0 ω, ce3Y 0 ω))) =
      ce3StepMeasure.map ψ := by
    rw [ce3Kernel_chart]
    have hComp : (fun ω : ℕ → ℝ × Bool ↦ (id (ce3X 0 ω), (ce3X 0 ω, ce3Y 0 ω))) =
        ψ ∘ (fun ω ↦ ω 0) := rfl
    rw [hComp, ← Measure.map_map hψ_meas hm0, hEval0]
  rw [hLHS, hMapX]
  ext s hs
  rw [Measure.map_apply hψ_meas hs, ce3StepMeasure, Measure.prod_apply (hψ_meas hs),
    Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_toE₁]
  refine lintegral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [ce3CondKernel_apply, Measure.prod_apply (measurable_prodMk_left hs), lintegral_dirac,
    ce3CondKernelY_apply,
    Measure.map_apply (measurable_of_finite _) (measurable_prodMk_left (measurable_prodMk_left hs))]
  simp only [ψ, toE₁_ofLp]
  rfl

/-- All conditions of Assumptions 1–4 (`IsDesignSmoothAt`, `IsObservationRegressionModel`,
`IsEuclideanKernelRegular`, `HasCompactSupport`, `IsContextKernelRegularAt`, and
`IsContextWeightPositiveAt`) hold jointly on Counterexample 3 at `z = 0`. -/
theorem ce3_assumptions :
    IsDesignSmoothAt (p := 1) ce3Measure ce3X ce3Y (ce3X 0) (ce3Y 0) ce3Kernel ce3CondKernel
        uniformDesignDensity 0 ∧
      IsObservationRegressionModel ce3Kernel (fun _ : EuclideanSpace ℝ (Fin 1) ↦ ())
        (fun _ _ ↦ 1) (fun u _ ↦ if u.ofLp 0 = 0 then 0 else (u.ofLp 0) ^ (-2 : ℤ))
        ce3CondKernelX ce3CondKernelY ∧
      IsEuclideanKernelRegular 1 epanechnikovKernel counterexampleBandwidth ∧
      HasCompactSupport epanechnikovKernel ∧
      IsContextKernelRegularAt ce3Kernel ce3CondKernel 0 ∧
      IsContextWeightPositiveAt ce3Kernel ce3CondKernel 0 := by
  have hmX : ∀ i, Measurable (ce3X i) := fun i ↦
    measurable_toE₁.comp (measurable_fst.comp (continuous_apply i).measurable)
  have hmY : ∀ i, Measurable (ce3Y i) := fun i ↦
    measurable_ce3RespVal.comp (continuous_apply i).measurable
  have hData : IsDesignSmoothAt (p := 1) ce3Measure ce3X ce3Y (ce3X 0) (ce3Y 0)
      ce3Kernel ce3CondKernel uniformDesignDensity 0 :=
    { measurable_chart := by rw [ce3Kernel_chart]; exact measurable_id
      measurable_X₀ := hmX 0
      measurable_Y₀ := hmY 0
      measurable_X := hmX
      measurable_Y := hmY
      iid_indep := iIndepFun_infinitePi fun _ ↦
        (measurable_toE₁.comp measurable_fst).prodMk measurable_ce3RespVal
      iid_ident := fun i ↦
        { aemeasurable_fst := ((hmX i).prodMk (hmY i)).aemeasurable
          aemeasurable_snd := ((hmX 0).prodMk (hmY 0)).aemeasurable
          map_eq := by
            have hMap (k : ℕ) : ce3Measure.map (fun ω ↦ (ce3X k ω, ce3Y k ω)) =
                ce3StepMeasure.map (fun p ↦ (toE₁ p.1, ce3RespVal p.1 p.2)) := by
              have hC : (fun ω ↦ (ce3X k ω, ce3Y k ω)) =
                  (fun p : ℝ × Bool ↦ (toE₁ p.1, ce3RespVal p.1 p.2)) ∘ (fun ω ↦ ω k) := rfl
              have hmp : Measurable (fun p : ℝ × Bool ↦ (toE₁ p.1, ce3RespVal p.1 p.2)) :=
                (measurable_toE₁.comp measurable_fst).prodMk measurable_ce3RespVal
              have hmk : Measurable (fun ω : ℕ → ℝ × Bool ↦ ω k) :=
                (continuous_apply k).measurable
              rw [hC, ← Measure.map_map hmp hmk, ce3Measure, Measure.infinitePi_map_eval]
            rw [hMap i, hMap 0] }
      hasCondDistrib := ce3_hasCondDistrib
      fZ_nonneg := uniformDesignDensity_nonneg
      measurable_fZ := measurable_uniformDesignDensity
      hasLaw_Z :=
        ⟨Measurable.aemeasurable (by rw [ce3Kernel_chart]; exact measurable_id.comp (hmX 0)),
        by
        rw [ce3Kernel_chart]
        have hm0 : Measurable (fun ω : ℕ → ℝ × Bool ↦ ω 0) := (continuous_apply 0).measurable
        have hComp : (fun ω : ℕ → ℝ × Bool ↦ id (ce3X 0 ω)) =
            toE₁ ∘ Prod.fst ∘ (fun ω ↦ ω 0) := rfl
        rw [hComp, ← Measure.map_map measurable_toE₁ (measurable_fst.comp hm0),
          ← Measure.map_map measurable_fst hm0, ce3Measure, Measure.infinitePi_map_eval,
          ce3StepMeasure]
        rw [show Measure.map Prod.fst ((TauCeti.Probability.uniformMeasure (-1) 1).prod
            ce3BoolMeasure) = ((TauCeti.Probability.uniformMeasure (-1) 1).prod
            ce3BoolMeasure).fst from rfl,
          Measure.fst_prod, map_toE₁_uniformMeasure]⟩
      fZ_pos := by
        rw [ce3Kernel_chart, id_eq, uniformDesignDensity_eq_half (by simp)]
        norm_num
      exists_local_smooth := by
        refine ⟨Metric.ball (0 : E₁) 1, Metric.isOpen_ball,
          by rw [ce3Kernel_chart, id_eq]; exact Metric.mem_ball_self zero_lt_one, ?_, ?_, ?_⟩
        · have hEq : Set.EqOn uniformDesignDensity (fun _ ↦ (1 / 2 : ℝ)) (Metric.ball 0 1) :=
            fun u hu ↦ uniformDesignDensity_eq_half (by simpa [norm_e₁] using hu)
          exact continuousOn_const.congr hEq
        · intro u _
          rw [ce3CondKernel_apply]
          have hEq : (fun xy : E₁ × ℝ ↦ xy.2 * ce3Kernel.contextWeight 0 xy.1) = fun xy ↦ xy.2 := by
            ext xy; simp
          rw [hEq]
          exact (ce3CondKernelY_integrable u measurable_id).comp_snd (μ := Measure.dirac u)
        · have hEq : Set.EqOn (ce3Kernel.smoothedMean ce3CondKernel 0) (fun _ ↦ (1 : ℝ))
              (Metric.ball 0 1) := fun u _ ↦ ce3_smoothedMean u
          exact (contDiffOn_const (c := (1 : ℝ))).congr hEq }
  have hModel : IsObservationRegressionModel ce3Kernel (fun _ : E₁ ↦ ())
      (fun _ _ ↦ 1) (fun u _ ↦ if u.ofLp 0 = 0 then 0 else (u.ofLp 0) ^ (-2 : ℤ))
      ce3CondKernelX ce3CondKernelY :=
    { chart_ae_eq := fun u ↦ by
        simp [ce3CondKernelX, Kernel.deterministic_apply]
      integrable_sq := fun x' ↦ ce3CondKernelY_integrable x' (measurable_id.pow_const 2)
      cond_mean_eq := fun x' ↦ ce3CondKernelY_mean x'
      cond_var_eq := fun x' ↦ by rw [ce3Kernel_chart, id_eq]; exact ce3CondKernelY_var x' }
  have hCtx : IsContextKernelRegularAt ce3Kernel ce3CondKernel 0 :=
    { symm_factor := fun j ↦ Fin.elim0 j
      nonneg_factor := fun j ↦ Fin.elim0 j
      exists_upper_bound := ⟨Fin.elim0, fun j ↦ Fin.elim0 j⟩
      measurable_weight := by
        have hEq : ce3Kernel.contextWeight 0 = fun _ ↦ 1 := by ext u; simp
        rw [hEq]; exact measurable_const
      locally_lipschitz := ⟨0, le_rfl, 1, zero_lt_one, fun u _ ↦ by simp⟩ }
  have hPos : IsContextWeightPositiveAt ce3Kernel ce3CondKernel 0 := by
    rw [isContextWeightPositiveAt_iff_pos, ce3_condWeight]
    exact zero_lt_one
  exact ⟨hData, hModel, ce1_kernel_regular.2, ce1_kernel_regular.1, hCtx, hPos⟩

/-! ### Counterexample 3: Disproof of `L¹`-integrability and Proposition 1 bias rate -/

private lemma ce3_epanechnikov_nonneg (t : E₁) : 0 ≤ epanechnikovKernel t := by
  rw [epanechnikovKernel_apply]
  split_ifs with h
  · have : (t.ofLp 0) ^ 2 ≤ 1 := by nlinarith [abs_le.mp h]
    linarith
  · exact le_rfl

private lemma ce3_epanechnikov_even (t : E₁) :
    epanechnikovKernel (-t) = epanechnikovKernel t := by
  simp [epanechnikovKernel_apply]

private lemma ce3_epanechnikov_integral_one :
    ∫ t : E₁, epanechnikovKernel t = 1 := by
  simp only [epanechnikovKernel_apply]
  rw [integral_e₁ (fun r ↦ if |r| ≤ 1 then (3 / 4 : ℝ) * (1 - r ^ 2) else 0)]
  have hEq : (fun r : ℝ ↦ if |r| ≤ 1 then (3 / 4 : ℝ) * (1 - r ^ 2) else 0) =
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun r ↦ (3 / 4 : ℝ) * (1 - r ^ 2)) := by
    ext r; simp [Set.indicator, abs_le]
  rw [hEq, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hAnt : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (3 / 4 : ℝ) * (t - t ^ 3 / 3))
      ((3 / 4 : ℝ) * (1 - x ^ 2)) x := fun x ↦ by
    have hSub : HasDerivAt (fun t : ℝ ↦ t - t ^ 3 / 3) (1 - (3 : ℕ) * x ^ (3 - 1) / 3) x :=
      (hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)
    refine (hSub.const_mul (3 / 4 : ℝ)).congr_deriv ?_
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hAnt x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

private lemma ce3_epanechnikov_integral_lin :
    ∫ t : E₁, t.ofLp 0 * epanechnikovKernel t = 0 := by
  simp only [epanechnikovKernel_apply]
  rw [integral_e₁ (fun r ↦ r * if |r| ≤ 1 then (3 / 4 : ℝ) * (1 - r ^ 2) else 0)]
  have hOdd : (fun r : ℝ ↦ (-r) * if |-r| ≤ 1 then (3 / 4 : ℝ) * (1 - (-r) ^ 2) else 0) =
      fun r ↦ -(r * if |r| ≤ 1 then (3 / 4 : ℝ) * (1 - r ^ 2) else 0) := by
    ext r; simp [abs_neg]; split_ifs <;> ring
  have hNeg : ∫ r : ℝ, (-r) * (if |-r| ≤ 1 then (3 / 4 : ℝ) * (1 - (-r) ^ 2) else 0) =
      ∫ r : ℝ, r * (if |r| ≤ 1 then (3 / 4 : ℝ) * (1 - r ^ 2) else 0) :=
    integral_neg_eq_self (fun r : ℝ ↦ r * if |r| ≤ 1 then (3 / 4 : ℝ) * (1 - r ^ 2) else 0) volume
  rw [hOdd, integral_neg] at hNeg
  linarith

private lemma ce3_multiIndex_cases (α : MultiIndex 1 1) :
    α = zeroMultiIndex 1 1 ∨ (α ≠ zeroMultiIndex 1 1 ∧ α.exp 0 = 1) := by
  by_cases h0 : α.exp 0 = 0
  · left; ext j; rw [Fin.eq_zero j]; simp [h0]
  · right
    have hle := α.exp_le 0
    refine ⟨fun hEq ↦ h0 (by rw [hEq]; simp), by omega⟩

private lemma ce3_kernelMomentMatrix_col0 (α : MultiIndex 1 1) :
    kernelMomentMatrix 1 1 epanechnikovKernel α (zeroMultiIndex 1 1) =
      if α = zeroMultiIndex 1 1 then 1 else 0 := by
  rw [kernelMomentMatrix_apply]
  rcases ce3_multiIndex_cases α with rfl | ⟨hne, hexp⟩
  · simp only [↓reduceIte, monomialBasis_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton, zeroMultiIndex_exp, pow_zero, mul_one]
    simp_rw [one_mul]
    exact ce3_epanechnikov_integral_one
  · simp only [hne, ↓reduceIte, monomialBasis_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton, zeroMultiIndex_exp, pow_zero, mul_one, hexp, pow_one]
    exact ce3_epanechnikov_integral_lin

private lemma ce3_taylorPolyCoeff_const (α : MultiIndex 1 1) :
    taylorPolyCoeff 1 1 (ce3Kernel.smoothedMean ce3CondKernel 0) 0 α =
      if α = zeroMultiIndex 1 1 then 1 else 0 := by
  have hConst : ce3Kernel.smoothedMean ce3CondKernel 0 = fun _ : E₁ ↦ (1 : ℝ) :=
    funext ce3_smoothedMean
  rw [hConst]
  rcases ce3_multiIndex_cases α with rfl | ⟨hne, hexp⟩
  · simp [taylorPolyCoeff_zero]
  · have hdeg : α.degree = 1 := by
      rw [MultiIndex.degree_def]
      simp [Finset.univ_unique, Fin.default_eq_zero, hexp]
    rw [taylorPolyCoeff_def]
    dsimp only
    generalize hdeg_eq : α.degree = k
    have hk : k = 1 := hdeg_eq.symm.trans hdeg
    subst hk
    simp only [hne, ↓reduceIte, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
    exact Finset.sum_eq_zero fun φ _ ↦ by
      rw [iteratedFDeriv_const_of_ne one_ne_zero]; rfl

private lemma ce3_sampleTaylorVec_eq_zero (n : ℕ) (ω : ℕ → ℝ × Bool) :
    sampleTaylorVec 1 ce3Kernel ce3CondKernel counterexampleBandwidth ce3X 0 n ω = 0 := by
  ext α
  rw [sampleTaylorVec_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
  have hLP : localPoly (ce3Kernel.chart 0) (ce3Kernel.chart (ce3X i ω))
      (taylorPolyCoeff 1 1 (ce3Kernel.smoothedMean ce3CondKernel 0) (ce3Kernel.chart 0)) = 1 := by
    simp only [ce3Kernel_chart, id_eq, localPoly_def, dotProduct]
    have hTerm : ∀ γ : MultiIndex 1 1,
        monomialBasis 1 1 (ce3X i ω - 0) γ *
            taylorPolyCoeff 1 1 (ce3Kernel.smoothedMean ce3CondKernel 0) 0 γ =
          if γ = zeroMultiIndex 1 1 then 1 else 0 := fun γ ↦ by
      rw [ce3_taylorPolyCoeff_const γ]
      split_ifs with h0
      · subst h0; simp
      · simp
    rw [Finset.sum_congr rfl fun γ _ ↦ hTerm γ]
    simp
  rw [ce3_smoothedMean, hLP, sub_self, mul_zero]

private lemma ce3_inv_eff_mulVec_intercept :
    ((ce3Kernel.effectiveDensity ce3CondKernel uniformDesignDensity 0 (ce3Kernel.chart 0) •
        kernelMomentMatrix 1 1 ce3Kernel.baseKernel)⁻¹)ᵀ.mulVec (interceptVec 1 1) =
      fun α ↦ if α = zeroMultiIndex 1 1 then 2 else 0 := by
  have hDens : ce3Kernel.effectiveDensity ce3CondKernel uniformDesignDensity 0 (ce3Kernel.chart 0) =
      1 / 2 := by
    rw [DecomposedKernel.effectiveDensity_apply, ce3Kernel_chart, id_eq, ce3_condWeight, mul_one,
      uniformDesignDensity_eq_half (by simp)]
  set A : Matrix (MultiIndex 1 1) (MultiIndex 1 1) ℝ :=
    (1 / 2 : ℝ) • kernelMomentMatrix 1 1 epanechnikovKernel
  have hSymm : A.IsSymm := (kernelMomentMatrix_isSymm 1 1 epanechnikovKernel).smul (1 / 2 : ℝ)
  have hDetM0 : IsUnit (kernelMomentMatrix 1 1 epanechnikovKernel).det :=
    ce1_kernel_regular.2.isUnit_det_M₀
  have hDetA : IsUnit A.det := by
    rw [show A = (1 / 2 : ℝ) • kernelMomentMatrix 1 1 epanechnikovKernel from rfl,
      Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr (by positivity)).mul hDetM0
  have hMul : A.mulVec (fun α ↦ if α = zeroMultiIndex 1 1 then 2 else 0) = interceptVec 1 1 := by
    ext α
    rw [Matrix.mulVec, dotProduct]
    have hEq : (fun γ : MultiIndex 1 1 ↦
        A α γ * (if γ = zeroMultiIndex 1 1 then (2 : ℝ) else 0)) =
        fun γ ↦ if γ = zeroMultiIndex 1 1 then 2 * A α (zeroMultiIndex 1 1) else 0 := by
      ext γ; split_ifs with h0 <;> simp [h0, mul_comm]
    simp only [hEq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only [A]
    rw [Matrix.smul_apply, smul_eq_mul, ce3_kernelMomentMatrix_col0 α, interceptVec_apply]
    split_ifs <;> norm_num
  rw [hDens, ce3Kernel_baseKernel]
  change (A⁻¹)ᵀ.mulVec (interceptVec 1 1) = _
  rw [Matrix.transpose_nonsing_inv, hSymm.eq]
  calc
    A⁻¹.mulVec (interceptVec 1 1)
      = A⁻¹.mulVec (A.mulVec (fun α ↦ if α = zeroMultiIndex 1 1 then 2 else 0)) := by
          rw [hMul]
    _ = (A⁻¹ * A).mulVec (fun α ↦ if α = zeroMultiIndex 1 1 then 2 else 0) := by
          rw [Matrix.mulVec_mulVec]
    _ = (1 : Matrix _ _ ℝ).mulVec _ := by
          rw [Matrix.nonsing_inv_mul A hDetA]
    _ = _ := Matrix.one_mulVec _

private lemma ce3_linearizedEstimator_eq (n : ℕ) (ω : ℕ → ℝ × Bool) :
    linearizedEstimator 1 ce3Kernel ce3CondKernel uniformDesignDensity
        counterexampleBandwidth ce3X ce3Y 0 n ω =
      1 + 2 * sampleScoreVec 1 ce3Kernel ce3CondKernel counterexampleBandwidth
        ce3X ce3Y 0 n ω (zeroMultiIndex 1 1) := by
  rw [linearizedEstimator_apply, ce3_sampleTaylorVec_eq_zero, add_zero,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ce3_inv_eff_mulVec_intercept,
    ce3_smoothedMean, dotProduct]
  simp

private def ce3LinEvent (k n : ℕ) (ω : ℕ → ℝ × Bool) : Prop :=
  let h := ceScalarBandwidth n
  (ω 0).1 ∈ Set.Ioc (h * (2 : ℝ)⁻¹ ^ (k + 1)) (h * (2 : ℝ)⁻¹ ^ k) ∧
    (∀ i : Fin n, 1 ≤ i.1 → (ω i).1 ∈ Set.Ioc h 1)

private def ce3LinSet (k n : ℕ) : Set (ℕ → ℝ × Bool) :=
  {ω | ce3LinEvent k n ω}

private lemma ce3LinSet_measurable (k n : ℕ) : MeasurableSet (ce3LinSet k n) := by
  set h := ceScalarBandwidth n
  have hEq : ce3LinSet k n =
      ((fun ω : ℕ → ℝ × Bool ↦ (ω 0).1) ⁻¹'
        Set.Ioc (h * (2 : ℝ)⁻¹ ^ (k + 1)) (h * (2 : ℝ)⁻¹ ^ k)) ∩
      (⋂ i : Fin n, if 1 ≤ i.1 then
        (fun ω : ℕ → ℝ × Bool ↦ (ω i).1) ⁻¹' Set.Ioc h 1 else Set.univ) := by
    ext ω
    simp only [ce3LinSet, ce3LinEvent, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, htail⟩
      refine ⟨h0, fun i ↦ ?_⟩
      split_ifs with hi
      · exact htail i hi
      · exact Set.mem_univ _
    · rintro ⟨h0, htail⟩
      refine ⟨h0, fun i hi ↦ ?_⟩
      have h' := htail i
      simpa [hi] using h'
  rw [hEq]
  refine (measurableSet_Ioc.preimage
      (measurable_fst.comp (continuous_apply (0 : ℕ)).measurable)).inter
    (MeasurableSet.iInter fun i ↦ ?_)
  split_ifs
  · exact measurableSet_Ioc.preimage (measurable_fst.comp (continuous_apply i.1).measurable)
  · exact MeasurableSet.univ

private lemma ce3LinSet_pairwise_disjoint (M n : ℕ) :
    Pairwise fun m₁ m₂ : ℕ ↦ Disjoint (ce3LinSet (m₁ + M) n) (ce3LinSet (m₂ + M) n) := by
  intro m₁ m₂ hne
  wlog hlt : m₁ < m₂
  · exact (this M n hne.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)).symm
  refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
  have h1l := h1.1.1
  have h2r := h2.1.2
  have hh : 0 < ceScalarBandwidth n := ceScalarBandwidth_pos n
  have hpow : (2 : ℝ)⁻¹ ^ (m₂ + M) ≤ (2 : ℝ)⁻¹ ^ (m₁ + M + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have hmul : ceScalarBandwidth n * (2 : ℝ)⁻¹ ^ (m₂ + M) ≤
      ceScalarBandwidth n * (2 : ℝ)⁻¹ ^ (m₁ + M + 1) :=
    mul_le_mul_of_nonneg_left hpow hh.le
  linarith

private lemma ce3Measure_ce3LinSet {k n : ℕ} (_hk : 1 ≤ k) (_hn : 1 ≤ n) :
    ce3Measure (ce3LinSet k n) =
      ENNReal.ofReal
        (ceScalarBandwidth n / 2 * (2 : ℝ)⁻¹ ^ (k + 1) *
          ((1 - ceScalarBandwidth n) / 2) ^ (n - 1)) := by
  set h := ceScalarBandwidth n
  have hh_pos : 0 < h := ceScalarBandwidth_pos n
  have hh_lt : h < 1 := ceScalarBandwidth_lt_one n
  let S : Finset ℕ := {0}
  let T : Finset ℕ := Finset.Ico 1 n
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT ↦ by
    simp only [S, T, Finset.mem_singleton, Finset.mem_Ico] at hxS hxT; omega
  have hInd : IndepFun (fun (ω : ℕ → ℝ × Bool) (i : S) ↦ ω i.1)
      (fun (ω : ℕ → ℝ × Bool) (i : T) ↦ ω i.1) ce3Measure :=
    (iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ × Bool → ℝ × Bool))
      (fun _ ↦ measurable_id)).indepFun_finset S T hST fun i ↦ (continuous_apply i).measurable
  let AS : Set (S → ℝ × Bool) :=
    {f | (f ⟨0, by simp [S]⟩).1 ∈ Set.Ioc (h * (2 : ℝ)⁻¹ ^ (k + 1)) (h * (2 : ℝ)⁻¹ ^ k)}
  let AT : Set (T → ℝ × Bool) := Set.univ.pi (fun _ ↦ Set.Ioc h 1 ×ˢ Set.univ)
  have hAS_meas : MeasurableSet AS :=
    measurableSet_Ioc.preimage (measurable_fst.comp (continuous_apply _).measurable)
  have hAT_meas : MeasurableSet AT :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc.prod MeasurableSet.univ
  have hPreEq : ce3LinSet k n =
      ((fun (ω : ℕ → ℝ × Bool) (i : S) ↦ ω i.1) ⁻¹' AS) ∩
      ((fun (ω : ℕ → ℝ × Bool) (i : T) ↦ ω i.1) ⁻¹' AT) := by
    ext ω
    simp only [ce3LinSet, ce3LinEvent, Set.mem_inter_iff, Set.mem_preimage, AS, AT,
      Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, and_true, T]
    constructor
    · rintro ⟨h0, htail⟩
      exact ⟨h0, fun i ↦ htail ⟨i.1, (Finset.mem_Ico.mp i.2).2⟩ (Finset.mem_Ico.mp i.2).1⟩
    · rintro ⟨h0, htail⟩
      exact ⟨h0, fun i hi ↦ htail ⟨i.1, Finset.mem_Ico.mpr ⟨hi, i.2⟩⟩⟩
  rw [hPreEq, hInd.measure_inter_preimage_eq_mul AS AT hAS_meas hAT_meas]
  have hHeadEq :
      ce3Measure ((fun (ω : ℕ → ℝ × Bool) (i : S) ↦ ω i.1) ⁻¹' AS) =
        ENNReal.ofReal (h / 2 * (2 : ℝ)⁻¹ ^ (k + 1)) := by
    have hPre0 : ((fun (ω : ℕ → ℝ × Bool) (i : S) ↦ ω i.1) ⁻¹' AS) =
        (fun ω ↦ ω 0) ⁻¹' (Set.Ioc (h * (2 : ℝ)⁻¹ ^ (k + 1)) (h * (2 : ℝ)⁻¹ ^ k) ×ˢ Set.univ) := by
      ext ω; simp [AS]
    rw [hPre0, ← Measure.map_apply (continuous_apply (0 : ℕ)).measurable
        (measurableSet_Ioc.prod MeasurableSet.univ),
      ce3Measure, Measure.infinitePi_map_eval, ce3StepMeasure, Measure.prod_prod, measure_univ,
      mul_one]
    have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have h0_nn : 0 ≤ h * (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
    have ha : -1 ≤ h * (2 : ℝ)⁻¹ ^ (k + 1) := by linarith
    have hb : h * (2 : ℝ)⁻¹ ^ k ≤ 1 := by
      calc
        h * (2 : ℝ)⁻¹ ^ k ≤ h * 1 := mul_le_mul_of_nonneg_left hpow_le hh_pos.le
        _ = h := mul_one h
        _ ≤ 1 := hh_lt.le
    rw [uniformMeasure_sub_interval ha hb]
    congr 1
    have hpow : (2 : ℝ)⁻¹ ^ k = 2 * (2 : ℝ)⁻¹ ^ (k + 1) := by rw [pow_succ]; ring
    rw [hpow]; ring
  have hTailEq :
      ce3Measure ((fun (ω : ℕ → ℝ × Bool) (i : T) ↦ ω i.1) ⁻¹' AT) =
        ENNReal.ofReal (((1 - h) / 2) ^ (n - 1)) := by
    have hPiSet : ((fun (ω : ℕ → ℝ × Bool) (i : T) ↦ ω i.1) ⁻¹' AT) =
        Set.pi T (fun _ ↦ Set.Ioc h 1 ×ˢ Set.univ) := by
      ext ω; simp [AT, T]
    rw [hPiSet, ce3Measure, Measure.infinitePi_pi (fun _ ↦ ce3StepMeasure)
        fun _ _ ↦ measurableSet_Ioc.prod MeasurableSet.univ,
      Finset.prod_const, Nat.card_Ico]
    have hStep : ce3StepMeasure (Set.Ioc h 1 ×ˢ Set.univ) = ENNReal.ofReal ((1 - h) / 2) := by
      rw [ce3StepMeasure, Measure.prod_prod, measure_univ, mul_one]
      exact uniformMeasure_sub_interval (by linarith) le_rfl
    rw [hStep, ENNReal.ofReal_pow (by linarith)]
  rw [hHeadEq, hTailEq, ← ENNReal.ofReal_mul (by positivity)]

private lemma ce3_on_linSet {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {ω : ℕ → ℝ × Bool}
    (hω : ω ∈ ce3LinSet k n) :
    (9 : ℝ) / (8 * (n : ℝ) * ceScalarBandwidth n ^ 2) * (2 : ℝ) ^ k - 1 ≤
      |linearizedEstimator 1 ce3Kernel ce3CondKernel uniformDesignDensity
          counterexampleBandwidth ce3X ce3Y 0 n ω| := by
  rcases hω with ⟨h0, htail⟩
  set h := ceScalarBandwidth n
  have hh_pos : 0 < h := ceScalarBandwidth_pos n
  have hInvH : (counterexampleBandwidth n)⁻¹ = h⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [counterexampleBandwidth_eq, smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hh_pos.ne',
      one_smul]
  have hArg (i : Fin n) :
      applyMatrix (counterexampleBandwidth n)⁻¹ (ce3Kernel.chart (ce3X i ω) - ce3Kernel.chart 0) =
        toE₁ ((ω i).1 / h) := by
    simp only [ce3Kernel_chart, id_eq, sub_zero]
    rw [hInvH, applyMatrix_smul_one]
    ext j; rw [Fin.eq_zero j]
    simp [ce3X, toE₁_ofLp, div_eq_inv_mul]
  have h0_pos : 0 < (ω 0).1 := lt_of_le_of_lt (by positivity) h0.1
  have h0_le : (ω 0).1 ≤ h / 2 := by
    have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hk
    calc
      (ω 0).1 ≤ h * (2 : ℝ)⁻¹ ^ k := h0.2
      _ ≤ h * (2 : ℝ)⁻¹ ^ 1 := mul_le_mul_of_nonneg_left hpow hh_pos.le
      _ = h / 2 := by ring
  have hk0_ge : (9 / 16 : ℝ) ≤ epanechnikovKernel (toE₁ ((ω 0).1 / h)) := by
    have ht_le : |(ω 0).1 / h| ≤ 1 / 2 := by
      rw [abs_of_pos (div_pos h0_pos hh_pos), div_le_iff₀ hh_pos]
      linarith
    rw [epanechnikovKernel_apply, toE₁_ofLp,
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (by linarith))]
    have hsq : ((ω 0).1 / h) ^ 2 ≤ 1 / 4 := by
      nlinarith [abs_le.mp ht_le]
    linarith
  have hTailZero : ∀ i : Fin n, 1 ≤ i.1 →
      epanechnikovKernel (toE₁ ((ω i).1 / h)) = 0 := by
    intro i hi
    have hgt1 : 1 < (ω i).1 / h := (one_lt_div hh_pos).mpr (htail i hi).1
    rw [epanechnikovKernel_apply, toE₁_ofLp]
    exact ite_eq_right_iff.mpr fun hle ↦
      False.elim (not_le_of_gt (lt_of_lt_of_le hgt1 (le_abs_self _)) hle)
  have hSum1 :
      sampleScoreVec 1 ce3Kernel ce3CondKernel counterexampleBandwidth ce3X ce3Y 0 n ω
          (zeroMultiIndex 1 1) =
        ((n : ℝ) * |h|)⁻¹ *
          (epanechnikovKernel (toE₁ ((ω 0).1 / h)) * (ce3Y 0 ω - 1)) := by
    rw [sampleScoreVec_apply, counterexampleBandwidth_det]
    congr 1
    have hSumFun : ∀ f : Fin n → ℝ, (∀ i : Fin n, 1 ≤ i.1 → f i = 0) →
        ∑ i : Fin n, f i = f ⟨0, hn⟩ := by
      intro f hf
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨0, hn⟩), Finset.sum_eq_zero,
        add_zero]
      intro i hi
      have hi0 : i.1 ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0')
      exact hf i (by omega)
    rw [hSumFun]
    · rw [ce3Kernel_baseKernel, ce3Kernel_contextWeight, hArg ⟨0, hn⟩, ce3_smoothedMean]
      simp [monomialBasis_zero_index]
    · intro i hi
      rw [ce3Kernel_baseKernel, ce3Kernel_contextWeight, hArg i, hTailZero i hi]
      simp
  have hY0_abs : (2 : ℝ) ^ k / h ≤ |ce3Y 0 ω - 1| := by
    have hne : (ω 0).1 ≠ 0 := h0_pos.ne'
    have hEq : ce3Y 0 ω - 1 = (if (ω 0).2 then (1 : ℝ) else -1) * |(ω 0).1|⁻¹ := by
      simp [ce3Y, ce3RespVal, hne]
    rw [hEq, abs_mul]
    have hs : |(if (ω 0).2 then (1 : ℝ) else -1)| = 1 := by cases (ω 0).2 <;> norm_num
    rw [hs, one_mul, abs_inv, abs_abs, abs_of_pos h0_pos, inv_eq_one_div,
      div_le_div_iff₀ hh_pos h0_pos, one_mul]
    calc
      (2 : ℝ) ^ k * (ω 0).1 ≤ (2 : ℝ) ^ k * (h * (2 : ℝ)⁻¹ ^ k) :=
        mul_le_mul_of_nonneg_left h0.2 (by positivity)
      _ = h * ((2 : ℝ) * (2 : ℝ)⁻¹) ^ k := by rw [mul_pow]; ring
      _ = h := by rw [mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
  rw [ce3_linearizedEstimator_eq, hSum1]
  have hTri :
      |2 * (((n : ℝ) * |h|)⁻¹ *
          (epanechnikovKernel (toE₁ ((ω 0).1 / h)) * (ce3Y 0 ω - 1)))| - 1 ≤
        |1 + 2 * (((n : ℝ) * |h|)⁻¹ *
          (epanechnikovKernel (toE₁ ((ω 0).1 / h)) * (ce3Y 0 ω - 1)))| := by
    have hAdd := abs_add_le
      (1 + 2 * (((n : ℝ) * |h|)⁻¹ * (epanechnikovKernel (toE₁ ((ω 0).1 / h)) * (ce3Y 0 ω - 1))))
      (-1)
    rw [show 1 + 2 * (((n : ℝ) * |h|)⁻¹ *
        (epanechnikovKernel (toE₁ ((ω 0).1 / h)) * (ce3Y 0 ω - 1))) + -1 =
      2 * (((n : ℝ) * |h|)⁻¹ *
        (epanechnikovKernel (toE₁ ((ω 0).1 / h)) * (ce3Y 0 ω - 1))) by ring,
      abs_neg, abs_one] at hAdd
    linarith
  refine le_trans ?_ hTri
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
    abs_of_pos (inv_pos.mpr (mul_pos (by positivity) (abs_pos.mpr hh_pos.ne'))),
    abs_of_pos hh_pos,
    abs_of_pos (lt_of_lt_of_le (by norm_num) hk0_ge)]
  have hProd :
      (9 / 16 : ℝ) * ((2 : ℝ) ^ k / h) ≤
        epanechnikovKernel (toE₁ ((ω 0).1 / h)) * |ce3Y 0 ω - 1| :=
    mul_le_mul hk0_ge hY0_abs (by positivity) (by positivity)
  have hMul := mul_le_mul_of_nonneg_left hProd
    (mul_nonneg zero_le_two (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) hh_pos.le)))
  have hEqLhs : 2 * ((n : ℝ) * h)⁻¹ * ((9 / 16 : ℝ) * ((2 : ℝ) ^ k / h)) =
      (9 : ℝ) / (8 * (n : ℝ) * h ^ 2) * (2 : ℝ) ^ k := by
    field_simp [hh_pos.ne', (show (n : ℝ) ≠ 0 by positivity)]
    ring
  linarith

private lemma ce3_lintegral_linearized_top {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ ω, ‖linearizedEstimator 1 ce3Kernel ce3CondKernel uniformDesignDensity
        counterexampleBandwidth ce3X ce3Y 0 n ω‖ₑ ∂ce3Measure = ⊤ := by
  set h := ceScalarBandwidth n
  have hh_pos : 0 < h := ceScalarBandwidth_pos n
  have hh_lt : h < 1 := ceScalarBandwidth_lt_one n
  obtain ⟨M, hM⟩ := exists_nat_gt ((16 : ℝ) * (n : ℝ) * h ^ 2 / 9)
  let M₀ : ℕ := max 1 M
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left 1 M
  have hM₀_gt : (16 : ℝ) * (n : ℝ) * h ^ 2 / 9 < (2 : ℝ) ^ M₀ := by
    have hN : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
    have hpow : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ M₀ :=
      pow_le_pow_right₀ one_le_two (le_max_right 1 M)
    linarith
  let c : ℝ := 9 / (64 * (n : ℝ) * h) * ((1 - h) / 2) ^ (n - 1)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hEach : ∀ m : ℕ,
      ENNReal.ofReal c ≤ ∫⁻ ω in ce3LinSet (m + M₀) n,
        ‖linearizedEstimator 1 ce3Kernel ce3CondKernel uniformDesignDensity
          counterexampleBandwidth ce3X ce3Y 0 n ω‖ₑ ∂ce3Measure := by
    intro m
    have hpow_ge : (16 : ℝ) * (n : ℝ) * h ^ 2 / 9 < (2 : ℝ) ^ (m + M₀) :=
      lt_of_lt_of_le hM₀_gt (pow_le_pow_right₀ one_le_two (Nat.le_add_left M₀ m))
    have hHalf : 1 ≤ (9 : ℝ) / (16 * (n : ℝ) * h ^ 2) * (2 : ℝ) ^ (m + M₀) := by
      have hden : 0 < 16 * (n : ℝ) * h ^ 2 := by positivity
      rw [div_mul_eq_mul_div, one_le_div hden]
      have : (16 * (n : ℝ) * h ^ 2 / 9) * 9 < (2 : ℝ) ^ (m + M₀) * 9 :=
        mul_lt_mul_of_pos_right hpow_ge (by norm_num)
      linarith
    have hLow : ∀ ω ∈ ce3LinSet (m + M₀) n,
        ENNReal.ofReal ((9 : ℝ) / (16 * (n : ℝ) * h ^ 2) * (2 : ℝ) ^ (m + M₀)) ≤
          ‖linearizedEstimator 1 ce3Kernel ce3CondKernel uniformDesignDensity
            counterexampleBandwidth ce3X ce3Y 0 n ω‖ₑ := by
      intro ω hω
      have hOn := ce3_on_linSet (by omega : 1 ≤ m + M₀) hn hω
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (by
        have hEq : (9 : ℝ) / (8 * (n : ℝ) * h ^ 2) * (2 : ℝ) ^ (m + M₀) - 1 =
            ((9 : ℝ) / (16 * (n : ℝ) * h ^ 2) * (2 : ℝ) ^ (m + M₀) - 1) +
              (9 : ℝ) / (16 * (n : ℝ) * h ^ 2) * (2 : ℝ) ^ (m + M₀) := by ring
        linarith)
    have hIntLe := setLIntegral_mono' (μ := ce3Measure) (ce3LinSet_measurable (m + M₀) n) hLow
    rw [setLIntegral_const, ce3Measure_ce3LinSet (by omega) hn] at hIntLe
    refine le_trans (le_of_eq ?_) hIntLe
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow : (2 : ℝ) ^ (m + M₀) * (2 : ℝ)⁻¹ ^ (m + M₀ + 1) = 1 / 2 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
      norm_num
    calc
      c = 9 / (64 * (n : ℝ) * h) * ((1 - h) / 2) ^ (n - 1) := rfl
      _ = (9 / (16 * (n : ℝ) * h ^ 2) * (2 : ℝ) ^ (m + M₀)) *
            (h / 2 * (2 : ℝ)⁻¹ ^ (m + M₀ + 1) * ((1 - h) / 2) ^ (n - 1)) := by
          have h1 : (2 : ℝ) ^ (m + M₀) * (2 : ℝ)⁻¹ ^ (m + M₀ + 1) = 1 / 2 := hpow
          calc
            9 / (64 * (n : ℝ) * h) * ((1 - h) / 2) ^ (n - 1)
              = 9 / (16 * (n : ℝ) * h ^ 2) * (h / 2) * (1 / 2) * ((1 - h) / 2) ^ (n - 1) := by
                  field_simp [hh_pos.ne', (show (n : ℝ) ≠ 0 by positivity)]; ring
            _ = _ := by rw [← h1]; ring
  have hUnion :
      ∫⁻ ω in ⋃ m : ℕ, ce3LinSet (m + M₀) n,
          ‖linearizedEstimator 1 ce3Kernel ce3CondKernel uniformDesignDensity
            counterexampleBandwidth ce3X ce3Y 0 n ω‖ₑ ∂ce3Measure ≤
        ∫⁻ ω, ‖linearizedEstimator 1 ce3Kernel ce3CondKernel uniformDesignDensity
          counterexampleBandwidth ce3X ce3Y 0 n ω‖ₑ ∂ce3Measure :=
    setLIntegral_le_lintegral _ _
  rw [lintegral_iUnion (fun m ↦ ce3LinSet_measurable (m + M₀) n)
    (ce3LinSet_pairwise_disjoint M₀ n)] at hUnion
  have hTop : (⊤ : ℝ≥0∞) ≤
      ∑' m : ℕ, ∫⁻ ω in ce3LinSet (m + M₀) n,
        ‖linearizedEstimator 1 ce3Kernel ce3CondKernel uniformDesignDensity
          counterexampleBandwidth ce3X ce3Y 0 n ω‖ₑ ∂ce3Measure :=
    (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ)
      (ENNReal.ofReal_pos.mpr hc_pos).ne').symm.trans_le (tsum_le_tsum hEach)
  exact top_unique (hTop.trans hUnion)

/-- For every `n ≥ 1`, `linearizedEstimator` fails to be `L¹`-integrable on Counterexample 3. -/
theorem ce3_not_integrable_linearizedEstimator (n : ℕ) (hn : 1 ≤ n) :
    ¬ Integrable (linearizedEstimator 1 ce3Kernel ce3CondKernel uniformDesignDensity
      counterexampleBandwidth ce3X ce3Y 0 n) ce3Measure := by
  intro hInt
  have hFin := hInt.hasFiniteIntegral
  rw [HasFiniteIntegral, ce3_lintegral_linearized_top hn] at hFin
  exact lt_irrefl _ hFin

/-! ### Disproof of `L¹`-integrability for `sampleEstimator` on Counterexample 3 -/

private def ce3SampEvent (k n : ℕ) (ω : ℕ → ℝ × Bool) : Prop :=
  let h := ceScalarBandwidth n
  (ω 0).1 ∈ Set.Ioc (h * (2 : ℝ)⁻¹ ^ (k + 1)) (h * (2 : ℝ)⁻¹ ^ k) ∧
    (ω 1).1 ∈ Set.Icc (h / 2) (3 * h / 4) ∧
    (∀ i : Fin n, 2 ≤ i.1 → (ω i).1 ∈ Set.Ioc h 1)

private def ce3SampSet (k n : ℕ) : Set (ℕ → ℝ × Bool) :=
  {ω | ce3SampEvent k n ω}

private lemma ce3SampSet_measurable (k n : ℕ) : MeasurableSet (ce3SampSet k n) := by
  set h := ceScalarBandwidth n
  have hEq : ce3SampSet k n =
      ((fun ω : ℕ → ℝ × Bool ↦ (ω 0).1) ⁻¹'
        Set.Ioc (h * (2 : ℝ)⁻¹ ^ (k + 1)) (h * (2 : ℝ)⁻¹ ^ k)) ∩
      (((fun ω : ℕ → ℝ × Bool ↦ (ω 1).1) ⁻¹' Set.Icc (h / 2) (3 * h / 4)) ∩
      (⋂ i : Fin n, if 2 ≤ i.1 then
        (fun ω : ℕ → ℝ × Bool ↦ (ω i).1) ⁻¹' Set.Ioc h 1 else Set.univ)) := by
    ext ω
    simp only [ce3SampSet, ce3SampEvent, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, h1, htail⟩
      refine ⟨h0, h1, fun i ↦ ?_⟩
      split_ifs with hi
      · exact htail i hi
      · exact Set.mem_univ _
    · rintro ⟨h0, h1, htail⟩
      refine ⟨h0, h1, fun i hi ↦ ?_⟩
      have h' := htail i
      simpa [hi] using h'
  rw [hEq]
  refine (measurableSet_Ioc.preimage
      (measurable_fst.comp (continuous_apply (0 : ℕ)).measurable)).inter
    ((measurableSet_Icc.preimage
      (measurable_fst.comp (continuous_apply (1 : ℕ)).measurable)).inter
    (MeasurableSet.iInter fun i ↦ ?_))
  split_ifs
  · exact measurableSet_Ioc.preimage (measurable_fst.comp (continuous_apply i.1).measurable)
  · exact MeasurableSet.univ

private lemma ce3SampSet_pairwise_disjoint (M n : ℕ) :
    Pairwise fun m₁ m₂ : ℕ ↦ Disjoint (ce3SampSet (m₁ + M) n) (ce3SampSet (m₂ + M) n) := by
  intro m₁ m₂ hne
  wlog hlt : m₁ < m₂
  · exact (this M n hne.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)).symm
  refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
  have h1l := h1.1.1
  have h2r := h2.1.2
  have hh : 0 < ceScalarBandwidth n := ceScalarBandwidth_pos n
  have hpow : (2 : ℝ)⁻¹ ^ (m₂ + M) ≤ (2 : ℝ)⁻¹ ^ (m₁ + M + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have hmul : ceScalarBandwidth n * (2 : ℝ)⁻¹ ^ (m₂ + M) ≤
      ceScalarBandwidth n * (2 : ℝ)⁻¹ ^ (m₁ + M + 1) :=
    mul_le_mul_of_nonneg_left hpow hh.le
  linarith

private lemma ce3Measure_ce3SampSet {k n : ℕ} (_hk : 2 ≤ k) (_hn : 2 ≤ n) :
    ce3Measure (ce3SampSet k n) =
      ENNReal.ofReal
        (ceScalarBandwidth n ^ 2 / 16 * (2 : ℝ)⁻¹ ^ (k + 1) *
          ((1 - ceScalarBandwidth n) / 2) ^ (n - 2)) := by
  set h := ceScalarBandwidth n
  have hh_pos : 0 < h := ceScalarBandwidth_pos n
  have hh_lt : h < 1 := ceScalarBandwidth_lt_one n
  let S : Finset ℕ := {0, 1}
  let T : Finset ℕ := Finset.Ico 2 n
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT ↦ by
    simp only [S, T, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hxS hxT; omega
  have hInd : IndepFun (fun (ω : ℕ → ℝ × Bool) (i : S) ↦ ω i.1)
      (fun (ω : ℕ → ℝ × Bool) (i : T) ↦ ω i.1) ce3Measure :=
    (iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ × Bool → ℝ × Bool))
      (fun _ ↦ measurable_id)).indepFun_finset S T hST fun i ↦ (continuous_apply i).measurable
  let AS : Set (S → ℝ × Bool) :=
    {f | (f ⟨0, by simp [S]⟩).1 ∈ Set.Ioc (h * (2 : ℝ)⁻¹ ^ (k + 1)) (h * (2 : ℝ)⁻¹ ^ k) ∧
      (f ⟨1, by simp [S]⟩).1 ∈ Set.Icc (h / 2) (3 * h / 4)}
  let AT : Set (T → ℝ × Bool) := Set.univ.pi (fun _ ↦ Set.Ioc h 1 ×ˢ Set.univ)
  have hAS_meas : MeasurableSet AS :=
    (measurableSet_Ioc.preimage
        (measurable_fst.comp (continuous_apply (⟨0, by simp [S]⟩ : S)).measurable)).inter
      (measurableSet_Icc.preimage
        (measurable_fst.comp (continuous_apply (⟨1, by simp [S]⟩ : S)).measurable))
  have hAT_meas : MeasurableSet AT :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc.prod MeasurableSet.univ
  have hPreEq : ce3SampSet k n =
      ((fun (ω : ℕ → ℝ × Bool) (i : S) ↦ ω i.1) ⁻¹' AS) ∩
      ((fun (ω : ℕ → ℝ × Bool) (i : T) ↦ ω i.1) ⁻¹' AT) := by
    ext ω
    simp only [ce3SampSet, ce3SampEvent, Set.mem_inter_iff, Set.mem_preimage, AS, AT,
      Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, and_true, T]
    constructor
    · rintro ⟨h0, h1, htail⟩
      exact ⟨⟨h0, h1⟩, fun i ↦ htail ⟨i.1, (Finset.mem_Ico.mp i.2).2⟩ (Finset.mem_Ico.mp i.2).1⟩
    · rintro ⟨⟨h0, h1⟩, htail⟩
      exact ⟨h0, h1, fun i hi ↦ htail ⟨i.1, Finset.mem_Ico.mpr ⟨hi, i.2⟩⟩⟩
  rw [hPreEq, hInd.measure_inter_preimage_eq_mul AS AT hAS_meas hAT_meas]
  have hHeadEq :
      ce3Measure ((fun (ω : ℕ → ℝ × Bool) (i : S) ↦ ω i.1) ⁻¹' AS) =
        ENNReal.ofReal (h ^ 2 / 16 * (2 : ℝ)⁻¹ ^ (k + 1)) := by
    let I₀ : Set (ℝ × Bool) := Set.Ioc (h * (2 : ℝ)⁻¹ ^ (k + 1)) (h * (2 : ℝ)⁻¹ ^ k) ×ˢ Set.univ
    let I₁ : Set (ℝ × Bool) := Set.Icc (h / 2) (3 * h / 4) ×ˢ Set.univ
    have hI0_meas : MeasurableSet I₀ := measurableSet_Ioc.prod MeasurableSet.univ
    have hI1_meas : MeasurableSet I₁ := measurableSet_Icc.prod MeasurableSet.univ
    have hPre01 : ((fun (ω : ℕ → ℝ × Bool) (i : S) ↦ ω i.1) ⁻¹' AS) =
        (fun ω ↦ (ω 0, ω 1)) ⁻¹' (I₀ ×ˢ I₁) := by
      ext ω; simp [AS, I₀, I₁]
    rw [hPre01, ← Measure.map_apply ((continuous_apply (0 : ℕ)).measurable.prodMk
        (continuous_apply (1 : ℕ)).measurable) (hI0_meas.prod hI1_meas),
      ce3Measure, Measure.infinitePi_map_eval_prod (by decide : (0 : ℕ) ≠ 1),
      Measure.prod_prod]
    have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hI0 : ce3StepMeasure I₀ = ENNReal.ofReal (h / 2 * (2 : ℝ)⁻¹ ^ (k + 1)) := by
      have h0_nn : 0 ≤ h * (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
      rw [ce3StepMeasure, Measure.prod_prod, measure_univ, mul_one,
        uniformMeasure_sub_interval (by linarith)
          (by calc h * (2 : ℝ)⁻¹ ^ k ≤ h * 1 := mul_le_mul_of_nonneg_left hpow_le hh_pos.le
            _ = h := mul_one h
            _ ≤ 1 := hh_lt.le)]
      congr 1
      have hpow : (2 : ℝ)⁻¹ ^ k = 2 * (2 : ℝ)⁻¹ ^ (k + 1) := by rw [pow_succ]; ring
      rw [hpow]; ring
    have hI1 : ce3StepMeasure I₁ = ENNReal.ofReal (h / 8) := by
      rw [ce3StepMeasure, Measure.prod_prod, measure_univ, mul_one,
        TauCeti.Probability.uniformMeasure_apply]
      have hinter :
          Set.Icc (h / 2) (3 * h / 4) ∩ Set.Ioc (-1 : ℝ) 1 = Set.Icc (h / 2) (3 * h / 4) :=
        Set.inter_eq_left.mpr fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [hinter, Real.volume_Icc, show (1 : ℝ) - (-1) = 2 by norm_num,
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    rw [hI0, hI1, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hTailEq :
      ce3Measure ((fun (ω : ℕ → ℝ × Bool) (i : T) ↦ ω i.1) ⁻¹' AT) =
        ENNReal.ofReal (((1 - h) / 2) ^ (n - 2)) := by
    have hPiSet : ((fun (ω : ℕ → ℝ × Bool) (i : T) ↦ ω i.1) ⁻¹' AT) =
        Set.pi T (fun _ ↦ Set.Ioc h 1 ×ˢ Set.univ) := by
      ext ω; simp [AT, T]
    rw [hPiSet, ce3Measure, Measure.infinitePi_pi (fun _ ↦ ce3StepMeasure)
        fun _ _ ↦ measurableSet_Ioc.prod MeasurableSet.univ,
      Finset.prod_const, Nat.card_Ico]
    have hStep : ce3StepMeasure (Set.Ioc h 1 ×ˢ Set.univ) = ENNReal.ofReal ((1 - h) / 2) := by
      rw [ce3StepMeasure, Measure.prod_prod, measure_univ, mul_one]
      exact uniformMeasure_sub_interval (by linarith) le_rfl
    rw [hStep, ENNReal.ofReal_pow (by linarith)]
  rw [hHeadEq, hTailEq, ← ENNReal.ofReal_mul (by positivity)]

private def ce3MultiIndexEquivFin2 : MultiIndex 1 1 ≃ Fin 2 where
  toFun α := ⟨α.exp 0, Nat.lt_succ_of_le (α.exp_le 0)⟩
  invFun k := ⟨fun _ ↦ k.1, by simp [Nat.le_of_lt_succ k.2]⟩
  left_inv α := by ext j; rw [Fin.eq_zero j]
  right_inv k := by ext; rfl

private lemma ce3_on_sampSet {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) {ω : ℕ → ℝ × Bool}
    (hω : ω ∈ ce3SampSet k n) :
    IsUnit (ce3Kernel.localGram 1 (counterexampleBandwidth n) 0 (fun i : Fin n ↦ ce3X i ω)).det ∧
      (2 : ℝ) / (3 * ceScalarBandwidth n) * (2 : ℝ) ^ k -
          (5 / 3 + 2 / ceScalarBandwidth n) ≤
        |sampleEstimator 1 ce3Kernel counterexampleBandwidth ce3X ce3Y 0 n ω| := by
  rcases hω with ⟨h0, h1, htail⟩
  set h := ceScalarBandwidth n
  have hh_pos : 0 < h := ceScalarBandwidth_pos n
  set t0 : ℝ := (ω 0).1 / h
  set t1 : ℝ := (ω 1).1 / h
  have h0_pos : 0 < (ω 0).1 := lt_of_le_of_lt (by positivity) h0.1
  have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ 1 / 4 := by
    have : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hk
    linarith [show (2 : ℝ)⁻¹ ^ 2 = 1 / 4 by norm_num]
  have ht0_mem : t0 ∈ Set.Ioc (0 : ℝ) (1 / 4) := by
    refine ⟨div_pos h0_pos hh_pos, ?_⟩
    rw [div_le_iff₀ hh_pos]
    calc
      (ω 0).1 ≤ h * (2 : ℝ)⁻¹ ^ k := h0.2
      _ ≤ h * (1 / 4) := mul_le_mul_of_nonneg_left hpow_le hh_pos.le
      _ = 1 / 4 * h := by ring
  have ht1_mem : t1 ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) := by
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hh_pos]; linarith [h1.1]
    · rw [div_le_iff₀ hh_pos]; linarith [h1.2]
  have hgap_pos : 0 < t1 - t0 := by linarith [ht0_mem.2, ht1_mem.1]
  have hInvH : (counterexampleBandwidth n)⁻¹ = h⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [counterexampleBandwidth_eq, smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hh_pos.ne',
      one_smul]
  have hArg (i : Fin n) :
      applyMatrix (counterexampleBandwidth n)⁻¹ (ce3Kernel.chart (ce3X i ω) - ce3Kernel.chart 0) =
        toE₁ ((ω i).1 / h) := by
    simp only [ce3Kernel_chart, id_eq, sub_zero]
    rw [hInvH, applyMatrix_smul_one]
    ext j; rw [Fin.eq_zero j]
    simp [ce3X, toE₁_ofLp, div_eq_inv_mul]
  have hk0_pos : 0 < epanechnikovKernel (toE₁ t0) := by
    rw [epanechnikovKernel_apply, toE₁_ofLp,
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (abs_le.mpr
        ⟨by linarith [ht0_mem.1], by linarith [ht0_mem.2]⟩))]
    nlinarith [ht0_mem.1, ht0_mem.2]
  have hk1_pos : 0 < epanechnikovKernel (toE₁ t1) := by
    rw [epanechnikovKernel_apply, toE₁_ofLp,
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (abs_le.mpr
        ⟨by linarith [ht1_mem.1], by linarith [ht1_mem.2]⟩))]
    nlinarith [ht1_mem.1, ht1_mem.2]
  have hTailZero : ∀ i : Fin n, 2 ≤ i.1 →
      epanechnikovKernel (toE₁ ((ω i).1 / h)) = 0 := by
    intro i hi
    have hgt1 : 1 < (ω i).1 / h := (one_lt_div hh_pos).mpr (htail i hi).1
    rw [epanechnikovKernel_apply, toE₁_ofLp]
    exact ite_eq_right_iff.mpr fun hle ↦
      False.elim (not_le_of_gt (lt_of_lt_of_le hgt1 (le_abs_self _)) hle)
  set Xω : Fin n → E₁ := fun i ↦ ce3X i ω
  set Yω : Fin n → ℝ := fun i ↦ ce3Y i ω
  have hDetS : IsUnit (ce3Kernel.scaledMomentMatrix 1 (counterexampleBandwidth n) 0 Xω).det := by
    let e := ce3MultiIndexEquivFin2
    rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]
    set S := ce3Kernel.scaledMomentMatrix 1 (counterexampleBandwidth n) 0 Xω
    have hEntry (a b : Fin 2) :
        S.reindex e e a b = ((n : ℝ) * |h|)⁻¹ *
          (epanechnikovKernel (toE₁ t0) * t0 ^ a.1 * t0 ^ b.1 +
            epanechnikovKernel (toE₁ t1) * t1 ^ a.1 * t1 ^ b.1) := by
      rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      dsimp only [S]
      rw [DecomposedKernel.scaledMomentMatrix_apply, counterexampleBandwidth_det]
      congr 1
      have hSum2 : ∀ f : Fin n → ℝ, (∀ i : Fin n, 2 ≤ i.1 → f i = 0) →
          ∑ i : Fin n, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
        intro f hf
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨0, by omega⟩)]
        have hmem1 : (⟨1, by omega⟩ : Fin n) ∈ Finset.univ.erase ⟨0, by omega⟩ := by
          simp [Fin.ext_iff]
        rw [← Finset.add_sum_erase _ f hmem1, Finset.sum_eq_zero, add_zero]
        intro i hi
        have hi0 : i.1 ≠ 0 := fun h0' ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h0')
        have hi1 : i.1 ≠ 1 := fun h1' ↦
          (Finset.mem_erase.mp hi).1 (Fin.ext h1')
        exact hf i (by omega)
      rw [hSum2]
      · dsimp only [Xω]
        rw [ce3Kernel_baseKernel, ce3Kernel_contextWeight, ce3Kernel_contextWeight,
          hArg ⟨0, by omega⟩, hArg ⟨1, by omega⟩]
        simp only [mul_one, monomialBasis_apply, Finset.univ_unique, Fin.default_eq_zero,
          Finset.prod_singleton, toE₁_ofLp]
        rfl
      · intro i hi
        dsimp only [Xω]
        rw [ce3Kernel_baseKernel, ce3Kernel_contextWeight, hArg i, hTailZero i hi, zero_mul,
          zero_mul, zero_mul]
    rw [hEntry 0 0, hEntry 0 1, hEntry 1 0, hEntry 1 1]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one]
    have hc_pos : 0 < ((n : ℝ) * |h|)⁻¹ := by positivity
    have hVal :
        ((n : ℝ) * |h|)⁻¹ * (epanechnikovKernel (toE₁ t0) + epanechnikovKernel (toE₁ t1)) *
            (((n : ℝ) * |h|)⁻¹ * (epanechnikovKernel (toE₁ t0) * t0 * t0 +
              epanechnikovKernel (toE₁ t1) * t1 * t1)) -
          ((n : ℝ) * |h|)⁻¹ * (epanechnikovKernel (toE₁ t0) * t0 +
            epanechnikovKernel (toE₁ t1) * t1) *
            (((n : ℝ) * |h|)⁻¹ * (epanechnikovKernel (toE₁ t0) * t0 +
              epanechnikovKernel (toE₁ t1) * t1)) =
        ((n : ℝ) * |h|)⁻¹ ^ 2 * epanechnikovKernel (toE₁ t0) *
          epanechnikovKernel (toE₁ t1) * (t1 - t0) ^ 2 := by ring
    rw [hVal]
    refine isUnit_iff_ne_zero.mpr (ne_of_gt ?_)
    exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos hc_pos) hk0_pos) hk1_pos)
      (sq_pos_of_pos hgap_pos)
  have hBaseEven : ∀ t : E₁, ce3Kernel.baseKernel (-t) = ce3Kernel.baseKernel t := fun t ↦ by
    rw [ce3Kernel_baseKernel]; exact ce3_epanechnikov_even t
  have hDetG : IsUnit (ce3Kernel.localGram 1 (counterexampleBandwidth n) 0 Xω).det :=
    (ce3Kernel.isUnit_localGram_iff_scaledMomentMatrix 1 hBaseEven
      (by omega) (isUnit_iff_ne_zero.mpr (by rw [counterexampleBandwidth_det]; exact hh_pos.ne'))
      0 Xω).mpr hDetS
  refine ⟨hDetG, ?_⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let βStar : MultiIndex 1 1 → ℝ := fun α ↦
    if α.exp 0 = 0 then (t1 * Yω i0 - t0 * Yω i1) / (t1 - t0)
    else (Yω i1 - Yω i0) / (h * (t1 - t0))
  have hPoly0 : localPoly (ce3Kernel.chart 0) (ce3Kernel.chart (Xω i0)) βStar = Yω i0 := by
    rw [localPoly_def, dotProduct]
    have hSum : ∑ α : MultiIndex 1 1,
        monomialBasis 1 1 (ce3Kernel.chart (Xω i0) - ce3Kernel.chart 0) α * βStar α =
        (monomialBasis 1 1 (Xω i0) (ce3MultiIndexEquivFin2.symm 0) *
            βStar (ce3MultiIndexEquivFin2.symm 0)) +
          (monomialBasis 1 1 (Xω i0) (ce3MultiIndexEquivFin2.symm 1) *
            βStar (ce3MultiIndexEquivFin2.symm 1)) := by
      rw [← Equiv.sum_comp ce3MultiIndexEquivFin2.symm]
      simp [Fin.sum_univ_two]
    rw [hSum]
    simp only [monomialBasis_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      ce3MultiIndexEquivFin2, Equiv.coe_fn_symm_mk, βStar, Xω, ce3X, i0]
    simp only [Fin.val_zero, pow_zero, one_mul, ↓reduceIte, Fin.val_one, pow_one, one_ne_zero,
      toE₁_ofLp]
    have hω0 : (ω 0).1 = h * t0 := by simp [t0, mul_div_cancel₀ _ hh_pos.ne']
    rw [hω0]
    field_simp [hh_pos.ne', hgap_pos.ne']
    ring
  have hPoly1 : localPoly (ce3Kernel.chart 0) (ce3Kernel.chart (Xω i1)) βStar = Yω i1 := by
    rw [localPoly_def, dotProduct]
    have hSum : ∑ α : MultiIndex 1 1,
        monomialBasis 1 1 (ce3Kernel.chart (Xω i1) - ce3Kernel.chart 0) α * βStar α =
        (monomialBasis 1 1 (Xω i1) (ce3MultiIndexEquivFin2.symm 0) *
            βStar (ce3MultiIndexEquivFin2.symm 0)) +
          (monomialBasis 1 1 (Xω i1) (ce3MultiIndexEquivFin2.symm 1) *
            βStar (ce3MultiIndexEquivFin2.symm 1)) := by
      rw [← Equiv.sum_comp ce3MultiIndexEquivFin2.symm]
      simp [Fin.sum_univ_two]
    rw [hSum]
    simp only [monomialBasis_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      ce3MultiIndexEquivFin2, Equiv.coe_fn_symm_mk, βStar, Xω, ce3X, i1]
    simp only [Fin.val_zero, pow_zero, one_mul, ↓reduceIte, Fin.val_one, pow_one, one_ne_zero,
      toE₁_ofLp]
    have hω1 : (ω 1).1 = h * t1 := by simp [t1, mul_div_cancel₀ _ hh_pos.ne']
    rw [hω1]
    field_simp [hh_pos.ne', hgap_pos.ne']
    ring
  have hEvalZero : ∀ i : Fin n, 2 ≤ i.1 →
      ce3Kernel.eval (counterexampleBandwidth n) 0 (Xω i) = 0 := by
    intro i hi
    rw [ce3Kernel.eval_eq_chart_sub hBaseEven]
    simp only [rescaledKernel_apply, ce3Kernel_baseKernel]
    rw [hArg i, hTailZero i hi, mul_zero, zero_mul]
  have hLossZero : ce3Kernel.loss 1 (counterexampleBandwidth n) 0 Xω Yω βStar = 0 := by
    rw [DecomposedKernel.loss_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi0 : i.1 = 0
    · have hi : i = i0 := Fin.ext hi0
      rw [hi, hPoly0, sub_self, sq, zero_mul, zero_mul]
    · by_cases hi1 : i.1 = 1
      · have hi : i = i1 := Fin.ext hi1
        rw [hi, hPoly1, sub_self, sq, zero_mul, zero_mul]
      · rw [hEvalZero i (by omega), mul_zero]
  have hBaseNn : ∀ t : E₁, 0 ≤ ce3Kernel.baseKernel t := fun t ↦ by
    rw [ce3Kernel_baseKernel]; exact ce3_epanechnikov_nonneg t
  have hWeight_nn : ∀ i : Fin n, 0 ≤ ce3Kernel.eval (counterexampleBandwidth n) 0 (Xω i) :=
    fun i ↦ ce3Kernel.eval_nonneg hBaseNn (fun j ↦ Fin.elim0 j) _ _ _
  have hLoss_nn : 0 ≤ ce3Kernel.loss 1 (counterexampleBandwidth n) 0 Xω Yω
      (ce3Kernel.betaHat 1 (counterexampleBandwidth n) 0 Xω Yω) := by
    rw [DecomposedKernel.loss_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hWeight_nn i)
  have hMin := ce3Kernel.betaHat_isUniqueMin Yω hWeight_nn hDetG
  have hEqLoss : ce3Kernel.loss 1 (counterexampleBandwidth n) 0 Xω Yω βStar =
      ce3Kernel.loss 1 (counterexampleBandwidth n) 0 Xω Yω
        (ce3Kernel.betaHat 1 (counterexampleBandwidth n) 0 Xω Yω) :=
    le_antisymm (hLossZero.symm ▸ hLoss_nn) (hMin.1 βStar)
  have hBetaEq : βStar = ce3Kernel.betaHat 1 (counterexampleBandwidth n) 0 Xω Yω :=
    (hMin.2 βStar).mp hEqLoss
  have hEstEq : sampleEstimator 1 ce3Kernel counterexampleBandwidth ce3X ce3Y 0 n ω =
      (t1 * Yω i0 - t0 * Yω i1) / (t1 - t0) := by
    rw [sampleEstimator_apply, DecomposedKernel.estimator_eq_betaHat_zero, ← hBetaEq]
    simp [βStar, zeroMultiIndex_exp]
  rw [hEstEq]
  have hY0_low : (2 : ℝ) ^ k / h - 1 ≤ |Yω i0| := by
    have hEq : Yω i0 = 1 + (if (ω 0).2 then (1 : ℝ) else -1) * |(ω 0).1|⁻¹ := by
      simp [Yω, ce3Y, ce3RespVal, i0, h0_pos.ne']
    have hSub : |(if (ω 0).2 then (1 : ℝ) else -1) * |(ω 0).1|⁻¹| - 1 ≤ |Yω i0| := by
      rw [hEq]
      have hAdd := abs_add_le (1 + (if (ω 0).2 then (1 : ℝ) else -1) * |(ω 0).1|⁻¹) (-1)
      rw [show 1 + (if (ω 0).2 then (1 : ℝ) else -1) * |(ω 0).1|⁻¹ + -1 =
        (if (ω 0).2 then (1 : ℝ) else -1) * |(ω 0).1|⁻¹ by ring,
        abs_neg, abs_one] at hAdd
      linarith
    have hInv : (2 : ℝ) ^ k / h ≤ |(if (ω 0).2 then (1 : ℝ) else -1) * |(ω 0).1|⁻¹| := by
      rw [abs_mul]
      have hs : |(if (ω 0).2 then (1 : ℝ) else -1)| = 1 := by cases (ω 0).2 <;> norm_num
      rw [hs, one_mul, abs_inv, abs_abs, abs_of_pos h0_pos, inv_eq_one_div,
        div_le_div_iff₀ hh_pos h0_pos, one_mul]
      calc
        (2 : ℝ) ^ k * (ω 0).1 ≤ (2 : ℝ) ^ k * (h * (2 : ℝ)⁻¹ ^ k) :=
          mul_le_mul_of_nonneg_left h0.2 (by positivity)
        _ = h * ((2 : ℝ) * (2 : ℝ)⁻¹) ^ k := by rw [mul_pow]; ring
        _ = h := by rw [mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
    linarith
  have hY1_upp : |Yω i1| ≤ 1 + 2 / h := by
    have h1_pos : 0 < (ω 1).1 := by linarith [h1.1]
    have hEq : Yω i1 = 1 + (if (ω 1).2 then (1 : ℝ) else -1) * |(ω 1).1|⁻¹ := by
      simp [Yω, ce3Y, ce3RespVal, i1, h1_pos.ne']
    rw [hEq]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_one, abs_mul]
    have hs : |(if (ω 1).2 then (1 : ℝ) else -1)| = 1 := by cases (ω 1).2 <;> norm_num
    rw [hs, one_mul, abs_inv, abs_abs, abs_of_pos h1_pos]
    refine add_le_add le_rfl ?_
    rw [inv_eq_one_div, div_le_div_iff₀ h1_pos hh_pos, one_mul]
    linarith [h1.1]
  have hgap_le : t1 - t0 ≤ 3 / 4 := by linarith [ht0_mem.1, ht1_mem.2]
  have hgap_ge : 1 / 4 ≤ t1 - t0 := by linarith [ht0_mem.2, ht1_mem.1]
  have hc1 : (2 / 3 : ℝ) ≤ t1 / (t1 - t0) := by
    rw [le_div_iff₀ hgap_pos]; linarith [ht1_mem.1, hgap_le]
  have hc2 : t0 / (t1 - t0) ≤ 1 := by
    rw [div_le_one hgap_pos]; linarith [ht0_mem.2, hgap_ge]
  have hAbsDiv :
      |t1 / (t1 - t0) * Yω i0| - |t0 / (t1 - t0) * Yω i1| ≤
        |(t1 * Yω i0 - t0 * Yω i1) / (t1 - t0)| := by
    have hEq : (t1 * Yω i0 - t0 * Yω i1) / (t1 - t0) =
        t1 / (t1 - t0) * Yω i0 - t0 / (t1 - t0) * Yω i1 := by ring
    rw [hEq]
    have := abs_sub_abs_le_abs_sub (t1 / (t1 - t0) * Yω i0) (t0 / (t1 - t0) * Yω i1)
    exact this
  have h1 : (2 / 3 : ℝ) * ((2 : ℝ) ^ k / h - 1) ≤ |t1 / (t1 - t0) * Yω i0| := by
    rw [abs_mul, abs_of_pos (div_pos (by linarith [ht1_mem.1]) hgap_pos)]
    exact mul_le_mul hc1 hY0_low (by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k / h := by
        rw [one_le_div hh_pos]
        have hk2 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
          have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hk
          linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
        linarith [ceScalarBandwidth_lt_one n]
      linarith) (by positivity)
  have h2 : |t0 / (t1 - t0) * Yω i1| ≤ 1 + 2 / h := by
    rw [abs_mul, abs_of_pos (div_pos ht0_mem.1 hgap_pos)]
    calc
      t0 / (t1 - t0) * |Yω i1| ≤ 1 * (1 + 2 / h) :=
        mul_le_mul hc2 hY1_upp (abs_nonneg _) zero_le_one
      _ = 1 + 2 / h := one_mul _
  have hAlg : (2 : ℝ) / 3 * ((2 : ℝ) ^ k / h - 1) - (1 + 2 / h) =
      2 / (3 * h) * (2 : ℝ) ^ k - (5 / 3 + 2 / h) := by ring
  linarith [hAbsDiv, h1, h2, hAlg]

private lemma ce3_lintegral_sample_top {n : ℕ} (hn : 2 ≤ n) :
    ∫⁻ ω, ‖sampleEstimator 1 ce3Kernel counterexampleBandwidth
        ce3X ce3Y 0 n ω‖ₑ ∂ce3Measure = ⊤ := by
  set h := ceScalarBandwidth n
  have hh_pos : 0 < h := ceScalarBandwidth_pos n
  have hh_lt : h < 1 := ceScalarBandwidth_lt_one n
  obtain ⟨M, hM⟩ := exists_nat_gt ((3 * h) * (5 / 3 + 2 / h))
  let M₀ : ℕ := max 2 M
  have hM₀_ge2 : 2 ≤ M₀ := le_max_left 2 M
  have hM₀_gt : (3 * h) * (5 / 3 + 2 / h) < (2 : ℝ) ^ M₀ := by
    have hN : (M : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self
    have hpow : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ M₀ :=
      pow_le_pow_right₀ one_le_two (le_max_right 2 M)
    linarith
  let c : ℝ := h / 96 * ((1 - h) / 2) ^ (n - 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hEach : ∀ m : ℕ,
      ENNReal.ofReal c ≤ ∫⁻ ω in ce3SampSet (m + M₀) n,
        ‖sampleEstimator 1 ce3Kernel counterexampleBandwidth ce3X ce3Y 0 n ω‖ₑ ∂ce3Measure := by
    intro m
    have hpow_gt : (3 * h) * (5 / 3 + 2 / h) < (2 : ℝ) ^ (m + M₀) :=
      lt_of_lt_of_le hM₀_gt (pow_le_pow_right₀ one_le_two (Nat.le_add_left M₀ m))
    have hHalf : 5 / 3 + 2 / h ≤ 1 / (3 * h) * (2 : ℝ) ^ (m + M₀) := by
      have hden : 0 < 3 * h := by positivity
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hden]
      linarith
    have hLow : ∀ ω ∈ ce3SampSet (m + M₀) n,
        ENNReal.ofReal (1 / (3 * h) * (2 : ℝ) ^ (m + M₀)) ≤
          ‖sampleEstimator 1 ce3Kernel counterexampleBandwidth ce3X ce3Y 0 n ω‖ₑ := by
      intro ω hω
      have hOn := ce3_on_sampSet (by omega : 2 ≤ m + M₀) hn hω
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (by
        have hEq : 2 / (3 * h) * (2 : ℝ) ^ (m + M₀) =
            1 / (3 * h) * (2 : ℝ) ^ (m + M₀) + 1 / (3 * h) * (2 : ℝ) ^ (m + M₀) := by ring
        linarith)
    have hIntLe := setLIntegral_mono' (μ := ce3Measure) (ce3SampSet_measurable (m + M₀) n) hLow
    rw [setLIntegral_const, ce3Measure_ce3SampSet (by omega) hn] at hIntLe
    refine le_trans (le_of_eq ?_) hIntLe
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow : (2 : ℝ) ^ (m + M₀) * (2 : ℝ)⁻¹ ^ (m + M₀ + 1) = 1 / 2 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
      norm_num
    calc
      c = h / 96 * ((1 - h) / 2) ^ (n - 2) := rfl
      _ = (1 / (3 * h) * (2 : ℝ) ^ (m + M₀)) *
            (h ^ 2 / 16 * (2 : ℝ)⁻¹ ^ (m + M₀ + 1) * ((1 - h) / 2) ^ (n - 2)) := by
          have h1 : (2 : ℝ) ^ (m + M₀) * (2 : ℝ)⁻¹ ^ (m + M₀ + 1) = 1 / 2 := hpow
          calc
            h / 96 * ((1 - h) / 2) ^ (n - 2)
              = (1 / (3 * h)) * (h ^ 2 / 16) * (1 / 2) * ((1 - h) / 2) ^ (n - 2) := by
                  field_simp [hh_pos.ne']; ring
            _ = _ := by rw [← h1]; ring
  have hUnion :
      ∫⁻ ω in ⋃ m : ℕ, ce3SampSet (m + M₀) n,
          ‖sampleEstimator 1 ce3Kernel counterexampleBandwidth ce3X ce3Y 0 n ω‖ₑ ∂ce3Measure ≤
        ∫⁻ ω, ‖sampleEstimator 1 ce3Kernel counterexampleBandwidth ce3X ce3Y 0 n ω‖ₑ ∂ce3Measure :=
    setLIntegral_le_lintegral _ _
  rw [lintegral_iUnion (fun m ↦ ce3SampSet_measurable (m + M₀) n)
    (ce3SampSet_pairwise_disjoint M₀ n)] at hUnion
  have hTop : (⊤ : ℝ≥0∞) ≤
      ∑' m : ℕ, ∫⁻ ω in ce3SampSet (m + M₀) n,
        ‖sampleEstimator 1 ce3Kernel counterexampleBandwidth ce3X ce3Y 0 n ω‖ₑ ∂ce3Measure :=
    (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ)
      (ENNReal.ofReal_pos.mpr hc_pos).ne').symm.trans_le (tsum_le_tsum hEach)
  exact top_unique (hTop.trans hUnion)

/-- For every `n ≥ 2`, the unmodified `sampleEstimator` also fails to be `L¹`-integrable on
Counterexample 3. -/
theorem ce3_not_integrable_sampleEstimator (n : ℕ) (hn : 2 ≤ n) :
    ¬ Integrable (sampleEstimator 1 ce3Kernel counterexampleBandwidth ce3X ce3Y 0 n)
      ce3Measure := by
  intro hInt
  have hFin := hInt.hasFiniteIntegral
  rw [HasFiniteIntegral, ce3_lintegral_sample_top hn] at hFin
  exact lt_irrefl _ hFin

/-- Asymptotic negation on Counterexample 3: neither `linearizedEstimator` nor `sampleEstimator`
is eventually `L¹`-integrable as `n → ∞`, so their expectations `𝔼[L_n(0)]` and `𝔼[m̂_n(0)]`
fail to exist for all `n ≥ 1` (resp. `n ≥ 2`). -/
theorem ce3_not_eventually_integrable :
    (¬ ∀ᶠ n in atTop,
        Integrable (linearizedEstimator 1 ce3Kernel ce3CondKernel uniformDesignDensity
          counterexampleBandwidth ce3X ce3Y 0 n) ce3Measure) ∧
      (¬ ∀ᶠ n in atTop,
        Integrable (sampleEstimator 1 ce3Kernel counterexampleBandwidth ce3X ce3Y 0 n)
          ce3Measure) := by
  refine ⟨?_, ?_⟩
  · intro hEv
    rcases (hEv.and (eventually_ge_atTop 1)).exists with ⟨n, hn1, hn2⟩
    exact ce3_not_integrable_linearizedEstimator n hn2 hn1
  · intro hEv
    rcases (hEv.and (eventually_ge_atTop 2)).exists with ⟨n, hn1, hn2⟩
    exact ce3_not_integrable_sampleEstimator n hn2 hn1

end Papers.arxiv_2604_25237
