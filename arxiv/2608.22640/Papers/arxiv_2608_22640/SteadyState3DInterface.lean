module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Mykhailo Potomkin, "Kinetics of an
   Expanding Bacterial Colony: Continuum Modeling and Analysis", arXiv:2608.22640 (v1),
   https://arxiv.org/abs/2608.22640. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22640.SteadyState3D
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import TauCeti.Analysis.BoundedVariation.DensityEstimates
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Classical Elliptic Interface Formulation of the 3D Steady-State BVP

Formalizes the normal diffusive flux jump `interfaceFluxJump`, the classical elliptic interface
solution predicate `IsClassicalInterfaceSolution`, and the implications `(iii) → (ii)` and
`(iii) → (i)` via De Giorgi's Gauss--Green theorem (`arXiv:2608.22640v1`, Section 2.2).

## Main declarations

* `interfaceFluxJump`, `interfaceFluxJump_def`, `interfaceFluxJump_neg`,
  `interfaceFluxJump_single`.
* `IsClassicalInterfaceSolution`, `isClassicalInterfaceSolution_iff`.
* `isSteadyWeakSolution_of_isClassicalInterfaceSolution`,
  `isSteadyMinimizer_of_isClassicalInterfaceSolution`.

## Source correspondence

* `li2026bacterial.tex` (`arXiv:2608.22640v1`, Section 2.2):
  `\label{t:3Dminimizer}`, `\label{GammaDN}` (lines 992–1220).

## Formalization notes

* **Classical `ContDiff ℝ 2` subdomain extensions (`IsClassicalInterfaceSolution`)**: Theorem
  `\label{t:3Dminimizer}` (iii) (`li2026bacterial.tex:1012`) writes $c|_{\Omega_\pm} \in
  H^2(\Omega_\pm) \cap C^\infty(\Omega_\pm)$, whereas `IsClassicalInterfaceSolution` requires
  smooth global representatives `ContDiff ℝ 2 gPlus` and `ContDiff ℝ 2 gMinus` agreeing with
  `(c, ∇c)` a.e. on `ΩPlus` and `ΩMinus` so classical De Giorgi Gauss--Green applies directly
  without upstream `WeakGaussGreen` `H²` normal-trace modules. Global `H²(ΩMinus)` fails for
  arbitrary `H¹` Dirichlet data (refuted in `SteadyState3DRegularity.lean`), while `(i) ↔ (ii) ↔
  (iii)` holds under `ContDiff ℝ 2` extensions (`SteadyState3DConverse.lean`) and is inhabited in
  `SteadyState3DWitness.lean` and `SteadyState3DRectWitness.lean`.
* **Interface normal-derivative notation (`\label{cInterface}`, `li2026bacterial.tex:1021–1022`)**:
  The source statement writes `\partial_z c|_{\Omega_+} = d_0 \partial_z c|_{\Omega_-}`, whereas
  Step 2 of its proof (`li2026bacterial.tex:1168, 1182`) uses the interface normal derivative
  `\partial_n`. `IsClassicalInterfaceSolution` formalizes the normal diffusive flux jump via
  `interfaceFluxJump` along `reducedBoundary volume Ω ΩPlus`.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set
open TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2608_22640

open TauCeti

/-! ### Classical elliptic interface problem -/
/-- Normal diffusive flux jump `⟪∇ gPlus x, ν⟫_ℝ - d₀ * ⟪∇ gMinus x, ν⟫_ℝ` across the interface. -/
def interfaceFluxJump {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (d₀ : ℝ) (gPlus gMinus : E → ℝ) (ν x : E) : ℝ := ⟪∇ gPlus x, ν⟫_ℝ - d₀ * ⟪∇ gMinus x, ν⟫_ℝ
/-- Unfolds `interfaceFluxJump`. -/
theorem interfaceFluxJump_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (d₀ : ℝ) (gPlus gMinus : E → ℝ) (ν x : E) :
    interfaceFluxJump d₀ gPlus gMinus ν x = ⟪∇ gPlus x, ν⟫_ℝ - d₀ * ⟪∇ gMinus x, ν⟫_ℝ := by rfl
/-- Reversing the normal `ν` negates `interfaceFluxJump`. -/
@[simp] theorem interfaceFluxJump_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (d₀ : ℝ) (gPlus gMinus : E → ℝ) (ν x : E) :
    interfaceFluxJump d₀ gPlus gMinus (-ν) x = -interfaceFluxJump d₀ gPlus gMinus ν x := by
  simp only [interfaceFluxJump, inner_neg_right]; ring
/-- Along `EuclideanSpace.single i 1`, `interfaceFluxJump` is `∂_i gPlus x - d₀ * ∂_i gMinus x`. -/
theorem interfaceFluxJump_single {d : ℕ} (d₀ : ℝ)
    (gPlus gMinus : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    interfaceFluxJump d₀ gPlus gMinus (EuclideanSpace.single i 1) x =
      fderiv ℝ gPlus x (EuclideanSpace.single i 1) -
        d₀ * fderiv ℝ gMinus x (EuclideanSpace.single i 1) := by
  rw [interfaceFluxJump_def, inner_gradient_left, inner_gradient_left]
section ClassicalInterface
variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
/-- Classical elliptic interface solution for the steady colony-agar nutrient BVP on `Ω`. -/
def IsClassicalInterfaceSolution (ΩPlus ΩMinus : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (d₀ : ℝ)
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (c₀ c : W1p volume Ω 2)
    (gPlus gMinus : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  c ∈ AdmissibleConc hd hΩ ΓD c₀ ∧ ContDiff ℝ 2 gPlus ∧ ContDiff ℝ 2 gMinus ∧
    W1p.value c =ᵐ[volume.restrict (ΩPlus : Set _)] gPlus ∧
    W1p.gradient c =ᵐ[volume.restrict (ΩPlus : Set _)] ∇ gPlus ∧
    W1p.value c =ᵐ[volume.restrict (ΩMinus : Set _)] gMinus ∧
    W1p.gradient c =ᵐ[volume.restrict (ΩMinus : Set _)] ∇ gMinus ∧
    (∀ x ∈ ΩPlus, Δ gPlus x - monodRate (gPlus x) = 0) ∧ (∀ x ∈ ΩMinus, d₀ * Δ gMinus x = 0) ∧
    (∀ x ∈ reducedBoundary volume Ω (ΩPlus : Set _),
      interfaceFluxJump d₀ gPlus gMinus (outerNormal volume Ω (ΩPlus : Set _) x) x = 0) ∧
    (∀ x ∈ reducedBoundary volume ⊤ (ΩPlus : Set _) ∩ (frontier (Ω : Set _) \ ΓD),
      ⟪∇ gPlus x, outerNormal volume ⊤ (ΩPlus : Set _) x⟫_ℝ = 0) ∧
    (∀ x ∈ reducedBoundary volume ⊤ (ΩMinus : Set _) ∩ (frontier (Ω : Set _) \ ΓD),
      d₀ * ⟪∇ gMinus x, outerNormal volume ⊤ (ΩMinus : Set _) x⟫_ℝ = 0)
/-- Unfolds `IsClassicalInterfaceSolution`. -/
theorem isClassicalInterfaceSolution_iff (ΩPlus ΩMinus : Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (d₀ : ℝ)
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (c₀ c : W1p volume Ω 2)
    (gPlus gMinus : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalInterfaceSolution hd ΩPlus ΩMinus hΩ d₀ ΓD c₀ c gPlus gMinus ↔
      c ∈ AdmissibleConc hd hΩ ΓD c₀ ∧ ContDiff ℝ 2 gPlus ∧ ContDiff ℝ 2 gMinus ∧
        W1p.value c =ᵐ[volume.restrict (ΩPlus : Set _)] gPlus ∧
        W1p.gradient c =ᵐ[volume.restrict (ΩPlus : Set _)] ∇ gPlus ∧
        W1p.value c =ᵐ[volume.restrict (ΩMinus : Set _)] gMinus ∧
        W1p.gradient c =ᵐ[volume.restrict (ΩMinus : Set _)] ∇ gMinus ∧
        (∀ x ∈ ΩPlus, Δ gPlus x - monodRate (gPlus x) = 0) ∧ (∀ x ∈ ΩMinus, d₀ * Δ gMinus x = 0) ∧
        (∀ x ∈ reducedBoundary volume Ω (ΩPlus : Set _),
          interfaceFluxJump d₀ gPlus gMinus (outerNormal volume Ω (ΩPlus : Set _) x) x = 0) ∧
        (∀ x ∈ reducedBoundary volume ⊤ (ΩPlus : Set _) ∩ (frontier (Ω : Set _) \ ΓD),
          ⟪∇ gPlus x, outerNormal volume ⊤ (ΩPlus : Set _) x⟫_ℝ = 0) ∧
        (∀ x ∈ reducedBoundary volume ⊤ (ΩMinus : Set _) ∩ (frontier (Ω : Set _) \ ΓD),
          d₀ * ⟪∇ gMinus x, outerNormal volume ⊤ (ΩMinus : Set _) x⟫_ℝ = 0) := Iff.rfl
private theorem locInt_and_finVar_indicator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : Set E}
    (hs : MeasurableSet s) (hper : perimeter volume ⊤ s < (⊤ : ℝ≥0∞)) (U : Opens E) :
    LocallyIntegrableOn (s.indicator (1 : E → ℝ)) U volume ∧ ∀ K, IsCompact K → K ⊆ U →
      ∃ V : Opens E, K ⊆ (V : Set E) ∧ totalVariationOn volume V (s.indicator 1) ≠ (⊤ : ℝ≥0∞) :=
  ⟨((locallyIntegrable_const (1 : ℝ)).indicator hs).locallyIntegrableOn U,
    fun K _ _ ↦ ⟨⊤, subset_univ K, by simpa only [perimeter_def] using hper.ne⟩⟩
private theorem outerNormal_top_comp_inclusion {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) (hper : perimeter volume ⊤ s < (⊤ : ℝ≥0∞)) :
    ∀ᵐ y : Ω ∂variationMeasure volume Ω (s.indicator 1),
      outerNormal volume ⊤ s (inclusion (SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤)) y) =
        outerNormal volume Ω s y := by
  let E := EuclideanSpace ℝ (Fin d); let u := s.indicator (1 : E → ℝ)
  have hsub : (Ω : Set E) ⊆ (⊤ : Opens E) := SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤)
  let inc := inclusion hsub
  have hemb := (Opens.isOpenEmbedding_of_le (le_top : Ω ≤ ⊤)).measurableEmbedding
  obtain ⟨huT, hfinT⟩ := locInt_and_finVar_indicator hs hper ⊤
  obtain ⟨huO, hfinO⟩ := locInt_and_finVar_indicator hs hper Ω
  have hmap := map_inclusion_variationMeasure huT hfinT (le_top : Ω ≤ ⊤)
  have hσ_li : LocallyIntegrable (fun y : Ω ↦ polarDensity volume ⊤ u (inc y))
      (variationMeasure volume Ω u) := by
    have := Ω.isOpen.locallyCompactSpace
    exact locallyIntegrable_iff.2 fun K hK ↦ Measure.integrableOn_of_bounded hK.measure_lt_top.ne
      (measurable_polarDensity.comp (continuous_inclusion hsub).measurable).aestronglyMeasurable
      (M := 1) (ae_restrict_of_ae (hemb.ae_map_iff.mp <|
        ((ae_norm_polarDensity_eq_one huT hfinT).mono fun _ hz ↦ hz.le).filter_mono
          (hmap ▸ ae_mono Measure.restrict_le_self)))
  have hσ_eq : (fun y : Ω ↦ polarDensity volume ⊤ u (inc y))
      =ᵐ[variationMeasure volume Ω u] polarDensity volume Ω u := by
    refine ae_eq_polarDensity huO hfinO hσ_li fun φ ↦ ?_
    let φT : 𝓓((⊤ : Opens E), E) := TestFunction.monoCLM ℝ φ
    have hφT : ∀ x : E, φT x = φ x := fun x ↦ by simp [φT, TestFunction.monoCLM_apply, le_top]
    simp_rw [fun x ↦ (congrFun (TestFunction.divergenceCLM_monoCLM (le_top : Ω ≤ ⊤) φ) x).symm]
    rw [integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity huT hfinT φT, neg_inj,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ((↑) : (⊤ : Opens E) → E) ⁻¹' Ω)
        (fun z hz ↦ by rw [hφT, image_eq_zero_of_notMem_tsupport
          fun hts ↦ hz (φ.tsupport_subset hts), inner_zero_left])]
    have h1 : (∫ z in ((↑) : (⊤ : Opens E) → E) ⁻¹' (Ω : Set E),
          ⟪φT z, polarDensity volume ⊤ u z⟫_ℝ ∂variationMeasure volume ⊤ u) =
        ∫ z, ⟪φT z, polarDensity volume ⊤ u z⟫_ℝ ∂(variationMeasure volume Ω u).map inc := by
      dsimp only [inc, u]; rw [hmap]; rfl
    exact h1.trans ((hemb.integral_map _).trans
      (integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [hφT])))
  have hnT := hemb.ae_map_iff.mp ((ae_outerNormal_eq (s := s)).filter_mono
    (hmap ▸ ae_mono Measure.restrict_le_self))
  filter_upwards [hnT, ae_outerNormal_eq (μ := volume) (Ω := Ω) (s := s), hσ_eq] with y h1 h2 h3
  rw [h1, h3, h2]
private theorem gaussGreen_testFunction {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 2 g)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s)
    (hper : perimeter volume ⊤ s < (⊤ : ℝ≥0∞))
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    ∫ x in s, (⟪∇ g x, ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ + Δ g x * ψ x) =
      ∫ y : (⊤ : Opens (EuclideanSpace ℝ (Fin d))),
        ψ y * ⟪∇ g y, outerNormal volume ⊤ s y⟫_ℝ ∂variationMeasure volume ⊤ (s.indicator 1) := by
  let E := EuclideanSpace ℝ (Fin d); obtain ⟨hu, hfin⟩ := locInt_and_finVar_indicator hs hper ⊤
  let φ : E → E := fun x ↦ ψ x • ∇ g x
  have hgrad1 : ContDiff ℝ 1 (∇ g) := hg.gradient_right (by norm_num)
  have hgg := integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal hu hfin
    ((ψ.contDiff.of_le (by simp)).smul hgrad1) ψ.hasCompactSupport.smul_right (subset_univ _)
  have hlhs : (∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * s.indicator 1 x) =
      ∫ x in s, (⟪∇ g x, ∇ (ψ : E → ℝ) x⟫_ℝ + Δ g x * ψ x) := by
    rw [← integral_indicator hs]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx, Pi.one_apply, mul_one]
      rw [trace_fderiv_smul (ψ.contDiff.differentiable (by simp) x)
          (hgrad1.differentiable one_ne_zero x),
        laplacian_eq_trace_iteratedGradientChain_one g x, iteratedGradientChain_succ,
        iteratedGradientChain_zero]
      have hf : fderiv ℝ (ψ : E → ℝ) x (∇ g x) = ⟪∇ g x, ∇ (ψ : E → ℝ) x⟫_ℝ := by
        rw [real_inner_comm, inner_gradient_left]
      rw [hf]; ring
    · simp [hx]
  exact hlhs.symm.trans (hgg.trans (integral_congr_ae (Eventually.of_forall fun y ↦ by
    change ⟪ψ ↑y • ∇ g ↑y, _⟫_ℝ = _; rw [real_inner_smul_left])))
private theorem abs_setIntegral_compl_le {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hU : U ≤ Ω)
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD : MeasurableSet ΓD)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 2 h)
    (hneu : ∀ x ∈ reducedBoundary volume ⊤ ↑U ∩ (frontier ↑Ω \ ΓD),
      ⟪∇ h x, outerNormal volume ⊤ ↑U x⟫_ℝ = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      |∫ y in (((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) →
          EuclideanSpace ℝ (Fin d)) ⁻¹' ↑Ω)ᶜ,
          ψ y * ⟪∇ h y, outerNormal volume ⊤ ↑U y⟫_ℝ
          ∂variationMeasure volume ⊤ ((↑U : Set _).indicator 1)| ≤
        K * ‖partialBoundaryTraceL hd hΩ ΓD
          (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ))‖ := by
  classical
  let E := EuclideanSpace ℝ (Fin d); let s : Set E := U; let val : (⊤ : Opens E) → E := Subtype.val
  let μs := variationMeasure volume (⊤ : Opens E) (s.indicator 1)
  let σ := PDE.euclideanSurfaceMeasure (Ω : Set E); let ν := σ.restrict ΓD
  have hν_fin : ν univ < (⊤ : ℝ≥0∞) := by
    rw [Measure.restrict_apply_univ]
    have hfr := PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
    rw [PDE.euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self] at hfr
    exact (measure_mono (subset_univ _)).trans_lt
      (PDE.euclideanSurfaceMeasure_univ (Ω : Set E) ▸ hfr)
  have : IsFiniteMeasure ν := ⟨hν_fin⟩
  let F : Set E := frontier (Ω : Set E) ∩ ΓD
  have hFm : MeasurableSet F :=
    (isClosed_frontier : IsClosed (frontier (Ω : Set E))).measurableSet.inter hΓD
  let c₀ : ℝ≥0 := Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin (d - 1))))
    μH[(d - 1 : ℕ)]
  have hc₀ : c₀ ≠ 0 := Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero (d - 1)
  let Cdim0 : ℝ := finrank ℝ E * volume.real (ball (0 : E) 1); let Cdim : ℝ := Cdim0 * (c₀⁻¹ : ℝ≥0)
  have hCdim : 0 ≤ Cdim := by positivity
  have hmeas_le : (μs.restrict (val ⁻¹' F)).map val ≤ ENNReal.ofReal Cdim • ν := by
    refine Measure.le_iff.2 fun B hB ↦ ?_
    rw [Measure.map_apply continuous_subtype_val.measurable hB,
      Measure.restrict_apply (hB.preimage continuous_subtype_val.measurable), ← preimage_inter,
      _root_.smul_apply, smul_eq_mul]
    let A := B ∩ F
    have hnull : μs {y : (⊤ : Opens E) | (y : E) ∉ reducedBoundary volume ⊤ s} = 0 :=
      ae_iff.mp ae_mem_reducedBoundary
    have hsub : (val ⁻¹' A) ⊆ (val ⁻¹' (A ∩ reducedBoundary volume ⊤ s)) ∪
        {y : (⊤ : Opens E) | (y : E) ∉ reducedBoundary volume ⊤ s} := fun y hy ↦
      if hyr : (y : E) ∈ reducedBoundary volume ⊤ s then Or.inl ⟨hy, hyr⟩ else Or.inr hyr
    have h1 : μs (val ⁻¹' A) ≤ ENNReal.ofReal Cdim0 * μH[((finrank ℝ E - 1 : ℕ) : ℝ)] A := by
      refine ((measure_mono hsub).trans (measure_union_le _ _)).trans ?_; rw [hnull, add_zero]
      exact variationMeasure_preimage_le_mul_hausdorffMeasure inter_subset_right |>.trans
        (mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) (zero_le (a := _)))
    have hH : μH[((finrank ℝ E - 1 : ℕ) : ℝ)] A = ((c₀⁻¹ : ℝ≥0) : ℝ≥0∞) * μHE[d - 1] A := by
      rw [finrank_euclideanSpace_fin, Measure.euclideanHausdorffMeasure_def, _root_.smul_apply,
        ENNReal.smul_def, smul_eq_mul, ← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hc₀,
        ENNReal.coe_one, one_mul]
    have hνA : μHE[d - 1] A ≤ ν B := by
      rw [Measure.restrict_apply hB, PDE.euclideanSurfaceMeasure_apply _ (hB.inter hΓD)]
      exact measure_mono fun x hx ↦ ⟨⟨hx.1, hx.2.2⟩, hx.2.1⟩
    rw [hH] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hνA (zero_le (a := _))) (zero_le (a := _))).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  obtain ⟨Mh, hMh⟩ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure.exists_bound_of_continuousOn
      (hh.continuous_gradient two_ne_zero).continuousOn
  let M0 := max 0 Mh; refine ⟨M0 * (Cdim * Real.sqrt (ν.real univ)), by positivity, fun ψ ↦ ?_⟩
  let uψ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
  let tr := partialBoundaryTraceL hd hΩ ΓD uψ
  let Sin : Set (⊤ : Opens E) := val ⁻¹' (Ω : Set E); let Fpre : Set (⊤ : Opens E) := val ⁻¹' F
  have hSin_m : MeasurableSet Sin :=
    Ω.isOpen.measurableSet.preimage continuous_subtype_val.measurable
  have hFpre_m : MeasurableSet Fpre := hFm.preimage continuous_subtype_val.measurable
  have hint_all : Integrable (fun y : (⊤ : Opens E) ↦
      ψ y * ⟪∇ h y, outerNormal volume ⊤ s y⟫_ℝ) μs :=
    (integrable_inner_polarDensity (μ := volume) (Ω := ⊤) (u := s.indicator 1)
      (ψ.continuous.smul (hh.continuous_gradient two_ne_zero)) ψ.hasCompactSupport.smul_right
      (subset_univ _)).neg.congr (ae_outerNormal_eq.mono fun y hy ↦ by
      simp [hy, real_inner_smul_left, inner_neg_right])
  have hae_eq : (fun y : (⊤ : Opens E) ↦
      Sinᶜ.indicator (fun z ↦ ψ z * ⟪∇ h z, outerNormal volume ⊤ s z⟫_ℝ) y)
      =ᵐ[μs] Fpre.indicator (fun z ↦ ψ z * ⟪∇ h z, outerNormal volume ⊤ s z⟫_ℝ) := by
    filter_upwards [ae_mem_reducedBoundary (μ := volume) (Ω := ⊤) (s := s)] with y hy
    have hy_cl := closure_mono hU (frontier_subset_closure (reducedBoundary_subset_frontier hy))
    by_cases hyΩ : y ∈ Sin
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hyΩ),
        indicator_of_notMem fun hF : y ∈ Fpre ↦ hF.1.2 (Ω.isOpen.interior_eq.symm ▸ hyΩ)]
    · have hyfr : (y : E) ∈ frontier (Ω : Set E) := ⟨hy_cl, Ω.isOpen.interior_eq.symm ▸ hyΩ⟩
      by_cases hyD : (y : E) ∈ ΓD
      · rw [indicator_of_mem (mem_compl hyΩ), indicator_of_mem (⟨hyfr, hyD⟩ : y ∈ Fpre)]
      · rw [indicator_of_mem (mem_compl hyΩ), indicator_of_notMem (fun hF ↦ hyD hF.2 : y ∉ Fpre),
          hneu y ⟨hy, hyfr, hyD⟩, mul_zero]
  rw [show (((↑) : (⊤ : Opens E) → E) ⁻¹' (Ω : Set E)) = Sin from rfl,
    ← integral_indicator hSin_m.compl, integral_congr_ae hae_eq, integral_indicator hFpre_m,
    ← Real.norm_eq_abs]
  let Ksupp := val ⁻¹' tsupport ψ
  have hKsupp : IsCompact Ksupp :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' ψ.hasCompactSupport (by simp)
  obtain ⟨Cψ, hCψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuousOn ψ.continuous.continuousOn
  have hcont_M0 : Continuous (fun y : (⊤ : Opens E) ↦ M0 * |ψ y|) :=
    continuous_const.mul (ψ.continuous.comp continuous_subtype_val).abs
  have hintF : Integrable (fun y : (⊤ : Opens E) ↦ M0 * |ψ y|) (μs.restrict Fpre) :=
    ((integrableOn_iff_integrable_of_support_subset (s := Ksupp) fun z hz ↦ by
      by_contra hzK; exact hz (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hzK, abs_zero,
        mul_zero])).1
      (Measure.integrableOn_of_bounded hKsupp.measure_lt_top.ne hcont_M0.aestronglyMeasurable
        (M := M0 * Cψ) ((ae_restrict_mem hKsupp.isClosed.measurableSet).mono fun z hz ↦ by
          rw [norm_mul, Real.norm_of_nonneg (le_max_left 0 Mh), Real.norm_of_nonneg (abs_nonneg _)]
          exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le (hCψ z hz))
            (le_max_left 0 Mh)))).restrict
  have hbd1 : ‖∫ y in Fpre, ψ y * ⟪∇ h y, outerNormal volume ⊤ s y⟫_ℝ ∂μs‖ ≤
      M0 * ∫ y in Fpre, |ψ y| ∂μs := by
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hint_all.restrict.norm hintF ?_).trans_eq (integral_const_mul _ _))
    filter_upwards [ae_restrict_mem hFpre_m,
      ae_restrict_of_ae (ae_mem_reducedBoundary (μ := volume) (Ω := ⊤) (s := s))] with y hyF hy_rb
    have hy_rb' : (y : E) ∈ reducedBoundary volume ⊤ s := hy_rb
    rw [norm_mul, Real.norm_eq_abs, mul_comm M0 |ψ y|]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      ((by rw [norm_outerNormal hy_rb', mul_one] : _ = ‖∇ h y‖).trans_le
        ((hMh y (frontier_subset_closure hyF.1)).trans (le_max_right 0 Mh)))) (abs_nonneg _)
  have htr_ae : (tr : E → ℝ) =ᵐ[ν] ψ := (partialBoundaryTraceL_ae_eq hd hΩ ΓD uψ).trans
    ((frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ ψ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae (U := Ω) (p := 2) le_top ψ)).filter_mono
      (ae_mono (Measure.restrict_le_self (μ := σ) (s := ΓD))))
  have hint_ν : Integrable (fun x ↦ |ψ x|) ν := ((Lp.memLp tr).integrable one_le_two).norm.congr
    (htr_ae.mono fun x hx ↦ by dsimp only; rw [Real.norm_eq_abs, hx])
  have hle1 : (∫ y in Fpre, |ψ y| ∂μs) ≤ Cdim * ∫ x, |ψ x| ∂ν := by
    rw [← integral_map continuous_subtype_val.measurable.aemeasurable
        ψ.continuous.abs.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
        ψ.continuous.abs.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
        hint_ν.aestronglyMeasurable]
    have hl := lintegral_mono' (f := fun x ↦ ENNReal.ofReal |ψ x|) hmeas_le le_rfl
    rw [lintegral_smul_measure, smul_eq_mul] at hl
    have hfin_r := ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ abs_nonneg _)).mp
      hint_ν.hasFiniteIntegral).ne
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_r) hl).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCdim])
  have hcs : (∫ x, |ψ x| ∂ν) ≤ Real.sqrt (ν.real univ) * ‖tr‖ := by
    have htr2 : MemLp tr (ENNReal.ofReal 2) ν := by simpa using Lp.memLp tr
    have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (memLp_const (1 : ℝ)) htr2
    have hsq : (∫ x, ‖tr x‖ ^ 2 ∂ν) = ‖tr‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ (real_inner_self_eq_norm_sq _).symm)
    have heq_int : (∫ x, |ψ x| ∂ν) = ∫ x, ‖(1 : ℝ)‖ * ‖tr x‖ ∂ν := integral_congr_ae <|
      htr_ae.symm.mono fun x hx ↦ by dsimp only; rw [norm_one, one_mul, Real.norm_eq_abs, hx]
    rw [heq_int]
    exact h.trans_eq (by simp only [norm_one, one_pow, integral_const, smul_eq_mul, mul_one,
      Measure.real, Real.rpow_two, hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)])
  exact (hbd1.trans (mul_le_mul_of_nonneg_left (hle1.trans (mul_le_mul_of_nonneg_left hcs hCdim))
    (le_max_left 0 Mh))).trans_eq (by ring)
private theorem continuous_weakLinearForm
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΩPlus : Set (EuclideanSpace ℝ (Fin d))} (hΩPlus : MeasurableSet ΩPlus) {d₀ : ℝ} (hd₀ : 0 ≤ d₀)
    {c : W1p volume Ω 2} (hc : ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value c x) :
    Continuous fun u : W1p volume Ω 2 ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (jumpDiffusion d₀ ΩPlus x * ⟪W1p.gradient c x, W1p.gradient u x⟫_ℝ +
        ΩPlus.indicator (fun _ ↦ monodRate (W1p.value c x) * W1p.value u x) x) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top.ne
  have hG_lp : MemLp (fun x ↦ jumpDiffusion d₀ ΩPlus x • W1p.gradient c x) 2
      (volume.restrict (Ω : Set _)) :=
    ((Lp.memLp (W1p.gradient c)).norm.const_mul (max d₀ 1)).mono'
      ((measurable_jumpDiffusion d₀ hΩPlus).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_of_nonneg ((le_min hd₀ zero_le_one).trans
          (min_le_jumpDiffusion d₀ ΩPlus x))]
        exact mul_le_mul_of_nonneg_right (jumpDiffusion_le_max d₀ ΩPlus x) (norm_nonneg _))
  let rFun := fun x ↦ ΩPlus.indicator (fun _ ↦ monodRate (W1p.value c x)) x
  have hR_meas : AEStronglyMeasurable rFun (volume.restrict (Ω : Set _)) :=
    ((continuous_monodRateClamp.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1p.value c))).indicator hΩPlus).congr (hc.mono fun x hx ↦ by
        by_cases hxP : x ∈ ΩPlus <;> simp [rFun, hxP, monodRateClamp_of_nonneg hx])
  have hR_lp : MemLp rFun 2 (volume.restrict (Ω : Set _)) :=
    (memLp_top_of_bound hR_meas 1 (hc.mono fun x hx ↦ by
      by_cases hxP : x ∈ ΩPlus
      · rw [show rFun x = monodRate (W1p.value c x) from indicator_of_mem hxP _, Real.norm_eq_abs]
        exact abs_monodRate_le_one hx
      · simp [rFun, hxP])).mono_exponent le_top
  refine ((Continuous.inner (𝕜 := ℝ) (continuous_const (y := hG_lp.toLp _))
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous).add
    (Continuous.inner (𝕜 := ℝ) (continuous_const (y := hR_lp.toLp _))
      (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous)).congr fun u ↦ ?_
  rw [Pi.add_apply, W1p.gradientL_apply, W1p.valueL_apply, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner (𝕜 := ℝ) _ _) (L2.integrable_inner (𝕜 := ℝ) _ _)]
  refine integral_congr_ae ?_; filter_upwards [hG_lp.coeFn_toLp, hR_lp.coeFn_toLp] with x hGx hRx
  rw [hGx, hRx, real_inner_smul_left]; dsimp only [RCLike.inner_apply, conj_trivial, rFun]
  by_cases hxP : x ∈ ΩPlus <;> simp [hxP, mul_comm]
/-- Classical-to-weak implication `(iii) → (ii)`: if `Ω` is partitioned up to a null set into
disjoint open subdomains `ΩPlus, ΩMinus ≤ Ω` of finite perimeter in `ℝ^d` with `0 ≤ d₀` and
measurable `ΓD`, then every `IsClassicalInterfaceSolution` is a weak solution. -/
theorem isSteadyWeakSolution_of_isClassicalInterfaceSolution
    {ΩPlus ΩMinus : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsubP : ΩPlus ≤ Ω) (hsubM : ΩMinus ≤ Ω)
    (hdisj : Disjoint (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ΩMinus)
    (hnull : volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ (↑ΩPlus ∪ ↑ΩMinus)) = 0)
    (hperP : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩPlus < ⊤)
    (hperM : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩMinus < ⊤)
    {d₀ : ℝ} (hd₀ : 0 ≤ d₀) {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD : MeasurableSet ΓD)
    {c₀ c : W1p volume Ω 2} {gPlus gMinus : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcl : IsClassicalInterfaceSolution hd ΩPlus ΩMinus hΩ d₀ ΓD c₀ c gPlus gMinus) :
    IsSteadyWeakSolution hd hΩ d₀ ↑ΩPlus ΓD c₀ c := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hc_adm, hgP, hgM, hvalP, hgradP, hvalM, hgradM, hpdeP, hpdeM, hflux, hneuP, hneuM⟩ :=
    (isClassicalInterfaceSolution_iff hd ΩPlus ΩMinus hΩ d₀ ΓD c₀ c gPlus gMinus).mp hcl
  obtain ⟨hc_nonneg, _⟩ := (mem_admissibleConc_iff hd hΩ ΓD c₀ c).mp hc_adm
  rw [isSteadyWeakSolution_iff]; refine ⟨hc_adm, fun ξ hξ ↦ ?_⟩
  let L : W1p volume Ω 2 → ℝ := fun u ↦ ∫ x in (Ω : Set E),
    (jumpDiffusion d₀ (ΩPlus : Set E) x * ⟪W1p.gradient c x, W1p.gradient u x⟫_ℝ +
      (ΩPlus : Set E).indicator (fun _ ↦ monodRate (W1p.value c x) * W1p.value u x) x)
  have hL_cont : Continuous L :=
    continuous_weakLinearForm hΩ ΩPlus.isOpen.measurableSet hd₀ hc_nonneg
  let gM0 : E → ℝ := d₀ • gMinus; have hgM0 : ContDiff ℝ 2 gM0 := hgM.const_smul d₀
  have hneuM' : ∀ x ∈ reducedBoundary volume ⊤ (ΩMinus : Set E) ∩ (frontier (Ω : Set E) \ ΓD),
      ⟪∇ gM0 x, outerNormal volume ⊤ (ΩMinus : Set E) x⟫_ℝ = 0 := fun x hx ↦ by
    rw [gradient_const_smul, starRingEnd_apply, star_trivial, real_inner_smul_left]
    exact hneuM x hx
  obtain ⟨KP, _, hKP⟩ := abs_setIntegral_compl_le hd hΩ hsubP hΓD hgP hneuP
  obtain ⟨KM, _, hKM⟩ := abs_setIntegral_compl_le hd hΩ hsubM hΓD hgM0 hneuM'
  have hbound : ∀ u : W1p volume Ω 2,
      |L u| ≤ (KP + KM) * ‖partialBoundaryTraceL hd hΩ ΓD u‖ := fun u ↦ by
    refine (denseRange_restrict_testFunction hd hΩ).induction_on u (isClosed_le hL_cont.abs
      ((continuous_const (y := KP + KM)).mul
        (partialBoundaryTraceL hd hΩ ΓD).continuous.norm)) fun ψ ↦ ?_
    set uψ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)
    have hval_ψ := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (U := Ω) (p := 2) le_top ψ
    have hgrad_ψ :=
      (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)).trans
        ((W1p.gradient_ofTestFunctionₗ_top_ae ψ).filter_mono (ae_mono Measure.restrict_le_self))
    have hres_eq : volume.restrict (Ω : Set E) =
        volume.restrict ((ΩPlus : Set E) ∪ (ΩMinus : Set E)) :=
      Measure.restrict_congr_set (eventuallyEqSet_iff.mpr (ae_iff.mpr (measure_mono_null
        (fun x hx ↦ by
          have := @union_subset E (ΩPlus : Set E) ΩMinus Ω hsubP hsubM x
          simp only [mem_ofPred_eq] at hx; exact ⟨by tauto, by tauto⟩) hnull)))
    have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
      isFiniteMeasure_restrict.mpr (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top.ne
    have hint_Ω := integrable_weakIntegrand d₀ ΩPlus.isOpen.measurableSet hc_nonneg uψ
    have hsplit : L uψ =
        (∫ x in (ΩPlus : Set E), (⟪∇ gPlus x, ∇ (ψ : E → ℝ) x⟫_ℝ + Δ gPlus x * ψ x)) +
          ∫ x in (ΩMinus : Set E), (⟪∇ gM0 x, ∇ (ψ : E → ℝ) x⟫_ℝ + Δ gM0 x * ψ x) := by
      refine (congrArg (fun μ ↦ ∫ x, (jumpDiffusion d₀ (ΩPlus : Set E) x *
        ⟪W1p.gradient c x, W1p.gradient uψ x⟫_ℝ + (ΩPlus : Set E).indicator
          (fun _ ↦ monodRate (W1p.value c x) * W1p.value uψ x) x) ∂μ) hres_eq).trans ?_
      rw [setIntegral_union hdisj ΩMinus.isOpen.measurableSet
        (hint_Ω.mono_measure ((Measure.restrict_mono subset_union_left le_rfl).trans_eq
          hres_eq.symm))
        (hint_Ω.mono_measure ((Measure.restrict_mono subset_union_right le_rfl).trans_eq
          hres_eq.symm))]
      congr 1
      · refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem ΩPlus.isOpen.measurableSet, hvalP, hgradP,
          ae_restrict_of_ae_restrict_of_subset hsubP hval_ψ,
          ae_restrict_of_ae_restrict_of_subset hsubP hgrad_ψ] with x hx hvc hgc hvψ hgψ
        rw [jumpDiffusion_of_mem d₀ hx, one_mul, indicator_of_mem hx, hgc, hgψ, hvc, hvψ,
          sub_eq_zero.mp (hpdeP x hx)]
      · refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem ΩMinus.isOpen.measurableSet, hgradM,
          ae_restrict_of_ae_restrict_of_subset hsubM hgrad_ψ] with x hx hgc hgψ
        have hxnotP := hdisj.notMem_of_mem_right hx
        have hlap_smul : Δ gM0 x = d₀ * Δ gMinus x := by
          dsimp only [gM0]; rw [laplacian_smul, smul_eq_mul]; exact hgM.contDiffAt
        dsimp only [gM0]
        rw [jumpDiffusion_of_notMem d₀ hxnotP, indicator_of_notMem hxnotP, add_zero, hgc, hgψ,
          gradient_const_smul, starRingEnd_apply, star_trivial, real_inner_smul_left, hlap_smul,
          hpdeM x hx, zero_mul, add_zero]
    rw [hsplit, gaussGreen_testFunction hgP ΩPlus.isOpen.measurableSet hperP ψ,
      gaussGreen_testFunction hgM0 ΩMinus.isOpen.measurableSet hperM ψ]
    let Sin : Set (⊤ : Opens E) := ((↑) : (⊤ : Opens E) → E) ⁻¹' (Ω : Set E)
    have hSin_m : MeasurableSet Sin :=
      Ω.isOpen.measurableSet.preimage continuous_subtype_val.measurable
    let μP := variationMeasure volume (⊤ : Opens E) ((ΩPlus : Set E).indicator 1)
    let μM := variationMeasure volume (⊤ : Opens E) ((ΩMinus : Set E).indicator 1)
    have hint_var {s : Set E} {g : E → ℝ} (hg : ContDiff ℝ 2 g) :
        Integrable (fun y : (⊤ : Opens E) ↦ ψ y * ⟪∇ g y, outerNormal volume ⊤ s y⟫_ℝ)
          (variationMeasure volume ⊤ (s.indicator 1)) :=
      (integrable_inner_polarDensity (μ := volume) (Ω := ⊤) (u := s.indicator 1)
        (ψ.continuous.smul (hg.continuous_gradient two_ne_zero)) ψ.hasCompactSupport.smul_right
        (subset_univ _)).neg.congr (ae_outerNormal_eq.mono fun y hy ↦ by
        simp [hy, real_inner_smul_left, inner_neg_right])
    have hintP : Integrable _ μP := hint_var hgP; have hintM : Integrable _ μM := hint_var hgM0
    rw [← integral_add_compl hSin_m hintP, ← integral_add_compl hSin_m hintM]
    have hint_cancel :
        (∫ y in Sin, ψ y * ⟪∇ gPlus y, outerNormal volume ⊤ (ΩPlus : Set E) y⟫_ℝ ∂μP) +
          ∫ y in Sin, ψ y * ⟪∇ gM0 y, outerNormal volume ⊤ (ΩMinus : Set E) y⟫_ℝ ∂μM = 0 := by
      have hemb := (Opens.isOpenEmbedding_of_le (le_top : Ω ≤ ⊤)).measurableEmbedding
      obtain ⟨huPT, hfinPT⟩ := locInt_and_finVar_indicator ΩPlus.isOpen.measurableSet hperP ⊤
      obtain ⟨huMT, hfinMT⟩ := locInt_and_finVar_indicator ΩMinus.isOpen.measurableSet hperM ⊤
      have hmapP := map_inclusion_variationMeasure huPT hfinPT (le_top : Ω ≤ ⊤)
      have hmapM := map_inclusion_variationMeasure huMT hfinMT (le_top : Ω ≤ ⊤)
      have hset_ae : (ΩMinus : Set E) =ᵐ[volume.restrict (Ω : Set E)] (ΩPlus : Set E)ᶜ := by
        rw [eventuallyEqSet_iff, ae_restrict_iff' Ω.isOpen.measurableSet, ae_iff]
        refine measure_mono_null (fun x hx ↦ ?_) hnull
        simp only [mem_ofPred_eq, not_imp, mem_compl_iff] at hx
        exact ⟨hx.1, fun hu ↦ hx.2 (hu.elim
          (fun hxP ↦ ⟨fun hM ↦ absurd hM (hdisj.notMem_of_mem_left hxP),
            fun hnotP ↦ absurd hxP hnotP⟩)
          (fun hxM ↦ ⟨fun _ ↦ hdisj.notMem_of_mem_right hxM, fun _ ↦ hxM⟩))⟩
      have hind_ae : (ΩMinus : Set E).indicator (1 : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
          fun x ↦ 1 - (ΩPlus : Set E).indicator 1 x :=
        (indicator_ae_eq_of_ae_eq_set hset_ae).trans (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ (ΩPlus : Set E) <;> simp [hx])
      have hvar_eq := (variationMeasure_congr_ae hind_ae).trans (variationMeasure_const_sub 1)
      let νP := variationMeasure volume Ω ((ΩPlus : Set E).indicator 1)
      let inc := inclusion (SetLike.coe_subset_coe.2 (le_top : Ω ≤ ⊤))
      have hresM : μM.restrict Sin = νP.map inc :=
        hmapM.symm.trans (congrArg (Measure.map inc) hvar_eq)
      have hiP : (∫ y in Sin, ψ y * ⟪∇ gPlus y, outerNormal volume ⊤ (ΩPlus : Set E) y⟫_ℝ ∂μP) =
          ∫ y : Ω, ψ (inc y) * ⟪∇ gPlus (inc y),
            outerNormal volume ⊤ (ΩPlus : Set E) (inc y)⟫_ℝ ∂νP :=
        (hmapP.symm : μP.restrict Sin = νP.map inc) ▸ hemb.integral_map _
      have hiM : (∫ y in Sin, ψ y * ⟪∇ gM0 y, outerNormal volume ⊤ (ΩMinus : Set E) y⟫_ℝ ∂μM) =
          ∫ y : Ω, ψ (inc y) * ⟪∇ gM0 (inc y),
            outerNormal volume ⊤ (ΩMinus : Set E) (inc y)⟫_ℝ ∂νP := hresM ▸ hemb.integral_map _
      rw [hiP, hiM]
      refine (integral_add (hemb.integrable_map_iff.mp (hmapP.symm ▸ hintP.restrict))
        (hemb.integrable_map_iff.mp (hresM ▸ hintM.restrict))).symm.trans
        (integral_eq_zero_of_ae ?_)
      have hnM_comp := hvar_eq ▸ outerNormal_top_comp_inclusion (Ω := Ω)
        ΩMinus.isOpen.measurableSet hperM
      filter_upwards [ae_mem_reducedBoundary (μ := volume) (Ω := Ω) (s := (ΩPlus : Set E)),
        outerNormal_top_comp_inclusion (Ω := Ω) ΩPlus.isOpen.measurableSet hperP, hnM_comp]
        with y hy_rb hyP hyM
      have hy_rb' : (y : E) ∈ reducedBoundary volume Ω (ΩPlus : Set E) := hy_rb
      dsimp only [Function.comp_apply, inc, gM0, Pi.zero_apply]
      rw [hyP, hyM, outerNormal_congr_ae hset_ae, outerNormal_compl hy_rb', gradient_const_smul,
        starRingEnd_apply, star_trivial, real_inner_smul_left, inner_neg_right]
      have hf := hflux y hy_rb'; rw [interfaceFluxJump_def] at hf; rw [sub_eq_zero.mp hf]; ring
    have hrearr : ∀ a b c d : ℝ, a + c = 0 → (a + b) + (c + d) = b + d := by intros; linarith
    rw [hrearr _ _ _ _ hint_cancel]
    exact (abs_add_le _ _).trans ((add_le_add (hKP ψ) (hKM ψ)).trans_eq (add_mul _ _ _).symm)
  have hb := hbound ξ
  rwa [(mem_testSubspace_iff hd hΩ ΓD ξ).mp hξ, norm_zero, mul_zero, abs_nonpos_iff] at hb
/-- Classical-to-minimizer implication `(iii) → (i)`: every `IsClassicalInterfaceSolution` on a
finite-perimeter colony-agar partition of `Ω` minimizes `steadyEnergy` over `AdmissibleConc`. -/
theorem isSteadyMinimizer_of_isClassicalInterfaceSolution
    {ΩPlus ΩMinus : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsubP : ΩPlus ≤ Ω) (hsubM : ΩMinus ≤ Ω)
    (hdisj : Disjoint (ΩPlus : Set (EuclideanSpace ℝ (Fin d))) ΩMinus)
    (hnull : volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ (↑ΩPlus ∪ ↑ΩMinus)) = 0)
    (hperP : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩPlus < ⊤)
    (hperM : perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↑ΩMinus < ⊤)
    {d₀ : ℝ} (hd₀ : 0 ≤ d₀) {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD : MeasurableSet ΓD)
    {c₀ c : W1p volume Ω 2} {gPlus gMinus : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcl : IsClassicalInterfaceSolution hd ΩPlus ΩMinus hΩ d₀ ΓD c₀ c gPlus gMinus) :
    IsSteadyMinimizer hd hΩ d₀ ↑ΩPlus ΓD c₀ c :=
  isSteadyMinimizer_of_isSteadyWeakSolution hd hΩ hd₀ ΩPlus.isOpen.measurableSet
    (isSteadyWeakSolution_of_isClassicalInterfaceSolution hd hΩ hsubP hsubM hdisj hnull hperP
      hperM hd₀ hΓD hcl)
end ClassicalInterface
end Papers.arxiv_2608_22640
