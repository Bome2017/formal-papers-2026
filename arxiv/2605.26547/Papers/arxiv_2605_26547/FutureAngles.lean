module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haishan Ye, "High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order
Stochastic Gradient Descent", arXiv:2605.26547v2, https://arxiv.org/abs/2605.26547. Original paper
copyright (c) 2026 Haishan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2605_26547/README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2605_26547.Defs
public import Papers.arxiv_2605_26547.SubGaussianNoise

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Papers.arxiv_2605_26547.BetaProjection
import Papers.arxiv_2605_26547.ProjectionSums
import Papers.arxiv_2605_26547.StochasticAlgorithm
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Future Angle Innovations and Enlarged Filtration

* `Papers.arxiv_2605_26547.stronglyMeasurable_zoDirProj_zoStochIter`,
  `Papers.arxiv_2605_26547.measurable_zoDirProj_zoStochIter`: measurability of `ζ_t`.
* `Papers.arxiv_2605_26547.condExp_comp_zoDirProj_zoPreDirFiltration`,
  `Papers.arxiv_2605_26547.condExp_prod_zoDirProj_zoPostStepFiltration`,
  `Papers.arxiv_2605_26547.condExp_indicator_future_angles_zoPostStepFiltration`,
  `Papers.arxiv_2605_26547.condExp_comp_future_angles_zoPostStepFiltration`,
  `Papers.arxiv_2605_26547.condExp_comp_future_angles_zoPostDirFiltration`: conditional Beta
  product law (`\label{lem:future_angle_innovations}`, Part 1).
* `Papers.arxiv_2605_26547.zoAngleEnlargedFiltration`: angle-enlarged filtration `ℋ_k`.
* `Papers.arxiv_2605_26547.condExp_zoAngleEnlargedFiltration_eq_zoPostDirFiltration`,
  `Papers.arxiv_2605_26547.condExp_zoStochNoise_zoStochIter_zoAngleEnlargedFiltration`,
  `Papers.arxiv_2605_26547.condExp_exp_mul_norm_sq_zoStochNoise_zoAngleEnlargedFiltration`,
  `Papers.arxiv_2605_26547.condExp_exp_inner_sub_le_zoAngleEnlargedFiltration`: conditional noise
  preservation under `ℋ_k` (`\label{lem:future_angle_innovations}`, Part 2).

## Source correspondence

* `\label{lem:future_angle_innovations}` (`zo_hp_stochastic_subgaussian_arxiv.tex:L1218-1248`,
  `L3294-3458`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_26547

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Measurability Helpers and Single-Step Beta Law -/

section MeasurabilityAndSingleStep

private def clampUnit (x : ℝ) : ℝ :=
  max 0 (min x 1)

private lemma measurable_clampUnit : Measurable clampUnit :=
  (continuous_const.max (continuous_id.min continuous_const)).measurable

private lemma clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private lemma clampUnit_eq_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    clampUnit x = x := by
  dsimp [clampUnit]
  rw [min_eq_left hx.2, max_eq_right hx.1]

private lemma isProbabilityMeasure_map' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩

/-- Strong measurability of the directional alignment angle
`ω ↦ zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀` with respect to
`zoPostDirFiltration u ξ t` (`ℱ_t^u`). -/
theorem stronglyMeasurable_zoDirProj_zoStochIter
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    (hu : ∀ s, Measurable (u s)) (hξ : ∀ s, Measurable (ξ s)) (t : ℕ) :
    StronglyMeasurable[zoPostDirFiltration u ξ t]
      (fun ω ↦ zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀) := by
  have hunit_pre : StronglyMeasurable[zoPreDirFiltration u ξ t]
      (fun ω ↦ zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ t ω) e₀) :=
    stronglyMeasurable_zoUnitDir_zoStochIter hL hf hF hu hξ stronglyMeasurable_const
  have hunit_post : StronglyMeasurable[zoPostDirFiltration u ξ t]
      (fun ω ↦ zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ t ω) e₀) :=
    hunit_pre.mono (zoPreDirFiltration_le_zoPostDirFiltration u ξ t)
  have hu_post : StronglyMeasurable[zoPostDirFiltration u ξ t] (u t) :=
    stronglyMeasurable_u_zoPostDirFiltration hu ξ t
  have hproj := stronglyMeasurable_sq_inner_div_norm_sq hu_post hunit_post
  simpa only [zoDirProj_eq_sq_inner_zoUnitDir] using hproj

/-- Ambient measurability of `ω ↦ zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀`. -/
theorem measurable_zoDirProj_zoStochIter
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    (hu : ∀ s, Measurable (u s)) (hξ : ∀ s, Measurable (ξ s)) (t : ℕ) :
    Measurable (fun ω ↦ zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀) :=
  (stronglyMeasurable_zoDirProj_zoStochIter hL hf hF hu hξ t).measurable.mono
    ((zoPostDirFiltration u ξ).le t) le_rfl

private lemma measurable_clamp_proj_prod_meas {d : ℕ} {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      clampUnit p.1.1 * h (clampUnit (⟪p.2, p.1.2⟫_ℝ ^ 2 / ‖p.2‖ ^ 2))) := by
  have h1 : Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      clampUnit p.1.1) :=
    measurable_clampUnit.comp (measurable_fst.comp measurable_fst)
  have hnum : Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      ⟪p.2, p.1.2⟫_ℝ ^ 2) :=
    ((continuous_snd.inner (continuous_snd.comp continuous_fst)).pow 2).measurable
  have hden : Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2‖ ^ 2) :=
    (continuous_snd.norm.pow 2).measurable
  exact h1.mul ((hh.comp measurable_clampUnit).comp (hnum.div hden))

/-- Conditional expectation of any measurable function bounded on `[0, 1]` applied to
`⟪u t ω, a ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2` given `ℱ t` equals the corresponding `Beta(1 / 2, (d - 1) / 2)`
integral when `d ≥ 2`. -/
private lemma condExp_comp_sq_inner_div_norm_sq_ae_eq_of_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {d : ℕ} (hd : 2 ≤ d)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hu_meas : ∀ t, Measurable (u t))
    (hu_indep : ∀ t, ProbabilityTheory.Indep (ℱ t) (MeasurableSpace.comap (u t) inferInstance) P)
    (hu : ∀ t, ProbabilityTheory.HasLaw (u t)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    {t : ℕ} {a : Ω → EuclideanSpace ℝ (Fin d)}
    (ha_meas : StronglyMeasurable[ℱ t] a) (ha_norm : ∀ ω, ‖a ω‖ = 1)
    {h : ℝ → ℝ} (hh : Measurable h) {M : ℝ} (hh_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |h x| ≤ M) :
    P[fun ω ↦ h (⟪u t ω, a ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2) | ℱ t] =ᵐ[P]
      fun _ ↦ ∫ x, h x ∂ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  let μβ := ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)
  let c : ℝ := ∫ x, h x ∂μβ
  have hm_le : ℱ t ≤ mΩ := ℱ.le t
  let f : Ω → ℝ := fun ω ↦ h (⟪u t ω, a ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2)
  have hf_meas : Measurable f :=
    hh.comp (stronglyMeasurable_sq_inner_div_norm_sq
      (hu_meas t).stronglyMeasurable (ha_meas.mono hm_le)).measurable
  have hf_int : Integrable f P := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable M (ae_of_all _ fun ω ↦ ?_)
    exact hh_bd _ (sq_inner_div_norm_sq_mem_Icc (u t ω) (ha_norm ω))
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm_le hf_int
    (fun s _ _ ↦ (integrable_const c).integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable
  have hs0 : MeasurableSet s := hm_le s hs
  let ind : Ω → ℝ := s.indicator fun _ ↦ (1 : ℝ)
  have hind_m : Measurable[ℱ t] ind := by
    let _ : MeasurableSpace Ω := ℱ t
    exact measurable_const.indicator hs
  let Y : Ω → ℝ × EuclideanSpace ℝ (Fin d) := fun ω ↦ (ind ω, a ω)
  have hY_m : Measurable[ℱ t] Y := hind_m.prodMk ha_meas.measurable
  have hY_m0 : Measurable Y := hY_m.mono hm_le le_rfl
  have hindep_Yu : ProbabilityTheory.IndepFun Y (u t) P :=
    (ProbabilityTheory.IndepFun_iff_Indep Y (u t) P).mpr
      (ProbabilityTheory.indep_of_indep_of_le_left (hu_indep t) hY_m.comap_le)
  have hmap_prod : P.map (fun ω ↦ (Y ω, u t ω)) = (P.map Y).prod γ := by
    rw [hindep_Yu.map_prod_eq_prod_map_map hY_m0.aemeasurable (hu_meas t).aemeasurable,
      (hu t).map_eq]
  let Φ : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    clampUnit p.1.1 * h (clampUnit (⟪p.2, p.1.2⟫_ℝ ^ 2 / ‖p.2‖ ^ 2))
  have hΦ_meas : Measurable Φ := measurable_clamp_proj_prod_meas hh
  let _ : IsProbabilityMeasure (P.map Y) := isProbabilityMeasure_map' hY_m0
  have hΦ_int : Integrable Φ ((P.map Y).prod γ) := by
    refine Integrable.of_bound hΦ_meas.aestronglyMeasurable M (ae_of_all _ fun p ↦ ?_)
    have hcl := clampUnit_mem_Icc p.1.1
    have hh_norm : |h (clampUnit (⟪p.2, p.1.2⟫_ℝ ^ 2 / ‖p.2‖ ^ 2))| ≤ M :=
      hh_bd _ (clampUnit_mem_Icc _)
    rw [Real.norm_eq_abs]; dsimp [Φ]; rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (by rw [abs_of_nonneg hcl.1]; exact hcl.2)).trans hh_norm
  have hΦ_comp (ω : Ω) : Φ (Y ω, u t ω) = s.indicator f ω := by
    dsimp [Φ, Y, ind, f]
    rw [clampUnit_eq_of_mem_Icc (sq_inner_div_norm_sq_mem_Icc (u t ω) (ha_norm ω))]
    by_cases hω : ω ∈ s <;> simp [hω, clampUnit_eq_of_mem_Icc ⟨zero_le_one, le_rfl⟩,
      clampUnit_eq_of_mem_Icc ⟨le_rfl, zero_le_one⟩]
  have hf_rhs : ∫ ω in s, f ω ∂P = ∫ p, Φ p ∂((P.map Y).prod γ) := by
    rw [← integral_indicator hs0]
    simp_rw [← hΦ_comp]
    rw [← hmap_prod, integral_map (hY_m0.prodMk (hu_meas t)).aemeasurable]
    simpa [hmap_prod] using hΦ_int.aestronglyMeasurable
  have hy_norm_ae : ∀ᵐ y : ℝ × EuclideanSpace ℝ (Fin d) ∂(P.map Y), ‖y.2‖ = 1 :=
    (ae_map_iff hY_m0.aemeasurable
      (measurableSet_eq_fun measurable_snd.norm measurable_const)).mpr (ae_of_all _ ha_norm)
  have hinner_eq : (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ z : EuclideanSpace ℝ (Fin d), Φ (y, z) ∂γ) =ᵐ[P.map Y]
      fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ clampUnit y.1 * c := by
    filter_upwards [hy_norm_ae] with y hy
    dsimp [Φ]; rw [integral_const_mul]; congr 1
    simp_rw [fun z ↦ clampUnit_eq_of_mem_Icc (sq_inner_div_norm_sq_mem_Icc z hy)]
    exact (hasLaw_sq_inner_div_norm_sq_betaMeasure hd hy
      (ProbabilityTheory.HasLaw.id (μ := γ))).integral_comp hh.aestronglyMeasurable
  rw [hf_rhs, integral_prod Φ hΦ_int, integral_congr_ae hinner_eq, integral_mul_const]
  have hmap_fst : ∫ y : ℝ × EuclideanSpace ℝ (Fin d), clampUnit y.1 ∂(P.map Y) = P.real s := by
    change ∫ y : ℝ × EuclideanSpace ℝ (Fin d), (clampUnit ∘ Prod.fst) y ∂(P.map Y) = P.real s
    rw [integral_map hY_m0.aemeasurable
      (measurable_clampUnit.comp measurable_fst).aestronglyMeasurable]
    have hind_clamp (ω : Ω) : (clampUnit ∘ Prod.fst) (Y ω) = ind ω := by
      dsimp [Y, ind]
      by_cases hω : ω ∈ s <;> simp [hω, clampUnit_eq_of_mem_Icc ⟨zero_le_one, le_rfl⟩,
        clampUnit_eq_of_mem_Icc ⟨le_rfl, zero_le_one⟩]
    simp_rw [hind_clamp]
    rw [integral_indicator hs0, setIntegral_const, smul_eq_mul, mul_one]
  rw [hmap_fst, setIntegral_const, smul_eq_mul]

/-- Single-step conditional Beta law for `h (ζ_t)` given `zoPreDirFiltration u ξ t` (`ℱ_t^-`). -/
theorem condExp_comp_zoDirProj_zoPreDirFiltration
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1)
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (t : ℕ) {h : ℝ → ℝ} (hh : Measurable h) {M : ℝ} (hh_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |h x| ≤ M) :
    P[fun ω ↦ h (zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀) |
        zoPreDirFiltration u ξ t] =ᵐ[P]
      fun _ ↦ ∫ x, h x ∂ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let a : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    zoUnitDir f (zoStochIter F μ T₀ α x₀ u ξ t ω) e₀
  have ha_meas : StronglyMeasurable[zoPreDirFiltration u ξ t] a :=
    stronglyMeasurable_zoUnitDir_zoStochIter hL hf hF hu_meas hξ_meas stronglyMeasurable_const
  have ha_norm : ∀ ω, ‖a ω‖ = 1 := fun ω ↦ norm_zoUnitDir f _ he₀
  have hu_indep : ∀ s, ProbabilityTheory.Indep (zoPreDirFiltration u ξ s)
      (MeasurableSpace.comap (u s) inferInstance) P :=
    fun s ↦ indep_zoPreDirFiltration_u hu_meas hξ_meas hindep s
  have heq : (fun ω ↦ h (zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀)) =
      fun ω ↦ h (⟪u t ω, a ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2) := by
    ext ω
    rw [zoDirProj_eq_sq_inner_zoUnitDir]
  rw [heq]
  exact condExp_comp_sq_inner_div_norm_sq_ae_eq_of_measurable hd hu_meas hu_indep hu_law
    ha_meas ha_norm hh hh_bd

end MeasurabilityAndSingleStep

/-! ### 2. Conditional Beta Product Law (`\label{lem:future_angle_innovations}`, Part 1) -/

section ConditionalBetaProductLaw

private lemma condExp_prod_zoDirProj_Ico_add
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1)
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (k m : ℕ) {h : ℕ → ℝ → ℝ}
    (hh_meas : ∀ t ∈ Finset.Ico (k + 1) (k + 1 + m), Measurable (h t))
    (hh_bd : ∀ t ∈ Finset.Ico (k + 1) (k + 1 + m),
      ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |h t x| ≤ C) :
    P[fun ω ↦ ∏ t ∈ Finset.Ico (k + 1) (k + 1 + m),
          h t (zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀) |
        zoPostStepFiltration u ξ k] =ᵐ[P]
      fun _ ↦ ∏ t ∈ Finset.Ico (k + 1) (k + 1 + m),
        ∫ x, h t x ∂ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let μβ := ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)
  let ζ : ℕ → Ω → ℝ := fun t ω ↦
    zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀
  induction m with
  | zero =>
    simp only [Nat.add_zero, Finset.Ico_self, Finset.prod_empty]
    exact EventuallyEq.of_eq (condExp_const ((zoPostStepFiltration u ξ).le k) (1 : ℝ))
  | succ m ih =>
    have hmem_succ : ∀ t ∈ Finset.Ico (k + 1) (k + 1 + m),
        t ∈ Finset.Ico (k + 1) (k + 1 + (m + 1)) := fun t ht ↦ by
      rw [Finset.mem_Ico] at ht ⊢
      exact ⟨ht.1, Nat.lt_succ_of_lt ht.2⟩
    have ih' := ih (fun t ht ↦ hh_meas t (hmem_succ t ht))
      (fun t ht ↦ hh_bd t (hmem_succ t ht))
    let K' : ℕ := k + 1 + m
    have hK'_mem : K' ∈ Finset.Ico (k + 1) (K' + 1) := by
      rw [Finset.mem_Ico]
      exact ⟨Nat.le_add_right _ _, Nat.lt_succ_self _⟩
    have hIco_split : Finset.Ico (k + 1) (K' + 1) = insert K' (Finset.Ico (k + 1) K') := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hK'_not_mem : K' ∉ Finset.Ico (k + 1) K' := by
      simp [Finset.mem_Ico]
    let pref : Ω → ℝ := fun ω ↦ ∏ t ∈ Finset.Ico (k + 1) K', h t (ζ t ω)
    let tail : Ω → ℝ := fun ω ↦ h K' (ζ K' ω)
    have hsplit_fun :
        (fun ω ↦ ∏ t ∈ Finset.Ico (k + 1) (k + 1 + (m + 1)), h t (ζ t ω)) =
        fun ω ↦ pref ω * tail ω := by
      ext ω
      change (∏ t ∈ Finset.Ico (k + 1) (K' + 1), h t (ζ t ω)) = pref ω * tail ω
      rw [hIco_split, Finset.prod_insert hK'_not_mem]
      ring
    have hpref_sm : StronglyMeasurable[zoPreDirFiltration u ξ K'] pref := by
      have hterm : ∀ t ∈ Finset.Ico (k + 1) K',
          Measurable[zoPreDirFiltration u ξ K'] (fun ω ↦ h t (ζ t ω)) := by
        intro t ht
        rw [Finset.mem_Ico] at ht
        have hζ_post : Measurable[zoPostDirFiltration u ξ t] (ζ t) :=
          (stronglyMeasurable_zoDirProj_zoStochIter hL hf hF hu_meas hξ_meas t).measurable
        have hle1 : zoPostDirFiltration u ξ t ≤ zoPreDirFiltration u ξ (t + 1) := by
          rw [← zoPostStepFiltration_apply]
          exact zoPostDirFiltration_le_zoPostStepFiltration u ξ t
        have hle2 : zoPreDirFiltration u ξ (t + 1) ≤ zoPreDirFiltration u ξ K' :=
          (zoPreDirFiltration u ξ).mono ht.2
        exact (hh_meas t (hmem_succ t (Finset.mem_Ico.mpr ht))).comp
          (hζ_post.mono (hle1.trans hle2) le_rfl)
      exact (Finset.measurable_prod (Finset.Ico (k + 1) K') hterm).stronglyMeasurable
    have hζ_mem : ∀ t ω, ζ t ω ∈ Set.Icc (0 : ℝ) 1 := fun t ω ↦
      ⟨zoDirProj_nonneg _ _ _ _, zoDirProj_le_one _ _ _ he₀⟩
    have hterm_int_bd : ∀ t ∈ Finset.Ico (k + 1) (K' + 1),
        ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, |h t (ζ t ω)| ≤ C := by
      intro t ht
      obtain ⟨C, hC⟩ := hh_bd t ht
      refine ⟨max C 0, le_max_right _ _, fun ω ↦ (hC _ (hζ_mem t ω)).trans (le_max_left _ _)⟩
    choose C_fn _hC_nn hC_bd using fun t (ht : t ∈ Finset.Ico (k + 1) (K' + 1)) ↦
      hterm_int_bd t ht
    have hpref_bd : ∃ Cp : ℝ, ∀ ω, |pref ω| ≤ Cp := by
      refine ⟨∏ t ∈ Finset.Ico (k + 1) K',
        if ht : t ∈ Finset.Ico (k + 1) (K' + 1) then C_fn t ht else 1, fun ω ↦ ?_⟩
      dsimp [pref]
      rw [Finset.abs_prod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun t ht ↦ ?_
      have ht' := hmem_succ t ht
      split_ifs with h_if
      · exact hC_bd t h_if ω
      · exact absurd ht' h_if
    obtain ⟨Cp, hCp⟩ := hpref_bd
    obtain ⟨Ct, _hCt_nn, hCt⟩ := hterm_int_bd K' hK'_mem
    have htail_meas : Measurable tail :=
      (hh_meas K' hK'_mem).comp (measurable_zoDirProj_zoStochIter hL hf hF hu_meas hξ_meas K')
    have htail_int : Integrable tail P :=
      Integrable.of_bound htail_meas.aestronglyMeasurable Ct (ae_of_all _ fun ω ↦ hCt ω)
    have hprod_meas : Measurable (fun ω ↦ pref ω * tail ω) :=
      (hpref_sm.measurable.mono ((zoPreDirFiltration u ξ).le K') le_rfl).mul htail_meas
    have hprod_int : Integrable (fun ω ↦ pref ω * tail ω) P := by
      refine Integrable.of_bound hprod_meas.aestronglyMeasurable (|Cp| * Ct)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hCp ω).trans (le_abs_self Cp)) (hCt ω) (abs_nonneg _) (abs_nonneg _)
    have hle_post : zoPostStepFiltration u ξ k ≤ zoPreDirFiltration u ξ K' := by
      rw [zoPostStepFiltration_apply]
      exact (zoPreDirFiltration u ξ).mono (Nat.le_add_right (k + 1) m)
    have htower : P[fun ω ↦ pref ω * tail ω | zoPostStepFiltration u ξ k] =ᵐ[P]
        P[P[fun ω ↦ pref ω * tail ω | zoPreDirFiltration u ξ K'] | zoPostStepFiltration u ξ k] :=
      (condExp_condExp_of_le hle_post ((zoPreDirFiltration u ξ).le K')).symm
    have hpull : P[fun ω ↦ pref ω * tail ω | zoPreDirFiltration u ξ K'] =ᵐ[P]
        fun ω ↦ pref ω * P[tail | zoPreDirFiltration u ξ K'] ω :=
      condExp_mul_of_stronglyMeasurable_left hpref_sm hprod_int htail_int
    obtain ⟨C_k', hC_k'⟩ := hh_bd K' hK'_mem
    have htail_ce := condExp_comp_zoDirProj_zoPreDirFiltration (μ := μ) (T₀ := T₀) (α := α)
      (x₀ := x₀) hd he₀ hL hf hF hu_meas hξ_meas hu_law hindep K' (hh_meas K' hK'_mem) hC_k'
    let c : ℝ := ∫ x, h K' x ∂μβ
    have hinner_eq : P[fun ω ↦ pref ω * tail ω | zoPreDirFiltration u ξ K'] =ᵐ[P]
        fun ω ↦ c * pref ω := by
      filter_upwards [hpull, htail_ce] with ω hp ht
      rw [hp]
      change pref ω * P[fun ω' ↦ h K' (ζ K' ω') | zoPreDirFiltration u ξ K'] ω = c * pref ω
      rw [ht]
      ring
    have hsmul_eq : P[fun ω ↦ c * pref ω | zoPostStepFiltration u ξ k] =ᵐ[P]
        fun ω ↦ c * P[pref | zoPostStepFiltration u ξ k] ω :=
      (condExp_smul (m := zoPostStepFiltration u ξ k) (μ := P) c pref).mono fun _ h ↦ h
    rw [hsplit_fun]
    have hfin : P[fun ω ↦ pref ω * tail ω | zoPostStepFiltration u ξ k] =ᵐ[P]
        fun _ ↦ ∏ t ∈ Finset.Ico (k + 1) (k + 1 + (m + 1)), ∫ x, h t x ∂μβ := by
      filter_upwards [htower, condExp_congr_ae hinner_eq, hsmul_eq, ih'] with ω ht hc hs hi
      rw [ht, hc, hs]
      change c * P[pref | zoPostStepFiltration u ξ k] ω =
        ∏ t ∈ Finset.Ico (k + 1) (K' + 1), ∫ x, h t x ∂μβ
      rw [hi, hIco_split, Finset.prod_insert hK'_not_mem]
    exact hfin

/-- **Conditional Beta product law (`\label{lem:future_angle_innovations}`, Part 1, product form)**:
conditional on `ℱ_k^+ = zoPostStepFiltration u ξ k`, the product `∏ t ∈ Ico (k + 1) K, h t (ζ t)`
of bounded measurable functions of the future directional angles has deterministic conditional
expectation `∏ t ∈ Ico (k + 1) K, ∫ x, h t x ∂Beta(1 / 2, (d - 1) / 2)`. -/
theorem condExp_prod_zoDirProj_zoPostStepFiltration
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1)
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (k K : ℕ) {h : ℕ → ℝ → ℝ}
    (hh_meas : ∀ t ∈ Finset.Ico (k + 1) K, Measurable (h t))
    (hh_bd : ∀ t ∈ Finset.Ico (k + 1) K, ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |h t x| ≤ C) :
    P[fun ω ↦ ∏ t ∈ Finset.Ico (k + 1) K,
          h t (zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀) |
        zoPostStepFiltration u ξ k] =ᵐ[P]
      fun _ ↦ ∏ t ∈ Finset.Ico (k + 1) K,
        ∫ x, h t x ∂ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases le_or_gt K (k + 1) with hle | hlt
  · have hempty : Finset.Ico (k + 1) K = ∅ := Finset.Ico_eq_empty_of_le hle
    simp only [hempty, Finset.prod_empty]
    exact EventuallyEq.of_eq (condExp_const ((zoPostStepFiltration u ξ).le k) (1 : ℝ))
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, K = k + 1 + m := ⟨K - (k + 1), by omega⟩
    subst hm
    exact condExp_prod_zoDirProj_Ico_add hd he₀ hL hf hF hu_meas hξ_meas hu_law hindep
      k m hh_meas hh_bd

/-- Continuous-function specialization of `condExp_prod_zoDirProj_zoPostStepFiltration`. -/
theorem condExp_prod_zoDirProj_zoPostStepFiltration_of_continuous
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1)
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (k K : ℕ) {h : ℕ → ℝ → ℝ}
    (hh_cont : ∀ t ∈ Finset.Ico (k + 1) K, Continuous (h t)) :
    P[fun ω ↦ ∏ t ∈ Finset.Ico (k + 1) K,
          h t (zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀) |
        zoPostStepFiltration u ξ k] =ᵐ[P]
      fun _ ↦ ∏ t ∈ Finset.Ico (k + 1) K,
        ∫ x, h t x ∂ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) := by
  refine condExp_prod_zoDirProj_zoPostStepFiltration hd he₀ hL hf hF hu_meas hξ_meas
    hu_law hindep k K (fun t ht ↦ (hh_cont t ht).measurable) fun t ht ↦ ?_
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) (hh_cont t ht).continuousOn
  exact ⟨M, fun x hx ↦ hM x hx⟩

private lemma map_restrict_future_angles_eq
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1)
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (k K : ℕ) {B : Set Ω} (hB : MeasurableSet[zoPostStepFiltration u ξ k] B) :
    (P.restrict B).map
        (fun ω (i : Fin (K - k - 1)) ↦
          zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ (k + 1 + i) ω) (u (k + 1 + i) ω) e₀) =
      P B • Measure.pi (fun _ : Fin (K - k - 1) ↦
        ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let μβ := ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have hd' : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
    linarith
  let _ : IsProbabilityMeasure μβ := isProbabilityMeasureBeta hα hβ
  let Z : Ω → (Fin (K - k - 1) → ℝ) := fun ω i ↦
    zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ (k + 1 + i) ω) (u (k + 1 + i) ω) e₀
  have hZ_meas : Measurable Z := measurable_pi_iff.mpr fun i ↦
    measurable_zoDirProj_zoStochIter hL hf hF hu_meas hξ_meas (k + 1 + i)
  have hB0 : MeasurableSet B := (zoPostStepFiltration u ξ).le k B hB
  by_cases hPB : P B = 0
  · have hres : P.restrict B = 0 := Measure.restrict_eq_zero.mpr hPB
    rw [hres, Measure.map_zero, hPB, zero_smul]
  · let Q : Measure (Fin (K - k - 1) → ℝ) := (P B)⁻¹ • ((P.restrict B).map Z)
    have hPB_lt : P B < ⊤ := measure_lt_top P B
    have _hQ_prob : IsProbabilityMeasure Q := by
      refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul, Measure.map_apply hZ_meas MeasurableSet.univ,
        Set.preimage_univ, Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hPB hPB_lt.ne]
    have hQ_eq_pi : Q = Measure.pi (fun _ : Fin (K - k - 1) ↦ μβ) := by
      refine (Measure.pi_eq (fun s hs ↦ ?_)).symm
      rw [smul_apply, smul_eq_mul,
        Measure.map_apply hZ_meas (MeasurableSet.univ_pi hs),
        Measure.restrict_apply (hZ_meas (MeasurableSet.univ_pi hs))]
      have hset_eq : (Z ⁻¹' Set.pi Set.univ s ∩ B) = B ∩ Z ⁻¹' Set.pi Set.univ s :=
        Set.inter_comm _ _
      rw [hset_eq]
      let h : ℕ → ℝ → ℝ := fun t x ↦
        if ht : k + 1 ≤ t ∧ t < K then
          (s ⟨t - (k + 1), by rw [Nat.sub_sub]; omega⟩).indicator (fun _ ↦ (1 : ℝ)) x
        else 1
      have hh_meas : ∀ t ∈ Finset.Ico (k + 1) K, Measurable (h t) := by
        intro t ht
        rw [Finset.mem_Ico] at ht
        dsimp only [h]
        simp only [ht, and_self, ↓reduceDIte]
        exact measurable_const.indicator (hs _)
      have hh_bd : ∀ t ∈ Finset.Ico (k + 1) K, ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |h t x| ≤ C := by
        intro t ht
        rw [Finset.mem_Ico] at ht
        refine ⟨1, fun x _ ↦ ?_⟩
        dsimp only [h]
        simp only [ht, and_self, ↓reduceDIte]
        by_cases hx : x ∈ s ⟨t - (k + 1), by rw [Nat.sub_sub]; omega⟩ <;> simp [hx]
      have hprod_ind :
          (fun ω ↦ ∏ t ∈ Finset.Ico (k + 1) K,
            h t (zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀)) =
          (Z ⁻¹' Set.pi Set.univ s).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        have hbij : ∏ t ∈ Finset.Ico (k + 1) K,
            h t (zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀) =
            ∏ i : Fin (K - k - 1), (s i).indicator (fun _ ↦ (1 : ℝ)) (Z ω i) := by
          refine Finset.prod_bij'
            (fun t ht ↦ ⟨t - (k + 1), by rw [Finset.mem_Ico] at ht; rw [Nat.sub_sub]; omega⟩)
            (fun i _ ↦ k + 1 + i) ?_ ?_ ?_ ?_ ?_
          · intro t _
            exact Finset.mem_univ _
          · intro i _
            rw [Finset.mem_Ico]
            have hi : (i : ℕ) < K - (k + 1) := by simpa [Nat.sub_sub] using i.isLt
            exact ⟨Nat.le_add_right _ _, by omega⟩
          · intro t ht
            rw [Finset.mem_Ico] at ht
            dsimp only
            omega
          · intro i _
            ext
            dsimp only
            omega
          · intro t ht
            rw [Finset.mem_Ico] at ht
            dsimp only [h, Z]
            split_ifs with h_if
            · have ht_eq : k + 1 + (t - (k + 1)) = t := by omega
              simp only [ht_eq]
            · exact absurd ht h_if
        rw [hbij]
        by_cases hmem : Z ω ∈ Set.pi Set.univ s
        · have hmem' : ω ∈ Z ⁻¹' Set.pi Set.univ s := hmem
          rw [Set.indicator_of_mem hmem']
          exact Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hmem i (Set.mem_univ i)) _
        · have hmem' : ω ∉ Z ⁻¹' Set.pi Set.univ s := hmem
          rw [Set.indicator_of_notMem hmem']
          simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hmem
          obtain ⟨i, hi⟩ := hmem
          exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
      have hce := condExp_prod_zoDirProj_zoPostStepFiltration (μ := μ) (T₀ := T₀) (α := α)
        (x₀ := x₀) hd he₀ hL hf hF hu_meas hξ_meas hu_law hindep k K hh_meas hh_bd
      have hset_int :
          ∫ ω in B, (∏ t ∈ Finset.Ico (k + 1) K,
            h t (zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀)) ∂P =
          ∫ ω in B, P[fun ω' ↦ ∏ t ∈ Finset.Ico (k + 1) K,
            h t (zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω') (u t ω') e₀) |
            zoPostStepFiltration u ξ k] ω ∂P := by
        refine (setIntegral_condExp ((zoPostStepFiltration u ξ).le k) ?_ hB).symm
        rw [hprod_ind]
        exact (integrable_const (1 : ℝ)).indicator (hZ_meas (MeasurableSet.univ_pi hs))
      have hrhs_int :
          ∫ ω in B, P[fun ω' ↦ ∏ t ∈ Finset.Ico (k + 1) K,
            h t (zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω') (u t ω') e₀) |
            zoPostStepFiltration u ξ k] ω ∂P =
          P.real B * ∏ i : Fin (K - k - 1), μβ.real (s i) := by
        rw [setIntegral_congr_ae hB0 (hce.mono fun ω hω _ ↦ hω), setIntegral_const, smul_eq_mul]
        congr 1
        refine Finset.prod_bij'
          (fun t ht ↦ ⟨t - (k + 1), by rw [Finset.mem_Ico] at ht; rw [Nat.sub_sub]; omega⟩)
          (fun i _ ↦ k + 1 + i) (fun _ _ ↦ Finset.mem_univ _)
          (fun i _ ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by
            have hi : (i : ℕ) < K - (k + 1) := by simpa [Nat.sub_sub] using i.isLt
            omega⟩)
          (fun t ht ↦ by rw [Finset.mem_Ico] at ht; dsimp only; omega)
          (fun i _ ↦ by ext; dsimp only; omega) fun t ht ↦ ?_
        rw [Finset.mem_Ico] at ht
        dsimp only [h]
        split_ifs with h_if
        · rw [integral_indicator (hs _), setIntegral_const, smul_eq_mul, mul_one]
        · exact absurd ht h_if
      have hlhs_int :
          ∫ ω in B, (Z ⁻¹' Set.pi Set.univ s).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
          P.real (B ∩ Z ⁻¹' Set.pi Set.univ s) := by
        rw [setIntegral_indicator (hZ_meas (MeasurableSet.univ_pi hs)),
          setIntegral_const, smul_eq_mul, mul_one]
      have hreal_eq : P.real (B ∩ Z ⁻¹' Set.pi Set.univ s) =
          P.real B * ∏ i : Fin (K - k - 1), μβ.real (s i) := by
        rw [← hlhs_int, ← hprod_ind, hset_int, hrhs_int]
      have henn_eq : P (B ∩ Z ⁻¹' Set.pi Set.univ s) = P B * ∏ i : Fin (K - k - 1), μβ (s i) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P (B ∩ Z ⁻¹' Set.pi Set.univ s)),
          ← measureReal_def, hreal_eq, ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top P B)]
        congr 1
        refine (ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ measureReal_nonneg).trans ?_
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μβ (s i))]
      rw [henn_eq, ← mul_assoc, ENNReal.inv_mul_cancel hPB hPB_lt.ne, one_mul]
    calc (P.restrict B).map Z
        = P B • ((P B)⁻¹ • (P.restrict B).map Z) := by
          rw [smul_smul, ENNReal.mul_inv_cancel hPB hPB_lt.ne, one_smul]
      _ = P B • Measure.pi (fun _ : Fin (K - k - 1) ↦ μβ) := by
          rw [← hQ_eq_pi]

/-- **Conditional Beta product law (`\label{lem:future_angle_innovations}`, Part 1, bounded
measurable `Measure.pi` form)**: for any `k, K : ℕ` and measurable function
`H : (Fin (K - k - 1) → ℝ) → ℝ` bounded on `[0, 1] ^ (K - k - 1)`,
`P[H (fun i ↦ ζ (k + 1 + i)) | ℱ_k^+] =ᵐ[P]
  fun _ ↦ ∫ z, H z ∂Beta(1 / 2, (d - 1) / 2)^{⊗(K-k-1)}`. -/
theorem condExp_comp_future_angles_zoPostStepFiltration
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1)
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (k K : ℕ) {H : (Fin (K - k - 1) → ℝ) → ℝ} (hH : Measurable H)
    {M : ℝ} (hH_bd : ∀ z ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1), |H z| ≤ M) :
    P[fun ω ↦ H (fun i : Fin (K - k - 1) ↦
          zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ (k + 1 + i) ω) (u (k + 1 + i) ω) e₀) |
        zoPostStepFiltration u ξ k] =ᵐ[P]
      fun _ ↦ ∫ z, H z ∂Measure.pi (fun _ : Fin (K - k - 1) ↦
        ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let μβ := ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have hd' : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
    linarith
  let _ : IsProbabilityMeasure μβ := isProbabilityMeasureBeta hα hβ
  let μpi := Measure.pi (fun _ : Fin (K - k - 1) ↦ μβ)
  let _ : IsProbabilityMeasure μpi := inferInstance
  let Z : Ω → (Fin (K - k - 1) → ℝ) := fun ω i ↦
    zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ (k + 1 + i) ω) (u (k + 1 + i) ω) e₀
  have hZ_meas : Measurable Z := measurable_pi_iff.mpr fun i ↦
    measurable_zoDirProj_zoStochIter hL hf hF hu_meas hξ_meas (k + 1 + i)
  have hZ_cube : ∀ ω, Z ω ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) := fun ω i _ ↦
    ⟨zoDirProj_nonneg _ _ _ _, zoDirProj_le_one _ _ _ he₀⟩
  have hHZ_int : Integrable (fun ω ↦ H (Z ω)) P :=
    Integrable.of_bound (hH.comp hZ_meas).aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ hH_bd _ (hZ_cube ω))
  let c : ℝ := ∫ z, H z ∂μpi
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((zoPostStepFiltration u ξ).le k) hHZ_int
    (fun B _ _ ↦ (integrable_const c).integrableOn) (fun B hB _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable
  have hmap := map_restrict_future_angles_eq (μ := μ) (T₀ := T₀) (α := α) (x₀ := x₀)
    hd he₀ hL hf hF hu_meas hξ_meas hu_law hindep k K hB
  have hlhs : ∫ ω in B, H (Z ω) ∂P = ∫ z, H z ∂((P.restrict B).map Z) :=
    (integral_map hZ_meas.aemeasurable hH.aestronglyMeasurable).symm
  rw [hlhs, hmap, integral_smul_measure, setIntegral_const, measureReal_def]

/-- **Conditional Beta product law (`\label{lem:future_angle_innovations}`, Part 1, set/event
form)**: for any measurable set `S : Set (Fin (K - k - 1) → ℝ)`,
`P[S.indicator 1 ∘ Z | ℱ_k^+] =ᵐ[P] fun _ ↦ (Beta(1 / 2, (d - 1) / 2)^{⊗(K-k-1)}).real S`. -/
theorem condExp_indicator_future_angles_zoPostStepFiltration
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1)
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (k K : ℕ) {S : Set (Fin (K - k - 1) → ℝ)} (hS : MeasurableSet S) :
    P[fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ))
          (fun i : Fin (K - k - 1) ↦
            zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ (k + 1 + i) ω) (u (k + 1 + i) ω) e₀) |
        zoPostStepFiltration u ξ k] =ᵐ[P]
      fun _ ↦ (Measure.pi (fun _ : Fin (K - k - 1) ↦
        ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2))).real S := by
  have hce := condExp_comp_future_angles_zoPostStepFiltration (μ := μ) (T₀ := T₀) (α := α)
    (x₀ := x₀) hd he₀ hL hf hF hu_meas hξ_meas hu_law hindep k K
    (H := S.indicator (fun _ ↦ (1 : ℝ))) (measurable_const.indicator hS)
    (M := 1) fun z _ ↦ by by_cases hz : z ∈ S <;> simp [hz]
  refine hce.trans (EventuallyEq.of_eq ?_)
  ext _
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]

/-- Tower-property version of `condExp_comp_future_angles_zoPostStepFiltration` conditioned on
`zoPostDirFiltration u ξ k` (`ℱ_k^u`). -/
theorem condExp_comp_future_angles_zoPostDirFiltration
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1)
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (k K : ℕ) {H : (Fin (K - k - 1) → ℝ) → ℝ} (hH : Measurable H)
    {M : ℝ} (hH_bd : ∀ z ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1), |H z| ≤ M) :
    P[fun ω ↦ H (fun i : Fin (K - k - 1) ↦
          zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ (k + 1 + i) ω) (u (k + 1 + i) ω) e₀) |
        zoPostDirFiltration u ξ k] =ᵐ[P]
      fun _ ↦ ∫ z, H z ∂Measure.pi (fun _ : Fin (K - k - 1) ↦
        ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have h12 := zoPostDirFiltration_le_zoPostStepFiltration u ξ k
  have h20 := (zoPostStepFiltration u ξ).le k
  have hpost := condExp_comp_future_angles_zoPostStepFiltration (μ := μ) (T₀ := T₀) (α := α)
    (x₀ := x₀) hd he₀ hL hf hF hu_meas hξ_meas hu_law hindep k K hH hH_bd
  have htow := (condExp_condExp_of_le h12 h20 (μ := P)
    (f := fun ω ↦ H (fun i : Fin (K - k - 1) ↦
      zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ (k + 1 + i) ω) (u (k + 1 + i) ω) e₀))).symm
  refine htow.trans ((condExp_congr_ae hpost).trans ?_)
  exact EventuallyEq.of_eq (condExp_const ((zoPostDirFiltration u ξ).le k) _)

end ConditionalBetaProductLaw

/-! ### 3. Angle-Enlarged Filtration and Noise Preservation
(`\label{lem:future_angle_innovations}`, Part 2) -/

section AngleEnlargedFiltration

/-- Angle-enlarged filtration `ℋ_k` (`zo_hp_stochastic_subgaussian_arxiv.tex:L3427-3434`):
* for `k < T`: `zoPostDirFiltration u ξ k ⊔ ⨆ t ∈ Finset.Ico (k + 1) T, comap (ζ_t)`,
* for `k ≥ T`: `zoPreDirFiltration u ξ k`. -/
def zoAngleEnlargedFiltration {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d : ℕ} (T : ℕ) (u : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ξ : ℕ → Ω → Ξ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (L μ T₀ α : ℝ) (x₀ e₀ : EuclideanSpace ℝ (Fin d))
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    (hu : ∀ s, Measurable (u s)) (hξ : ∀ s, Measurable (ξ s)) :
    MeasureTheory.Filtration ℕ mΩ where
  seq k :=
    if k < T then
      zoPostDirFiltration u ξ k ⊔
        ⨆ t ∈ Finset.Ico (k + 1) T,
          MeasurableSpace.comap
            (fun ω ↦ zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀)
            inferInstance
    else
      zoPreDirFiltration u ξ k
  mono' := monotone_nat_of_le_succ fun k ↦ by
    by_cases hk1 : k + 1 < T
    · have hk : k < T := Nat.lt_of_succ_lt hk1
      simp only [hk, hk1, ↓reduceIte]
      refine sup_le ?_ (iSup₂_le fun t ht ↦ ?_)
      · exact ((zoPostDirFiltration u ξ).mono (Nat.le_succ k)).trans le_sup_left
      · rw [Finset.mem_Ico] at ht
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · refine le_trans ?_ le_sup_left
          exact (stronglyMeasurable_zoDirProj_zoStochIter
            hL hf hF hu hξ (k + 1)).measurable.comap_le
        · refine le_trans ?_ le_sup_right
          exact le_iSup₂_of_le t (Finset.mem_Ico.mpr ⟨hlt, ht.2⟩) le_rfl
    · by_cases hk : k < T
      · have hkT : k + 1 = T := by omega
        have hempty : Finset.Ico (k + 1) T = ∅ := by rw [hkT, Finset.Ico_self]
        simp only [hk, hk1, ↓reduceIte, hempty, Finset.notMem_empty, iSup_false, iSup_bot,
          sup_bot_eq]
        rw [← zoPostStepFiltration_apply]
        exact zoPostDirFiltration_le_zoPostStepFiltration u ξ k
      · have hk1_ge : ¬k + 1 < T := hk1
        simp only [hk, hk1_ge, ↓reduceIte]
        exact (zoPreDirFiltration u ξ).mono (Nat.le_succ k)
  le' k := by
    by_cases hk : k < T
    · simp only [hk, ↓reduceIte]
      refine sup_le ((zoPostDirFiltration u ξ).le k) (iSup₂_le fun t _ ↦ ?_)
      exact (measurable_zoDirProj_zoStochIter hL hf hF hu hξ t).comap_le
    · simp only [hk, ↓reduceIte]
      exact (zoPreDirFiltration u ξ).le k

/-- Characterization of `zoAngleEnlargedFiltration` for `k < T`. -/
theorem zoAngleEnlargedFiltration_of_lt {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d : ℕ} {T : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    (hu : ∀ s, Measurable (u s)) (hξ : ∀ s, Measurable (ξ s)) {k : ℕ} (hk : k < T) :
    zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL hf hF hu hξ k =
      zoPostDirFiltration u ξ k ⊔
        ⨆ t ∈ Finset.Ico (k + 1) T,
          MeasurableSpace.comap
            (fun ω ↦ zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀)
            inferInstance := by
  change (if k < T then _ else _) = _
  simp [hk]

/-- Characterization of `zoAngleEnlargedFiltration` for `T ≤ k`. -/
theorem zoAngleEnlargedFiltration_of_ge {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d : ℕ} {T : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    (hu : ∀ s, Measurable (u s)) (hξ : ∀ s, Measurable (ξ s)) {k : ℕ} (hk : T ≤ k) :
    zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL hf hF hu hξ k =
      zoPreDirFiltration u ξ k := by
  change (if k < T then _ else _) = _
  simp [Nat.not_lt.mpr hk]

/-- For `k < T`, `zoPostDirFiltration u ξ k ≤ ℋ_k`. -/
theorem zoPostDirFiltration_le_zoAngleEnlargedFiltration
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d : ℕ} {T : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    (hu : ∀ s, Measurable (u s)) (hξ : ∀ s, Measurable (ξ s)) {k : ℕ} (hk : k < T) :
    zoPostDirFiltration u ξ k ≤
      zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL hf hF hu hξ k := by
  rw [zoAngleEnlargedFiltration_of_lt hL hf hF hu hξ hk]
  exact le_sup_left

/-- For all `k`, `zoPreDirFiltration u ξ k ≤ ℋ_k`. -/
theorem zoPreDirFiltration_le_zoAngleEnlargedFiltration
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d : ℕ} {T : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    (hu : ∀ s, Measurable (u s)) (hξ : ∀ s, Measurable (ξ s)) (k : ℕ) :
    zoPreDirFiltration u ξ k ≤
      zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL hf hF hu hξ k := by
  by_cases hk : k < T
  · exact (zoPreDirFiltration_le_zoPostDirFiltration u ξ k).trans
      (zoPostDirFiltration_le_zoAngleEnlargedFiltration hL hf hF hu hξ hk)
  · rw [zoAngleEnlargedFiltration_of_ge hL hf hF hu hξ (Nat.not_lt.mp hk)]

/-- For all `k`, `zoPostStepFiltration u ξ k ≤ ℋ (k + 1)`. -/
theorem zoPostStepFiltration_le_zoAngleEnlargedFiltration_succ
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d : ℕ} {T : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    (hu : ∀ s, Measurable (u s)) (hξ : ∀ s, Measurable (ξ s)) (k : ℕ) :
    zoPostStepFiltration u ξ k ≤
      zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL hf hF hu hξ (k + 1) := by
  rw [zoPostStepFiltration_apply]
  exact zoPreDirFiltration_le_zoAngleEnlargedFiltration hL hf hF hu hξ (k + 1)

/-- For `k ≤ t < T`, `ζ_t` is `ℋ_k`-strongly measurable. -/
theorem stronglyMeasurable_zoDirProj_zoAngleEnlargedFiltration
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d : ℕ} {T : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    (hu : ∀ s, Measurable (u s)) (hξ : ∀ s, Measurable (ξ s))
    {k t : ℕ} (hkt : k ≤ t) (htT : t < T) :
    StronglyMeasurable[zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL hf hF hu hξ k]
      (fun ω ↦ zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀) := by
  have hkT : k < T := lt_of_le_of_lt hkt htT
  rcases eq_or_lt_of_le hkt with rfl | hlt
  · exact (stronglyMeasurable_zoDirProj_zoStochIter hL hf hF hu hξ k).mono
      (zoPostDirFiltration_le_zoAngleEnlargedFiltration hL hf hF hu hξ hkT)
  · have hm : Measurable[zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL hf hF hu hξ k]
        (fun ω ↦ zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀) := by
      rw [measurable_iff_comap_le, zoAngleEnlargedFiltration_of_lt hL hf hF hu hξ hkT]
      exact le_sup_of_le_right (le_iSup₂_of_le t (Finset.mem_Ico.mpr ⟨hlt, htT⟩) le_rfl)
    exact hm.stronglyMeasurable

/-- For all `k`, `x_k = zoStochIter ... k` is `ℋ_k`-strongly measurable. -/
theorem stronglyMeasurable_zoStochIter_zoAngleEnlargedFiltration
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d : ℕ} {T : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    (hu : ∀ s, Measurable (u s)) (hξ : ∀ s, Measurable (ξ s)) (k : ℕ) :
    StronglyMeasurable[zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL hf hF hu hξ k]
      (zoStochIter F μ T₀ α x₀ u ξ k) :=
  (stronglyAdapted_zoStochIter hF hu hξ k).mono
    (zoPreDirFiltration_le_zoAngleEnlargedFiltration hL hf hF hu hξ k)

/-- For `k < T`, `u_k` is `ℋ_k`-strongly measurable. -/
theorem stronglyMeasurable_u_zoAngleEnlargedFiltration
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d : ℕ} {T : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    (hu : ∀ s, Measurable (u s)) (hξ : ∀ s, Measurable (ξ s)) {k : ℕ} (hk : k < T) :
    StronglyMeasurable[zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL hf hF hu hξ k]
      (u k) :=
  (stronglyMeasurable_u_zoPostDirFiltration hu ξ k).mono
    (zoPostDirFiltration_le_zoAngleEnlargedFiltration hL hf hF hu hξ hk)

private lemma zoAngleEnlargedFiltration_eq_sup_comap_future
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d : ℕ} {T : ℕ} {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    (hu : ∀ s, Measurable (u s)) (hξ : ∀ s, Measurable (ξ s)) {k : ℕ} (hk : k < T) :
    zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL hf hF hu hξ k =
      zoPostDirFiltration u ξ k ⊔
        MeasurableSpace.comap
          (fun ω (i : Fin (T - k - 1)) ↦
            zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ (k + 1 + i) ω) (u (k + 1 + i) ω) e₀)
          inferInstance := by
  let Z : Ω → (Fin (T - k - 1) → ℝ) := fun ω i ↦
    zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ (k + 1 + i) ω) (u (k + 1 + i) ω) e₀
  rw [zoAngleEnlargedFiltration_of_lt hL hf hF hu hξ hk]
  congr 1
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun t ht ↦ ?_
    rw [Finset.mem_Ico] at ht
    let i : Fin (T - k - 1) := ⟨t - (k + 1), by omega⟩
    have hcomp : (fun ω ↦ zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) e₀) =
        (fun z : Fin (T - k - 1) → ℝ ↦ z i) ∘ Z := by
      ext ω
      dsimp only [Z, Function.comp_apply, i]
      congr 2 <;> omega
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le
  · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun i ↦ ?_
    rw [MeasurableSpace.comap_comp]
    have hi : (i : ℕ) < T - (k + 1) := by simpa [Nat.sub_sub] using i.isLt
    exact le_iSup₂_of_le (k + 1 + i) (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩) le_rfl

/-- **Key conditional-expectation invariance lemma for `ℋ_k`**
(`\label{lem:future_angle_innovations}`, Part 2): for `k < T`, any integrable `g : Ω → ℝ` that is
`AEStronglyMeasurable` with respect to `zoPostStepFiltration u ξ k` (`ℱ_k^+`) satisfies
`P[g | ℋ_k] =ᵐ[P] P[g | ℱ_k^u]`. -/
theorem condExp_zoAngleEnlargedFiltration_eq_zoPostDirFiltration
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1)
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (T k : ℕ) (hk : k < T) {g : Ω → ℝ} (hg_int : Integrable g P)
    (hg_aesm : AEStronglyMeasurable[zoPostStepFiltration u ξ k] g
      (P.trim ((zoPostStepFiltration u ξ).le k))) :
    P[g | zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL hf hF hu_meas hξ_meas k] =ᵐ[P]
      P[g | zoPostDirFiltration u ξ k] := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let ℋ := zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL hf hF hu_meas hξ_meas
  let g' : Ω → ℝ := hg_aesm.mk g
  have hg'_sm : StronglyMeasurable[zoPostStepFiltration u ξ k] g' := hg_aesm.stronglyMeasurable_mk
  have hg'_eq : g =ᵐ[P] g' := ae_of_ae_trim ((zoPostStepFiltration u ξ).le k) hg_aesm.ae_eq_mk
  have hg'_int : Integrable g' P := hg_int.congr hg'_eq
  refine (condExp_congr_ae hg'_eq).trans ?_
  refine .trans ?_ (condExp_congr_ae hg'_eq.symm)
  have hm_u : zoPostDirFiltration u ξ k ≤ mΩ := (zoPostDirFiltration u ξ).le k
  have hm_ℋ : ℋ k ≤ mΩ := ℋ.le k
  have hm_uℋ : zoPostDirFiltration u ξ k ≤ ℋ k :=
    zoPostDirFiltration_le_zoAngleEnlargedFiltration hL hf hF hu_meas hξ_meas hk
  have hm_u_post : zoPostDirFiltration u ξ k ≤ zoPostStepFiltration u ξ k :=
    zoPostDirFiltration_le_zoPostStepFiltration u ξ k
  have hce_sm : StronglyMeasurable[ℋ k] (P[g' | zoPostDirFiltration u ξ k]) :=
    stronglyMeasurable_condExp.mono hm_uℋ
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm_ℋ hg'_int
    (fun D hD hDP ↦ integrable_condExp.integrableOn) (fun D hD _ ↦ ?_)
    hce_sm.aestronglyMeasurable
  let Z : Ω → (Fin (T - k - 1) → ℝ) := fun ω i ↦
    zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ (k + 1 + i) ω) (u (k + 1 + i) ω) e₀
  have hZ_meas : Measurable Z := measurable_pi_iff.mpr fun i ↦
    measurable_zoDirProj_zoStochIter hL hf hF hu_meas hξ_meas (k + 1 + i)
  let 𝒞 : Set (Set Ω) := {D' | ∃ A S, MeasurableSet[zoPostDirFiltration u ξ k] A ∧
    MeasurableSet S ∧ D' = A ∩ Z ⁻¹' S}
  have h𝒞_pi : IsPiSystem 𝒞 := by
    rintro D₁ ⟨A₁, S₁, hA₁, hS₁, rfl⟩ D₂ ⟨A₂, S₂, hA₂, hS₂, rfl⟩ _
    refine ⟨A₁ ∩ A₂, S₁ ∩ S₂, hA₁.inter hA₂, hS₁.inter hS₂, ?_⟩
    ext ω
    simp [Set.mem_inter_iff, and_assoc, and_left_comm]
  have hℋ_gen : ℋ k = MeasurableSpace.generateFrom 𝒞 := by
    rw [zoAngleEnlargedFiltration_eq_sup_comap_future hL hf hF hu_meas hξ_meas hk]
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro A hA
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨A, Set.univ, hA, MeasurableSet.univ, by simp⟩
    · rintro _ ⟨S, hS, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, S, MeasurableSet.univ, hS, (Set.univ_inter _).symm⟩
    · rintro D' ⟨A, S, hA, hS, rfl⟩
      exact (le_sup_left (a := zoPostDirFiltration u ξ k) A hA).inter
        (le_sup_right (b := MeasurableSpace.comap Z inferInstance) _ ⟨S, hS, rfl⟩)
  have hℋ_eq_aux : ∀ D, MeasurableSet[ℋ k] D →
      ∫ ω in D, P[g' | zoPostDirFiltration u ξ k] ω ∂P = ∫ ω in D, g' ω ∂P := by
    intro D hD
    refine MeasurableSpace.induction_on_inter hℋ_gen h𝒞_pi ?_ ?_ ?_ ?_ D hD
    · simp
    · rintro D' ⟨A, S, hA, hS, rfl⟩
      have hA_post : MeasurableSet[zoPostStepFiltration u ξ k] A := hm_u_post A hA
      have hA0 : MeasurableSet A := hm_u A hA
      have hS0 : MeasurableSet (Z ⁻¹' S) := hZ_meas hS
      let φ : Ω → ℝ := fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (Z ω)
      have hφ_meas : Measurable φ := (measurable_const.indicator hS).comp hZ_meas
      have hφ_bd : ∀ ω, |φ ω| ≤ 1 := fun ω ↦ by
        dsimp [φ]; by_cases hω : Z ω ∈ S <;> simp [hω]
      have hφ_int : Integrable φ P :=
        Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ hφ_bd ω)
      have hφ_ce := condExp_indicator_future_angles_zoPostStepFiltration (μ := μ) (T₀ := T₀)
        (α := α) (x₀ := x₀) hd he₀ hL hf hF hu_meas hξ_meas hu_law hindep k T hS
      let c : ℝ := (Measure.pi (fun _ : Fin (T - k - 1) ↦
        ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2))).real S
      have hpull_aux : ∀ {w : Ω → ℝ} (_hw_sm : StronglyMeasurable[zoPostStepFiltration u ξ k] w)
          (_hw_int : Integrable w P),
          ∫ ω in A ∩ Z ⁻¹' S, w ω ∂P = c * ∫ ω in A, w ω ∂P := by
        intro w hw_sm hw_int
        have hAw_sm : StronglyMeasurable[zoPostStepFiltration u ξ k] (A.indicator w) :=
          hw_sm.indicator hA_post
        have hAw_int : Integrable (A.indicator w) P := hw_int.indicator hA0
        have hprod_int : Integrable (fun ω ↦ A.indicator w ω * φ ω) P := by
          refine hAw_int.norm.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
          · exact (hAw_sm.mono ((zoPostStepFiltration u ξ).le k)).aestronglyMeasurable.mul
              hφ_meas.aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (hφ_bd ω)
        have hleft_eq : ∫ ω in A ∩ Z ⁻¹' S, w ω ∂P = ∫ ω, A.indicator w ω * φ ω ∂P := by
          rw [← integral_indicator (hA0.inter hS0)]
          congr 1; ext ω
          by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ Z ⁻¹' S <;>
            simp [h1, h2, φ, show Z ω ∈ S ↔ ω ∈ Z ⁻¹' S from Iff.rfl]
        have hpull := condExp_mul_of_stronglyMeasurable_left hAw_sm hprod_int hφ_int
        have hce_mul : P[fun ω ↦ A.indicator w ω * φ ω | zoPostStepFiltration u ξ k] =ᵐ[P]
            fun ω ↦ A.indicator w ω * c := by
          filter_upwards [hpull, hφ_ce] with ω hp hce
          change P[fun ω' ↦ A.indicator w ω' * φ ω' | zoPostStepFiltration u ξ k] ω =
            A.indicator w ω * P[φ | zoPostStepFiltration u ξ k] ω at hp
          rw [hp, hce]
        calc ∫ ω in A ∩ Z ⁻¹' S, w ω ∂P
            = ∫ ω, A.indicator w ω * φ ω ∂P := hleft_eq
          _ = ∫ ω, P[fun ω' ↦ A.indicator w ω' * φ ω' | zoPostStepFiltration u ξ k] ω ∂P :=
              (integral_condExp ((zoPostStepFiltration u ξ).le k)).symm
          _ = ∫ ω, A.indicator w ω * c ∂P := integral_congr_ae hce_mul
          _ = (∫ ω, A.indicator w ω ∂P) * c := integral_mul_const c _
          _ = c * ∫ ω in A, w ω ∂P := by rw [integral_indicator hA0, mul_comm]
      have h1 := hpull_aux (w := P[g' | zoPostDirFiltration u ξ k])
        (stronglyMeasurable_condExp.mono hm_u_post) integrable_condExp
      have h2 := hpull_aux hg'_sm hg'_int
      have h3 : ∫ ω in A, P[g' | zoPostDirFiltration u ξ k] ω ∂P = ∫ ω in A, g' ω ∂P :=
        setIntegral_condExp hm_u hg'_int hA
      rw [h1, h2, h3]
    · intro D' hD' hih
      have hD'0 : MeasurableSet D' := hm_ℋ D' hD'
      have hsum_ce := integral_add_compl hD'0
        (integrable_condExp (μ := P) (m := zoPostDirFiltration u ξ k) (f := g'))
      have hsum_g := integral_add_compl hD'0 hg'_int
      have htot : ∫ ω, P[g' | zoPostDirFiltration u ξ k] ω ∂P = ∫ ω, g' ω ∂P :=
        integral_condExp hm_u
      linarith
    · intro f_seq hdisj hf_meas hih
      have hf0 : ∀ i, MeasurableSet (f_seq i) := fun i ↦ hm_ℋ (f_seq i) (hf_meas i)
      rw [integral_iUnion hf0 hdisj (integrable_condExp.integrableOn),
        integral_iUnion hf0 hdisj hg'_int.integrableOn]
      exact tsum_congr hih
  exact hℋ_eq_aux D hD

/-- Strongly-measurable convenience form of
`condExp_zoAngleEnlargedFiltration_eq_zoPostDirFiltration`. -/
theorem condExp_zoAngleEnlargedFiltration_eq_zoPostDirFiltration_of_stronglyMeasurable
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1)
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (T k : ℕ) (hk : k < T) {g : Ω → ℝ} (hg_int : Integrable g P)
    (hg_sm : StronglyMeasurable[zoPostStepFiltration u ξ k] g) :
    P[g | zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL hf hF hu_meas hξ_meas k] =ᵐ[P]
      P[g | zoPostDirFiltration u ξ k] :=
  condExp_zoAngleEnlargedFiltration_eq_zoPostDirFiltration hd he₀ hL hf hF hu_meas hξ_meas
    hu_law hindep T k hk hg_int hg_sm.aestronglyMeasurable

/-- **Conditional independence identity** (`zo_hp_stochastic_subgaussian_arxiv.tex:L3393-3396`):
for any bounded measurable `φ : Ξ → ℝ` and bounded measurable `H : (Fin (K - k - 1) → ℝ) → ℝ`,
`P[fun ω ↦ φ (ξ k ω) * H (Z ω) | ℱ_k^u] =ᵐ[P]
  fun ω ↦ P[fun ω' ↦ φ (ξ k ω') | ℱ_k^u] ω * P[fun ω' ↦ H (Z ω') | ℱ_k^u] ω`. -/
theorem condExp_mul_future_angles_zoPostDirFiltration
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1)
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF : Measurable (Function.uncurry F))
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (k K : ℕ) {φ : Ξ → ℝ} (hφ : Measurable φ) {Cφ : ℝ} (hφ_bd : ∀ z, |φ z| ≤ Cφ)
    {H : (Fin (K - k - 1) → ℝ) → ℝ} (hH : Measurable H)
    {MH : ℝ} (hH_bd : ∀ z ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1), |H z| ≤ MH) :
    P[fun ω ↦ φ (ξ k ω) * H (fun i : Fin (K - k - 1) ↦
          zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ (k + 1 + i) ω) (u (k + 1 + i) ω) e₀) |
        zoPostDirFiltration u ξ k] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ φ (ξ k ω') | zoPostDirFiltration u ξ k] ω *
        P[fun ω' ↦ H (fun i : Fin (K - k - 1) ↦
          zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ (k + 1 + i) ω') (u (k + 1 + i) ω') e₀) |
          zoPostDirFiltration u ξ k] ω := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Z : Ω → (Fin (K - k - 1) → ℝ) := fun ω i ↦
    zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ (k + 1 + i) ω) (u (k + 1 + i) ω) e₀
  have hZ_meas : Measurable Z := measurable_pi_iff.mpr fun i ↦
    measurable_zoDirProj_zoStochIter hL hf hF hu_meas hξ_meas (k + 1 + i)
  have hZ_cube : ∀ ω, Z ω ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) := fun ω i _ ↦
    ⟨zoDirProj_nonneg _ _ _ _, zoDirProj_le_one _ _ _ he₀⟩
  have hφ_sm : StronglyMeasurable[zoPostStepFiltration u ξ k] (fun ω ↦ φ (ξ k ω)) :=
    (hφ.comp (measurable_xi_zoPostStepFiltration u hξ_meas k)).stronglyMeasurable
  have _hφ_int : Integrable (fun ω ↦ φ (ξ k ω)) P :=
    Integrable.of_bound (hφ.comp (hξ_meas k)).aestronglyMeasurable Cφ (ae_of_all _ fun ω ↦ hφ_bd _)
  have hHZ_int : Integrable (fun ω ↦ H (Z ω)) P :=
    Integrable.of_bound (hH.comp hZ_meas).aestronglyMeasurable MH
      (ae_of_all _ fun ω ↦ hH_bd _ (hZ_cube ω))
  have hprod_int : Integrable (fun ω ↦ φ (ξ k ω) * H (Z ω)) P := by
    refine Integrable.of_bound
      ((hφ.comp (hξ_meas k)).mul (hH.comp hZ_meas)).aestronglyMeasurable (Cφ * MH)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hφ_bd _) (hH_bd _ (hZ_cube ω)) (abs_nonneg _)
      ((abs_nonneg (φ (ξ k ω))).trans (hφ_bd (ξ k ω)))
  have h12 := zoPostDirFiltration_le_zoPostStepFiltration u ξ k
  have h20 := (zoPostStepFiltration u ξ).le k
  have htow : P[fun ω ↦ φ (ξ k ω) * H (Z ω) | zoPostDirFiltration u ξ k] =ᵐ[P]
      P[P[fun ω ↦ φ (ξ k ω) * H (Z ω) | zoPostStepFiltration u ξ k] |
        zoPostDirFiltration u ξ k] :=
    (condExp_condExp_of_le h12 h20).symm
  have hpull := condExp_mul_of_stronglyMeasurable_left hφ_sm hprod_int hHZ_int
  have hce_post := condExp_comp_future_angles_zoPostStepFiltration (μ := μ) (T₀ := T₀) (α := α)
    (x₀ := x₀) hd he₀ hL hf hF hu_meas hξ_meas hu_law hindep k K hH hH_bd
  have hce_dir := condExp_comp_future_angles_zoPostDirFiltration (μ := μ) (T₀ := T₀) (α := α)
    (x₀ := x₀) hd he₀ hL hf hF hu_meas hξ_meas hu_law hindep k K hH hH_bd
  let c : ℝ := ∫ z, H z ∂Measure.pi (fun _ : Fin (K - k - 1) ↦
    ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2))
  have hinner : P[fun ω ↦ φ (ξ k ω) * H (Z ω) | zoPostStepFiltration u ξ k] =ᵐ[P]
      fun ω ↦ φ (ξ k ω) * c := by
    filter_upwards [hpull, hce_post] with ω hp hc
    change P[fun ω' ↦ φ (ξ k ω') * H (Z ω') | zoPostStepFiltration u ξ k] ω =
      φ (ξ k ω) * P[fun ω' ↦ H (Z ω') | zoPostStepFiltration u ξ k] ω at hp
    rw [hp, hc]
  have hsmul : P[fun ω ↦ φ (ξ k ω) * c | zoPostDirFiltration u ξ k] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ φ (ξ k ω') | zoPostDirFiltration u ξ k] ω * c := by
    have hfun : (fun ω ↦ φ (ξ k ω) * c) = fun ω ↦ c • (fun ω' ↦ φ (ξ k ω')) ω := by
      ext ω; rw [smul_eq_mul, mul_comm]
    rw [hfun]
    refine (condExp_smul c (fun ω ↦ φ (ξ k ω)) (zoPostDirFiltration u ξ k)).mono fun ω hω ↦ ?_
    change P[fun ω' ↦ c • φ (ξ k ω') | zoPostDirFiltration u ξ k] ω =
      c • P[fun ω' ↦ φ (ξ k ω') | zoPostDirFiltration u ξ k] ω at hω
    rw [hω, smul_eq_mul, mul_comm]
  filter_upwards [htow, condExp_congr_ae hinner, hsmul, hce_dir] with ω ht hc hs hd'
  rw [ht, hc, hs]
  change P[fun ω' ↦ φ (ξ k ω') | zoPostDirFiltration u ξ k] ω * c =
    P[fun ω' ↦ φ (ξ k ω') | zoPostDirFiltration u ξ k] ω *
      P[fun ω' ↦ H (Z ω') | zoPostDirFiltration u ξ k] ω
  rw [hd']

private lemma tendsto_finDiff_gradient' {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Differentiable ℝ g) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
        (n + 1 : ℝ) * (g (x + ((n + 1 : ℝ)⁻¹ • EuclideanSpace.single i 1)) - g x))
      atTop (𝓝 (gradient g x)) := by
  have hcoord (i : Fin d) : Tendsto (fun n : ℕ ↦
      (n + 1 : ℝ) * (g (x + ((n + 1 : ℝ)⁻¹ • EuclideanSpace.single i 1)) - g x))
      atTop (𝓝 (gradient g x i)) := by
    have hgrad : HasGradientAt g (gradient g x) x := (hg x).hasGradientAt
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_add x
    have hcomp : HasDerivAt (fun s : ℝ ↦ g (x + s • EuclideanSpace.single i (1 : ℝ)))
        ⟪gradient g x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ 0 := by
      have hg' : HasFDerivAt g ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
          (gradient g x)) (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
        simpa using hgrad.hasFDerivAt
      simpa [Function.comp_def] using (hg'.comp (0 : ℝ) hline.hasFDerivAt).hasDerivAt
    have hinner : ⟪gradient g x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = gradient g x i := by
      rw [PiLp.inner_apply]; simp [EuclideanSpace.single]
    rw [hinner] at hcomp
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
    have hseq : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ : ℝ)) atTop (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
        tendsto_natCast_atTop_atTop), Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
    simpa [Function.comp_def, smul_eq_mul, inv_inv] using hslope.comp hseq
  have hpi : Tendsto (fun (n : ℕ) (i : Fin d) ↦
      (n + 1 : ℝ) * (g (x + ((n + 1 : ℝ)⁻¹ • EuclideanSpace.single i 1)) - g x))
      atTop (𝓝 fun i ↦ gradient g x i) := tendsto_pi_nhds.mpr hcoord
  simpa [Function.comp_def] using
    ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.tendsto _).comp hpi

private lemma aestronglyMeasurable_zoStochNoise_zoPostStepFiltration
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF_meas : Measurable (Function.uncurry F))
    (hF_smooth : HasStochasticSmoothness ν L F)
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P) (k : ℕ) :
    AEStronglyMeasurable[zoPostStepFiltration u ξ k]
      (fun ω ↦ zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω))
      (P.trim ((zoPostStepFiltration u ξ).le k)) := by
  have hm_le : zoPostStepFiltration u ξ k ≤ mΩ := (zoPostStepFiltration u ξ).le k
  let X : Ω → EuclideanSpace ℝ (Fin d) := zoStochIter F μ T₀ α x₀ u ξ k
  have hX_m : Measurable[zoPostStepFiltration u ξ k] X :=
    (stronglyAdapted_zoStochIter hF_meas hu_meas hξ_meas k).measurable.mono
      (zoPreDirFiltration_le_zoPostStepFiltration u ξ k) le_rfl
  have hξ_m : Measurable[zoPostStepFiltration u ξ k] (ξ k) :=
    measurable_xi_zoPostStepFiltration u hξ_meas k
  have hgradf_sm : AEStronglyMeasurable[zoPostStepFiltration u ξ k]
      (fun ω ↦ gradient f (X ω)) (P.trim hm_le) :=
    ((hf.continuous_gradient hL).measurable.comp hX_m).stronglyMeasurable.aestronglyMeasurable
  let approx : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (n + 1 : ℝ) *
      (F (X ω + ((n + 1 : ℝ)⁻¹ • EuclideanSpace.single i 1)) (ξ k ω) - F (X ω) (ξ k ω))
  have happrox_sm (n : ℕ) :
      AEStronglyMeasurable[zoPostStepFiltration u ξ k] (approx n) (P.trim hm_le) := by
    have hcoord (i : Fin d) : Measurable[zoPostStepFiltration u ξ k] (fun ω ↦ (n + 1 : ℝ) *
        (F (X ω + ((n + 1 : ℝ)⁻¹ • EuclideanSpace.single i 1)) (ξ k ω) - F (X ω) (ξ k ω))) :=
      measurable_const.mul ((hF_meas.comp ((hX_m.add measurable_const).prodMk hξ_m)).sub
        (hF_meas.comp (hX_m.prodMk hξ_m)))
    have hfun : Measurable[zoPostStepFiltration u ξ k] (fun ω (i : Fin d) ↦ (n + 1 : ℝ) *
        (F (X ω + ((n + 1 : ℝ)⁻¹ • EuclideanSpace.single i 1)) (ξ k ω) - F (X ω) (ξ k ω))) :=
      @measurable_pi_iff Ω (Fin d) (fun _ ↦ ℝ) (zoPostStepFiltration u ξ k) _ _ |>.mpr hcoord
    exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
      hfun).stronglyMeasurable.aestronglyMeasurable
  have hqmp : MeasureTheory.QuasiMeasurePreserving (ξ k) (P.trim hm_le) ν := by
    refine ⟨@Measurable.aemeasurable _ _ (zoPostStepFiltration u ξ k) _ _ (P.trim hm_le) hξ_m,
      fun s hν ↦ ?_⟩
    obtain ⟨t, hst, ht_meas, ht_null⟩ := exists_measurable_superset_of_null hν
    refine measure_mono_null (fun ω hω ↦ hst hω) ?_
    rw [Measure.map_apply hξ_m ht_meas, trim_measurableSet_eq hm_le (hξ_m ht_meas),
      ← Measure.map_apply (hξ_meas k) ht_meas, (hξ_law k).map_eq, ht_null]
  have hae_diff : ∀ᵐ ω ∂(P.trim hm_le), Differentiable ℝ (fun y ↦ F y (ξ k ω)) := by
    rw [hasStochasticSmoothness_iff] at hF_smooth
    exact hqmp.ae (hF_smooth.mono fun _ h ↦ h.differentiable)
  have hstoch_sm : AEStronglyMeasurable[zoPostStepFiltration u ξ k]
      (fun ω ↦ gradient (fun y ↦ F y (ξ k ω)) (X ω)) (P.trim hm_le) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop happrox_sm ?_
    filter_upwards [hae_diff] with ω hω
    exact tendsto_finDiff_gradient' hω (X ω)
  simp only [zoStochNoise_apply]
  exact hgradf_sm.sub hstoch_sm

/-- **Conditional zero-mean preservation under `ℋ_k`** (`\label{lem:future_angle_innovations}`,
Part 2): for `k < T`, `P[e_k | ℋ_k] =ᵐ[P] 0`. -/
theorem condExp_zoStochNoise_zoStochIter_zoAngleEnlargedFiltration
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1)
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF_meas : Measurable (Function.uncurry F))
    (hF_smooth : HasStochasticSmoothness ν L F) (hF_unbiased : HasUnbiasedStochasticGrad ν f F)
    (hF_subg : HasCondSubGaussianNoise ν σ f F)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (T k : ℕ) (hk : k < T) :
    P[fun ω ↦ zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω) |
        zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL hf hF_meas hu_meas hξ_meas k] =ᵐ[P]
      0 := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let ℋ := zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL hf hF_meas hu_meas hξ_meas
  let e : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)
  have he_int : Integrable e P :=
    integrable_zoStochNoise_zoStochIter hL hf hF_meas hF_smooth hF_unbiased hF_subg
      hu_meas hξ_meas hξ_law hindep k
  have he_post_mean := condExp_zoStochNoise_zoStochIter_zoPostDirFiltration
    (μ := μ) (T₀ := T₀) (α := α) (x₀ := x₀) hL hf hF_meas hF_smooth hF_unbiased hF_subg
    hu_meas hξ_meas hξ_law hindep k
  have he_aesm := aestronglyMeasurable_zoStochNoise_zoPostStepFiltration
    (μ := μ) (T₀ := T₀) (α := α) (x₀ := x₀) hL hf hF_meas hF_smooth hu_meas hξ_meas hξ_law k
  have hcoord : ∀ i : Fin d, P[fun ω ↦ e ω i | ℋ k] =ᵐ[P] 0 := by
    intro i
    have hei_int : Integrable (fun ω ↦ e ω i) P :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp he_int
    have hei_aesm : AEStronglyMeasurable[zoPostStepFiltration u ξ k] (fun ω ↦ e ω i)
        (P.trim ((zoPostStepFiltration u ξ).le k)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable he_aesm
    have hinv := condExp_zoAngleEnlargedFiltration_eq_zoPostDirFiltration (μ := μ) (T₀ := T₀)
      (α := α) (x₀ := x₀) hd he₀ hL hf hF_meas hu_meas hξ_meas hu_law hindep T k hk
      hei_int hei_aesm
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm
      (m := zoPostDirFiltration u ξ k) he_int
    refine hinv.trans ?_
    filter_upwards [hproj, he_post_mean] with ω hp hm0
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (P[e | zoPostDirFiltration u ξ k] ω) =
      P[fun ω' ↦ e ω' i | zoPostDirFiltration u ξ k] ω at hp
    change P[fun ω' ↦ e ω' i | zoPostDirFiltration u ξ k] ω = 0
    rw [← hp, hm0]
    simp
  have hproj_all : ∀ᵐ ω ∂P, ∀ i : Fin d, P[e | ℋ k] ω i = 0 := by
    rw [ae_all_iff]
    intro i
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm (m := ℋ k) he_int
    filter_upwards [hproj, hcoord i] with ω hp hc
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (P[e | ℋ k] ω) = _ at hp
    simpa [Function.comp_def] using hp.trans hc
  filter_upwards [hproj_all] with ω hω
  ext i
  exact hω i

/-- **Conditional exponential-moment preservation under `ℋ_k`**
(`\label{lem:future_angle_innovations}`, Part 2): for `k < T` and `0 < lam < σ⁻¹ ^ 2`,
`P[exp (lam * ‖e_k‖ ^ 2) | ℋ_k] ≤ᵐ[P] fun _ ↦ exp (lam * σ ^ 2)`. -/
theorem condExp_exp_mul_norm_sq_zoStochNoise_zoAngleEnlargedFiltration
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1)
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF_meas : Measurable (Function.uncurry F))
    (hF_smooth : HasStochasticSmoothness ν L F) (hF_subg : HasCondSubGaussianNoise ν σ f F)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (T k : ℕ) (hk : k < T) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < σ⁻¹ ^ 2) :
    P[fun ω ↦ Real.exp (lam * ‖zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)‖ ^ 2) |
        zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL hf hF_meas hu_meas hξ_meas k] ≤ᵐ[P]
      fun _ ↦ Real.exp (lam * σ ^ 2) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let g : Ω → ℝ := fun ω ↦
    Real.exp (lam * ‖zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)‖ ^ 2)
  have hg_int : Integrable g P :=
    integrable_exp_mul_norm_sq_zoStochNoise_zoStochIter hL hf hF_meas hF_smooth hF_subg
      hu_meas hξ_meas hξ_law hindep k hlam0 hlam1
  have he_aesm := aestronglyMeasurable_zoStochNoise_zoPostStepFiltration
    (μ := μ) (T₀ := T₀) (α := α) (x₀ := x₀) hL hf hF_meas hF_smooth hu_meas hξ_meas hξ_law k
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.exp (lam * ‖v‖ ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
  have hg_aesm : AEStronglyMeasurable[zoPostStepFiltration u ξ k] g
      (P.trim ((zoPostStepFiltration u ξ).le k)) :=
    hcont.comp_aestronglyMeasurable he_aesm
  have hinv := condExp_zoAngleEnlargedFiltration_eq_zoPostDirFiltration (μ := μ) (T₀ := T₀)
    (α := α) (x₀ := x₀) hd he₀ hL hf hF_meas hu_meas hξ_meas hu_law hindep T k hk
    hg_int hg_aesm
  have hpost := condExp_exp_mul_norm_sq_zoStochNoise_zoPostDirFiltration
    (μ := μ) (T₀ := T₀) (α := α) (x₀ := x₀) hL hf hF_meas hF_smooth hF_subg hu_meas hξ_meas
    hξ_law hindep k hlam0 hlam1
  exact hinv.le.trans hpost

/-- **Conditional sub-Gaussian projection under `ℋ_k`** (supermartingale-ratio form):
for `k < T`, any `ℋ_k`-strongly measurable `z : Ω → EuclideanSpace ℝ (Fin d)`, and any `θ : ℝ`,
`Real.exp (θ * ⟪e_k ω, z ω⟫_ℝ - zoSgConst * θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2)` is integrable and has
conditional expectation given `ℋ_k` at most `1` almost surely. -/
theorem condExp_exp_inner_sub_le_zoAngleEnlargedFiltration
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1)
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF_meas : Measurable (Function.uncurry F))
    (hF_smooth : HasStochasticSmoothness ν L F) (hF_unbiased : HasUnbiasedStochasticGrad ν f F)
    (hF_subg : HasCondSubGaussianNoise ν σ f F)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (T k : ℕ) (hk : k < T)
    {z : Ω → EuclideanSpace ℝ (Fin d)}
    (hz : StronglyMeasurable[zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀
      hL hf hF_meas hu_meas hξ_meas k] z)
    (θ : ℝ) :
    Integrable (fun ω ↦ Real.exp (θ * ⟪zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω)
          (ξ k ω), z ω⟫_ℝ - zoSgConst * θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2)) P ∧
      P[fun ω ↦ Real.exp (θ * ⟪zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω)
            (ξ k ω), z ω⟫_ℝ - zoSgConst * θ ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2) |
          zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL hf hF_meas hu_meas hξ_meas k]
        ≤ᵐ[P] fun _ ↦ 1 := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let ℋ := zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL hf hF_meas hu_meas hξ_meas
  let e : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω) (ξ k ω)
  have he_int : Integrable e P :=
    integrable_zoStochNoise_zoStochIter hL hf hF_meas hF_smooth hF_unbiased hF_subg
      hu_meas hξ_meas hξ_law hindep k
  have he_mean := condExp_zoStochNoise_zoStochIter_zoAngleEnlargedFiltration (μ := μ) (T₀ := T₀)
    (α := α) (x₀ := x₀) hd he₀ hL hf hF_meas hF_smooth hF_unbiased hF_subg hu_meas hξ_meas
    hu_law hξ_law hindep T k hk
  have he_subg : ∀ lam : ℝ, 0 < lam → lam < σ⁻¹ ^ 2 →
      Integrable (fun ω ↦ Real.exp (lam * ‖e ω‖ ^ 2)) P ∧
        P[fun ω ↦ Real.exp (lam * ‖e ω‖ ^ 2) | ℋ k] ≤ᵐ[P] fun _ ↦ Real.exp (lam * σ ^ 2) :=
    fun lam hlam0 hlam1 ↦
      ⟨integrable_exp_mul_norm_sq_zoStochNoise_zoStochIter hL hf hF_meas hF_smooth hF_subg
        hu_meas hξ_meas hξ_law hindep k hlam0 hlam1,
       condExp_exp_mul_norm_sq_zoStochNoise_zoAngleEnlargedFiltration (μ := μ) (T₀ := T₀)
        (α := α) (x₀ := x₀) hd he₀ hL hf hF_meas hF_smooth hF_subg hu_meas hξ_meas
        hu_law hξ_law hindep T k hk hlam0 hlam1⟩
  exact condExp_exp_inner_sub_le_of_condSubGaussian (ℋ.le k) hF_subg.sigma_pos
    he_int he_mean he_subg hz θ

/-- **Conditional sub-Gaussian projection under `ℋ_k` with random `ℋ_k`-measurable scalar
multiplier `θ : Ω → ℝ`** (used for `θ_k = lam / P_{k+1}` in
`\label{lem:product_linear_uniform}`). -/
theorem condExp_exp_mul_inner_sub_le_zoAngleEnlargedFiltration
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ μ T₀ α : ℝ} {x₀ e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1)
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF_meas : Measurable (Function.uncurry F))
    (hF_smooth : HasStochasticSmoothness ν L F) (hF_unbiased : HasUnbiasedStochasticGrad ν f F)
    (hF_subg : HasCondSubGaussianNoise ν σ f F)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (T k : ℕ) (hk : k < T)
    {θ : Ω → ℝ}
    (hθ : StronglyMeasurable[zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀
      hL hf hF_meas hu_meas hξ_meas k] θ)
    {z : Ω → EuclideanSpace ℝ (Fin d)}
    (hz : StronglyMeasurable[zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀
      hL hf hF_meas hu_meas hξ_meas k] z) :
    Integrable (fun ω ↦ Real.exp (θ ω * ⟪zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω)
          (ξ k ω), z ω⟫_ℝ - zoSgConst * θ ω ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2)) P ∧
      P[fun ω ↦ Real.exp (θ ω * ⟪zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω)
            (ξ k ω), z ω⟫_ℝ - zoSgConst * θ ω ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2) |
          zoAngleEnlargedFiltration T u ξ f F L μ T₀ α x₀ e₀ hL hf hF_meas hu_meas hξ_meas k]
        ≤ᵐ[P] fun _ ↦ 1 := by
  have hres := condExp_exp_inner_sub_le_zoAngleEnlargedFiltration hd he₀ hL hf hF_meas
    hF_smooth hF_unbiased hF_subg hu_meas hξ_meas hu_law hξ_law hindep T k hk
    (z := fun ω ↦ θ ω • z ω) (hθ.smul hz) 1
  have heq : (fun ω ↦ Real.exp (1 * ⟪zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω)
        (ξ k ω), θ ω • z ω⟫_ℝ - zoSgConst * 1 ^ 2 * σ ^ 2 * ‖θ ω • z ω‖ ^ 2)) =
      fun ω ↦ Real.exp (θ ω * ⟪zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ k ω)
        (ξ k ω), z ω⟫_ℝ - zoSgConst * θ ω ^ 2 * σ ^ 2 * ‖z ω‖ ^ 2) := by
    ext ω
    rw [one_mul, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_pow]
    congr 1
    ring
  rwa [heq] at hres

end AngleEnlargedFiltration

end Papers.arxiv_2605_26547

end
