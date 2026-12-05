module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haishan Ye, "High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order
Stochastic Gradient Descent", arXiv:2605.26547v2, https://arxiv.org/abs/2605.26547. Original paper
copyright (c) 2026 Haishan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2605_26547/README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2605_26547.Assumptions
public import Papers.arxiv_2605_26547.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Papers.arxiv_2605_26547.BetaProjection
import Papers.arxiv_2605_26547.Concentration

/-!
# Almost-Sure Nonvanishing Gradients, Conditional Sub-Gaussianity, and One-Step Descent

Core properties of Algorithm 1: almost-sure nonvanishing gradients, conditional mean-zero and
conditional exponential-moment
sub-Gaussian noise bounds along the pre-direction and post-direction filtrations, and the
deterministic one-step descent inequality
(`\label{lem:dec_1}`, `\eqref{eq:dec_1}`, `\eqref{eq:def}`).

## Main declarations

* `Papers.arxiv_2605_26547.ae_forall_le_zoStochIter_ne`,
  `Papers.arxiv_2605_26547.ae_forall_le_gradient_zoStochIter_ne_zero`,
  `Papers.arxiv_2605_26547.measureReal_forall_le_gradient_zoStochIter_ne_zero_eq_one`.
* `Papers.arxiv_2605_26547.integrable_zoStochNoise_zoStochIter`,
  `Papers.arxiv_2605_26547.condExp_zoStochNoise_zoStochIter_zoPostDirFiltration`,
  `Papers.arxiv_2605_26547.condExp_zoStochNoise_zoStochIter_zoPreDirFiltration`,
  `Papers.arxiv_2605_26547.integrable_exp_mul_norm_sq_zoStochNoise_zoStochIter`,
  `Papers.arxiv_2605_26547.condExp_exp_mul_norm_sq_zoStochNoise_zoPostDirFiltration`,
  `Papers.arxiv_2605_26547.condExp_exp_mul_norm_sq_zoStochNoise_zoPreDirFiltration`.
* `Papers.arxiv_2605_26547.inner_gradient_smul_inner_eq`,
  `Papers.arxiv_2605_26547.apply_zoStochStep_le`,
  `Papers.arxiv_2605_26547.apply_zoStochIter_succ_le_one_step`,
  `Papers.arxiv_2605_26547.apply_zoStochIter_succ_le_normalized`.

## Source correspondence

* `\label{prop:nonvanishing_gradients}` (`zo_hp_stochastic_subgaussian_arxiv.tex:L544-571`):
  `Papers.arxiv_2605_26547.ae_forall_le_gradient_zoStochIter_ne_zero`,
  `Papers.arxiv_2605_26547.measureReal_forall_le_gradient_zoStochIter_ne_zero_eq_one`.
* `\label{prop:algorithm_conditional_subg}` (`zo_hp_stochastic_subgaussian_arxiv.tex:L638-695`):
  `Papers.arxiv_2605_26547.condExp_zoStochNoise_zoStochIter_zoPostDirFiltration`,
  `Papers.arxiv_2605_26547.condExp_zoStochNoise_zoStochIter_zoPreDirFiltration`,
  `Papers.arxiv_2605_26547.condExp_exp_mul_norm_sq_zoStochNoise_zoPostDirFiltration`,
  `Papers.arxiv_2605_26547.condExp_exp_mul_norm_sq_zoStochNoise_zoPreDirFiltration`.
* `\label{lem:dec_1}`, `\eqref{eq:dec_1}`, `\eqref{eq:def}`
  (`zo_hp_stochastic_subgaussian_arxiv.tex:L947-992`):
  `Papers.arxiv_2605_26547.apply_zoStochStep_le`,
  `Papers.arxiv_2605_26547.apply_zoStochIter_succ_le_one_step`,
  `Papers.arxiv_2605_26547.apply_zoStochIter_succ_le_normalized`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_26547

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology InnerProductSpace

/-! ### 1. Almost-Sure Nonvanishing Gradients -/

section NonvanishingGradients

private lemma eq_of_gradient_eq_zero_of_strongConvexOn {d : ℕ} {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {xStar x : EuclideanSpace ℝ (Fin d)}
    (hμ : 0 < μ) (hf : Differentiable ℝ f) (hsc : StrongConvexOn Set.univ μ f)
    (hxStar : IsMinOn f Set.univ xStar) (hg : gradient f x = 0) :
    x = xStar := by
  have htan := (strongConvexOn_univ_iff_tangent_gradient hf).mp hsc x xStar
  rw [hg, inner_zero_left, add_zero] at htan
  have hmin : f xStar ≤ f x := hxStar (Set.mem_univ x)
  have hsq : ‖xStar - x‖ ^ 2 ≤ 0 := by nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))).symm

private lemma stdGaussian_collinear_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
      {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2} = 0 := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  let a : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
  have hv_norm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have ha : ‖a‖ = 1 := by
    simp [a, norm_smul, inv_mul_cancel₀ hv_norm_ne]
  have hbeta := hasLaw_sq_inner_div_norm_sq_betaMeasure hd ha (ProbabilityTheory.HasLaw.id (μ := γ))
  have hac : (ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)) ≪ volume :=
    withDensity_absolutelyContinuous _ _
  have hbeta_one : ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) {(1 : ℝ)} = 0 :=
    hac (measure_singleton 1)
  have hratio_meas : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, a⟫_ℝ ^ 2 / ‖u‖ ^ 2) :=
    ((continuous_inner.measurable.comp (measurable_id.prodMk measurable_const)).pow_const 2).div
      (continuous_norm.measurable.pow_const 2)
  have hcone_zero : γ {u : EuclideanSpace ℝ (Fin d) | ⟪u, a⟫_ℝ ^ 2 / ‖u‖ ^ 2 = 1} = 0 := by
    have hpre : {u : EuclideanSpace ℝ (Fin d) | ⟪u, a⟫_ℝ ^ 2 / ‖u‖ ^ 2 = 1} =
        (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, a⟫_ℝ ^ 2 / ‖u‖ ^ 2) ⁻¹' {(1 : ℝ)} := rfl
    have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, a⟫_ℝ ^ 2 / ‖u‖ ^ 2) =
        fun ω ↦ ⟪id ω, a⟫_ℝ ^ 2 / ‖id ω‖ ^ 2 := rfl
    rw [hpre, ← Measure.map_apply hratio_meas (measurableSet_singleton 1), heq, hbeta.map_eq,
      hbeta_one]
  have hzero : γ {(0 : EuclideanSpace ℝ (Fin d))} = 0 := by
    simpa [ae_iff] using ae_ne_zero_of_hasLaw_stdGaussian (by omega : 1 ≤ d)
      (ProbabilityTheory.HasLaw.id (μ := γ))
  refine measure_mono_null (fun u hu ↦ ?_) (measure_union_null hzero hcone_zero)
  by_cases hu0 : u = 0
  · exact Or.inl hu0
  · refine Or.inr ?_
    have hu_norm_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
    have hv_sq_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv_norm_ne
    simp only [Set.mem_ofPred_eq, a, real_inner_smul_right, mul_pow]
    rw [Set.mem_ofPred_eq] at hu
    rw [hu, inv_pow]
    field_simp [hu_norm_ne, hv_sq_ne]

/-- Along Algorithm 1, for `d ≥ 2` and `x₀ ≠ xStar`, almost surely `zoStochIter ... t ω ≠ xStar`
for every `t ≤ T`. -/
theorem ae_forall_le_zoStochIter_ne
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {d : ℕ} (hd : 2 ≤ d)
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {μ T₀ α : ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ≠ xStar)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hF_meas : Measurable (Function.uncurry F))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (T : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, zoStochIter F μ T₀ α x₀ u ξ t ω ≠ xStar := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  induction T with
  | zero =>
    refine ae_of_all P fun ω t ht ↦ ?_
    rw [Nat.le_zero.mp ht, zoStochIter_zero]
    exact hx₀
  | succ t ih =>
    let X : Ω → EuclideanSpace ℝ (Fin d) := zoStochIter F μ T₀ α x₀ u ξ t
    have hX_filt : Measurable[zoPreDirFiltration u ξ t] X :=
      (stronglyAdapted_zoStochIter hF_meas hu_meas hξ_meas t).measurable
    have hX_meas : Measurable X := hX_filt.mono ((zoPreDirFiltration u ξ).le t) le_rfl
    have hindep_Xu : ProbabilityTheory.IndepFun X (u t) P :=
      indepFun_of_measurable_zoPreDirFiltration_u hu_meas hξ_meas hindep hX_filt
    have hmap : P.map (fun ω ↦ (X ω, u t ω)) = (P.map X).prod γ := by
      rw [hindep_Xu.map_prod_eq_prod_map_map hX_meas.aemeasurable (hu_meas t).aemeasurable,
        (hu_law t).map_eq]
    let A : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      {p | p.1 ≠ xStar ∧ ⟪p.2, p.1 - xStar⟫_ℝ ^ 2 = ‖p.2‖ ^ 2 * ‖p.1 - xStar‖ ^ 2}
    have hA_meas : MeasurableSet A := by
      have h1 : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          p.1 ≠ xStar} :=
        (measurable_fst (isClosed_singleton (x := xStar)).measurableSet).compl
      have h2 : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          ⟪p.2, p.1 - xStar⟫_ℝ ^ 2 = ‖p.2‖ ^ 2 * ‖p.1 - xStar‖ ^ 2} :=
        measurableSet_eq_fun
          ((continuous_snd.inner (continuous_fst.sub continuous_const)).pow 2).measurable
          (((continuous_snd.norm.pow 2).mul
            ((continuous_fst.sub continuous_const).norm.pow 2)).measurable)
      exact h1.inter h2
    have hprod_A : ((P.map X).prod γ) A = 0 := by
      rw [Measure.prod_apply hA_meas]
      refine lintegral_eq_zero_iff' (measurable_measure_prodMk_left hA_meas).aemeasurable |>.mpr ?_
      refine ae_of_all _ fun x ↦ ?_
      simp only [Pi.zero_apply]
      by_cases hx : x = xStar
      · have hempty : Prod.mk x ⁻¹' A = ∅ := by
          ext u
          simp [A, hx]
        rw [hempty, measure_empty]
      · have hslice : Prod.mk x ⁻¹' A =
            {u : EuclideanSpace ℝ (Fin d) | ⟪u, x - xStar⟫_ℝ ^ 2 = ‖u‖ ^ 2 * ‖x - xStar‖ ^ 2} := by
          ext u
          simp [A, hx]
        rw [hslice]
        exact stdGaussian_collinear_eq_zero hd (sub_ne_zero.mpr hx)
    have hpre_null : P ((fun ω ↦ (X ω, u t ω)) ⁻¹' A) = 0 := by
      rw [← Measure.map_apply (hX_meas.prodMk (hu_meas t)) hA_meas, hmap, hprod_A]
    have hae_not_A : ∀ᵐ ω ∂P, (X ω, u t ω) ∉ A := by
      rw [ae_iff]
      convert hpre_null using 2
      ext ω
      simp
    filter_upwards [ih, hae_not_A] with ω hω_ih hω_not_A s hs
    rcases Nat.le_succ_iff.mp hs with hs_le | rfl
    · exact hω_ih s hs_le
    · intro hsucc
      apply hω_not_A
      refine ⟨hω_ih t le_rfl, ?_⟩
      let c : ℝ := zoStochStepsize μ T₀ t (u t ω) *
        ((F (X ω + α • u t ω) (ξ t ω) - F (X ω - α • u t ω) (ξ t ω)) / (2 * α))
      have hdiff : X ω - xStar = c • u t ω := by
        have hstep : zoStochIter F μ T₀ α x₀ u ξ (t + 1) ω = X ω - c • u t ω := by
          rw [zoStochIter_succ]
          dsimp only
          rw [zoStochStep_apply, twoPointStochGradEst_apply, smul_smul]
        rw [← hsucc, hstep, sub_sub_cancel]
      simp only [hdiff, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring

/-- Proposition: for `d ≥ 2`, smooth strongly convex `f`
with global minimizer `xStar`, and `x₀ ≠ xStar`, almost surely `gradient f (x_t) ≠ 0` for all
`t ≤ T`. -/
theorem ae_forall_le_gradient_zoStochIter_ne_zero
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ α T₀ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hα : 0 < α) (hT₀ : 0 < T₀)
    (hf : HasLipschitzGradient L f) (hsc : StrongConvexOn Set.univ μ f)
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinOn f Set.univ xStar) (hx₀ : x₀ ≠ xStar)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hF_meas : Measurable (Function.uncurry F))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (T : ℕ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, gradient f (zoStochIter F μ T₀ α x₀ u ξ t ω) ≠ 0 := by
  have _ := hL
  have _ := hα
  have _ := hT₀
  filter_upwards [ae_forall_le_zoStochIter_ne hd hx₀ hu_meas hξ_meas hF_meas hu_law hindep T]
    with ω hω t ht hg
  exact hω t ht (eq_of_gradient_eq_zero_of_strongConvexOn hμ hf.differentiable hsc hxStar hg)

/-- Probability-one form of `\label{prop:nonvanishing_gradients}`:
`P.real {ω | ∀ t ≤ T, gradient f (zoStochIter F μ T₀ α x₀ u ξ t ω) ≠ 0} = 1`. -/
theorem measureReal_forall_le_gradient_zoStochIter_ne_zero_eq_one
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {d : ℕ} (hd : 2 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ α T₀ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hα : 0 < α) (hT₀ : 0 < T₀)
    (hf : HasLipschitzGradient L f) (hsc : StrongConvexOn Set.univ μ f)
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinOn f Set.univ xStar) (hx₀ : x₀ ≠ xStar)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hF_meas : Measurable (Function.uncurry F))
    (hu_law : ∀ s, ProbabilityTheory.HasLaw (u s)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (T : ℕ) :
    P.real {ω | ∀ t ≤ T, gradient f (zoStochIter F μ T₀ α x₀ u ξ t ω) ≠ 0} = 1 := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hae := ae_forall_le_gradient_zoStochIter_ne_zero hd hL hμ hα hT₀ hf hsc hxStar hx₀
    hu_meas hξ_meas hF_meas hu_law hindep T
  have hmeas : MeasurableSet
      {ω | ∀ t ≤ T, gradient f (zoStochIter F μ T₀ α x₀ u ξ t ω) ≠ 0} := by
    have heq : {ω | ∀ t ≤ T, gradient f (zoStochIter F μ T₀ α x₀ u ξ t ω) ≠ 0} =
        ⋂ t ∈ Finset.range (T + 1),
          {ω | gradient f (zoStochIter F μ T₀ α x₀ u ξ t ω) ≠ 0} := by
      ext ω
      simp
    rw [heq]
    refine Finset.measurableSet_biInter _ fun t _ ↦ ?_
    have hg_meas : Measurable (fun ω ↦ gradient f (zoStochIter F μ T₀ α x₀ u ξ t ω)) :=
      (stronglyMeasurable_gradient_zoStochIter hL.le hf hF_meas hu_meas hξ_meas t).measurable.mono
        ((zoPreDirFiltration u ξ).le t) le_rfl
    exact (hg_meas (isClosed_singleton (x := (0 : EuclideanSpace ℝ (Fin d)))).measurableSet).compl
  have hcompl : P {ω | ∀ t ≤ T, gradient f (zoStochIter F μ T₀ α x₀ u ξ t ω) ≠ 0}ᶜ = 0 :=
    ae_iff.mp hae
  rw [measureReal_def, prob_compl_eq_zero_iff hmeas |>.mp hcompl, ENNReal.toReal_one]

end NonvanishingGradients

/-! ### 2. Conditional Sub-Gaussian Noise along Algorithm 1 -/

section ConditionalSubGaussian

private def clampUnit (x : ℝ) : ℝ :=
  max 0 (min x 1)

private lemma continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_id.min continuous_const)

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

private lemma tendsto_finDiff_gradient {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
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
      rw [PiLp.inner_apply]
      simp [EuclideanSpace.single]
    rw [hinner] at hcomp
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
    have hseq : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ : ℝ)) atTop (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
        tendsto_natCast_atTop_atTop), ?_⟩
      exact Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)
    have hlim := hslope.comp hseq
    simpa [Function.comp_def, smul_eq_mul, inv_inv] using hlim
  have hpi : Tendsto (fun (n : ℕ) (i : Fin d) ↦
      (n + 1 : ℝ) * (g (x + ((n + 1 : ℝ)⁻¹ • EuclideanSpace.single i 1)) - g x))
      atTop (𝓝 fun i ↦ gradient g x i) :=
    tendsto_pi_nhds.mpr hcoord
  have hsym := ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.tendsto _).comp hpi
  simpa [Function.comp_def] using hsym

private lemma aestronglyMeasurable_stochGrad_prod {α Ξ : Type*} {d : ℕ}
    [MeasurableSpace α] [MeasurableSpace Ξ] {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L : ℝ} {ν : Measure Ξ} (μY : Measure α)
    (proj : α → EuclideanSpace ℝ (Fin d)) (hproj : Measurable proj)
    (hF_meas : Measurable (Function.uncurry F)) (hF_smooth : HasStochasticSmoothness ν L F) :
    AEStronglyMeasurable
      (fun p : α × Ξ ↦ gradient (fun y ↦ F y p.2) (proj p.1))
      (μY.prod ν) := by
  let approx : ℕ → α × Ξ → EuclideanSpace ℝ (Fin d) := fun n p ↦
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
      (n + 1 : ℝ) *
        (F (proj p.1 + ((n + 1 : ℝ)⁻¹ • EuclideanSpace.single i 1)) p.2 - F (proj p.1) p.2)
  have happrox_sm (n : ℕ) : AEStronglyMeasurable (approx n) (μY.prod ν) := by
    have hproj_fst : Measurable (fun p : α × Ξ ↦ proj p.1) := hproj.comp measurable_fst
    have hcoord (i : Fin d) : Measurable (fun p : α × Ξ ↦ (n + 1 : ℝ) *
        (F (proj p.1 + ((n + 1 : ℝ)⁻¹ • EuclideanSpace.single i 1)) p.2 -
          F (proj p.1) p.2)) := by
      have h1 : Measurable (fun p : α × Ξ ↦
          F (proj p.1 + ((n + 1 : ℝ)⁻¹ • EuclideanSpace.single i 1)) p.2) :=
        hF_meas.comp ((hproj_fst.add measurable_const).prodMk measurable_snd)
      have h2 : Measurable (fun p : α × Ξ ↦ F (proj p.1) p.2) :=
        hF_meas.comp (hproj_fst.prodMk measurable_snd)
      exact measurable_const.mul (h1.sub h2)
    have hfun : Measurable (fun (p : α × Ξ) (i : Fin d) ↦ (n + 1 : ℝ) *
        (F (proj p.1 + ((n + 1 : ℝ)⁻¹ • EuclideanSpace.single i 1)) p.2 -
          F (proj p.1) p.2)) :=
      measurable_pi_iff.mpr hcoord
    exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
      hfun).stronglyMeasurable.aestronglyMeasurable
  have hae_diff : ∀ᵐ p : α × Ξ ∂(μY.prod ν), Differentiable ℝ (fun y ↦ F y p.2) := by
    rw [hasStochasticSmoothness_iff] at hF_smooth
    have hdiff_nu : ∀ᵐ ξ ∂ν, Differentiable ℝ (fun y ↦ F y ξ) :=
      hF_smooth.mono fun _ h ↦ h.differentiable
    exact Measure.quasiMeasurePreserving_snd.ae hdiff_nu
  refine aestronglyMeasurable_of_tendsto_ae atTop happrox_sm ?_
  filter_upwards [hae_diff] with p hp
  exact tendsto_finDiff_gradient hp (proj p.1)

private lemma aestronglyMeasurable_zoStochNoise_prod {α Ξ : Type*} {d : ℕ}
    [MeasurableSpace α] [MeasurableSpace Ξ] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L : ℝ} {ν : Measure Ξ} (μY : Measure α)
    (proj : α → EuclideanSpace ℝ (Fin d)) (hproj : Measurable proj)
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f)
    (hF_meas : Measurable (Function.uncurry F)) (hF_smooth : HasStochasticSmoothness ν L F) :
    AEStronglyMeasurable
      (fun p : α × Ξ ↦ zoStochNoise f F (proj p.1) p.2) (μY.prod ν) := by
  have h1 : AEStronglyMeasurable (fun p : α × Ξ ↦ gradient f (proj p.1)) (μY.prod ν) :=
    ((hf.continuous_gradient hL).measurable.comp
      (hproj.comp measurable_fst)).stronglyMeasurable.aestronglyMeasurable
  have h2 := aestronglyMeasurable_stochGrad_prod μY proj hproj hF_meas hF_smooth
  simp only [zoStochNoise_apply]
  exact h1.sub h2

private lemma integrable_zoStochNoise_prod {α Ξ : Type*} {d : ℕ}
    [MeasurableSpace α] [MeasurableSpace Ξ] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ : ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (μY : Measure α) [IsProbabilityMeasure μY] (proj : α → EuclideanSpace ℝ (Fin d))
    (hproj : Measurable proj) (hL : 0 ≤ L) (hf : HasLipschitzGradient L f)
    (hF_meas : Measurable (Function.uncurry F)) (hF_smooth : HasStochasticSmoothness ν L F)
    (hF_unbiased : HasUnbiasedStochasticGrad ν f F) (hF_subg : HasCondSubGaussianNoise ν σ f F) :
    Integrable (fun p : α × Ξ ↦ zoStochNoise f F (proj p.1) p.2) (μY.prod ν) := by
  have hsm := aestronglyMeasurable_zoStochNoise_prod μY proj hproj hL hf hF_meas hF_smooth
  rw [integrable_prod_iff hsm]
  refine ⟨ae_of_all _ fun y ↦ hF_unbiased.integrable_zoStochNoise (proj y), ?_⟩
  let lam : ℝ := (2 * σ ^ 2)⁻¹
  have hσ : 0 < σ := hF_subg.sigma_pos
  have hlam0 : 0 < lam := by dsimp [lam]; positivity
  have hlam1 : lam < σ⁻¹ ^ 2 := by
    dsimp [lam]
    rw [inv_pow]
    exact inv_strictAnti₀ (by positivity) (by nlinarith [sq_pos_of_pos hσ])
  let C : ℝ := 1 + lam⁻¹ * Real.exp (lam * σ ^ 2)
  have hnorm_sm : AEStronglyMeasurable (fun y : α ↦ ∫ ξ, ‖zoStochNoise f F (proj y) ξ‖ ∂ν) μY :=
    hsm.norm.integral_prod_right'
  refine Integrable.of_bound hnorm_sm C (ae_of_all _ fun y ↦ ?_)
  have hpt : (fun ξ ↦ ‖zoStochNoise f F (proj y) ξ‖) ≤
      fun ξ ↦ 1 + lam⁻¹ * Real.exp (lam * ‖zoStochNoise f F (proj y) ξ‖ ^ 2) := fun ξ ↦ by
    set r : ℝ := ‖zoStochNoise f F (proj y) ξ‖
    have hr0 : 0 ≤ r := norm_nonneg _
    have hr_sq : r ≤ 1 + r ^ 2 := by
      rcases le_total r 1 with hr1 | hr1
      · linarith [sq_nonneg r]
      · nlinarith
    have hexp : lam * r ^ 2 ≤ Real.exp (lam * r ^ 2) := by
      linarith [Real.add_one_le_exp (lam * r ^ 2)]
    have hr_sq' : r ^ 2 ≤ lam⁻¹ * Real.exp (lam * r ^ 2) := by
      calc r ^ 2 = lam⁻¹ * (lam * r ^ 2) := by field_simp [hlam0.ne']
        _ ≤ lam⁻¹ * Real.exp (lam * r ^ 2) :=
          mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hlam0.le)
    linarith
  have hint_lhs : Integrable (fun ξ ↦ ‖zoStochNoise f F (proj y) ξ‖) ν :=
    (hF_unbiased.integrable_zoStochNoise (proj y)).norm
  have hint_rhs : Integrable
      (fun ξ ↦ 1 + lam⁻¹ * Real.exp (lam * ‖zoStochNoise f F (proj y) ξ‖ ^ 2)) ν :=
    (integrable_const 1).add ((hF_subg.integrable_exp (proj y) hlam0 hlam1).const_mul lam⁻¹)
  have hint_le : ∫ ξ, ‖zoStochNoise f F (proj y) ξ‖ ∂ν ≤
      ∫ ξ, (1 + lam⁻¹ * Real.exp (lam * ‖zoStochNoise f F (proj y) ξ‖ ^ 2)) ∂ν :=
    integral_mono hint_lhs hint_rhs hpt
  have hrhs_le :
      ∫ ξ, (1 + lam⁻¹ * Real.exp (lam * ‖zoStochNoise f F (proj y) ξ‖ ^ 2)) ∂ν ≤ C := by
    rw [integral_add (integrable_const 1)
        ((hF_subg.integrable_exp (proj y) hlam0 hlam1).const_mul lam⁻¹),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have hexp_le := hF_subg.integral_exp_le (proj y) hlam0 hlam1
    have hmul_le := mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr hlam0.le)
    linarith
  have hnonneg : 0 ≤ ∫ ξ, ‖zoStochNoise f F (proj y) ξ‖ ∂ν :=
    integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.norm_of_nonneg hnonneg]
  exact hint_le.trans hrhs_le

private lemma integrable_exp_zoStochNoise_prod {α Ξ : Type*} {d : ℕ}
    [MeasurableSpace α] [MeasurableSpace Ξ] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {L σ lam : ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (μY : Measure α) [IsProbabilityMeasure μY] (proj : α → EuclideanSpace ℝ (Fin d))
    (hproj : Measurable proj) (hL : 0 ≤ L) (hf : HasLipschitzGradient L f)
    (hF_meas : Measurable (Function.uncurry F)) (hF_smooth : HasStochasticSmoothness ν L F)
    (hF_subg : HasCondSubGaussianNoise ν σ f F) (hlam0 : 0 < lam) (hlam1 : lam < σ⁻¹ ^ 2) :
    Integrable (fun p : α × Ξ ↦
      Real.exp (lam * ‖zoStochNoise f F (proj p.1) p.2‖ ^ 2)) (μY.prod ν) := by
  have hnoise_sm := aestronglyMeasurable_zoStochNoise_prod μY proj hproj hL hf hF_meas hF_smooth
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.exp (lam * ‖v‖ ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
  have hsm : AEStronglyMeasurable (fun p : α × Ξ ↦
      Real.exp (lam * ‖zoStochNoise f F (proj p.1) p.2‖ ^ 2)) (μY.prod ν) :=
    hcont.comp_aestronglyMeasurable hnoise_sm
  rw [integrable_prod_iff hsm]
  refine ⟨ae_of_all _ fun y ↦ hF_subg.integrable_exp (proj y) hlam0 hlam1, ?_⟩
  have hnorm_sm : AEStronglyMeasurable (fun y : α ↦
      ∫ ξ, ‖Real.exp (lam * ‖zoStochNoise f F (proj y) ξ‖ ^ 2)‖ ∂ν) μY :=
    hsm.norm.integral_prod_right'
  refine Integrable.of_bound hnorm_sm (Real.exp (lam * σ ^ 2)) (ae_of_all _ fun y ↦ ?_)
  have heq : (fun ξ ↦ ‖Real.exp (lam * ‖zoStochNoise f F (proj y) ξ‖ ^ 2)‖) =
      fun ξ ↦ Real.exp (lam * ‖zoStochNoise f F (proj y) ξ‖ ^ 2) := by
    ext ξ; exact Real.norm_of_nonneg (Real.exp_pos _).le
  rw [heq, Real.norm_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
  exact hF_subg.integral_exp_le (proj y) hlam0 hlam1

private lemma ae_condExp_le_const_of_setIntegral_le {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → ℝ} (hg : Integrable g P) (C : ℝ)
    (hle : ∀ s : Set Ω, MeasurableSet[m] s → ∫ ω in s, g ω ∂P ≤ P.real s * C) :
    P[g | m] ≤ᵐ[P] fun _ ↦ C := by
  let _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hcond_sm : StronglyMeasurable[m] (P[g | m]) := stronglyMeasurable_condExp
  have hcond_trim : Integrable[m] (P[g | m]) (P.trim hm) :=
    integrable_condExp.trim hm hcond_sm
  have hC_trim : Integrable[m] (fun _ : Ω ↦ C) (P.trim hm) :=
    integrable_const (m := m) (μ := P.trim hm) C
  refine ae_of_ae_trim hm (@ae_le_of_forall_setIntegral_le Ω m (P.trim hm) _ _
    hcond_trim hC_trim ?_)
  intro s hs _
  rw [← setIntegral_trim hm hcond_sm hs, setIntegral_condExp hm hg hs,
    setIntegral_const (mX := m) (μ := P.trim hm) C, smul_eq_mul, measureReal_def,
    trim_measurableSet_eq hm hs, ← measureReal_def]
  exact hle s hs

/-- Integrability of the Algorithm 1 stochastic gradient noise `e_t = zoStochNoise f F (x_t) (ξ_t)`
under `P`. -/
theorem integrable_zoStochNoise_zoStochIter
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ μ T₀ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF_meas : Measurable (Function.uncurry F))
    (hF_smooth : HasStochasticSmoothness ν L F) (hF_unbiased : HasUnbiasedStochasticGrad ν f F)
    (hF_subg : HasCondSubGaussianNoise ν σ f F)
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (t : ℕ) :
    Integrable (fun ω ↦ zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ t ω) (ξ t ω)) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let _ : IsProbabilityMeasure ν := by
    rw [← (hξ_law t).map_eq]
    exact isProbabilityMeasure_map' (hξ_meas t)
  let X : Ω → EuclideanSpace ℝ (Fin d) := zoStochIter F μ T₀ α x₀ u ξ t
  have hX_filt : Measurable[zoPostDirFiltration u ξ t] X :=
    (stronglyAdapted_zoStochIter hF_meas hu_meas hξ_meas t).measurable.mono
      (zoPreDirFiltration_le_zoPostDirFiltration u ξ t) le_rfl
  have hX_meas : Measurable X := hX_filt.mono ((zoPostDirFiltration u ξ).le t) le_rfl
  have hindep_Xξ : ProbabilityTheory.IndepFun X (ξ t) P :=
    indepFun_of_measurable_zoPostDirFiltration_xi hu_meas hξ_meas hindep hX_filt
  have hmap : P.map (fun ω ↦ (X ω, ξ t ω)) = (P.map X).prod ν := by
    rw [hindep_Xξ.map_prod_eq_prod_map_map hX_meas.aemeasurable (hξ_meas t).aemeasurable,
      (hξ_law t).map_eq]
  let _ : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map' hX_meas
  have hint_prod := integrable_zoStochNoise_prod (P.map X) id measurable_id hL hf hF_meas
    hF_smooth hF_unbiased hF_subg
  rw [← hmap] at hint_prod
  exact hint_prod.comp_aemeasurable (hX_meas.prodMk (hξ_meas t)).aemeasurable

/-- Conditional zero-mean property of `e_t = zoStochNoise f F (x_t) (ξ_t)` with respect to the
post-direction filtration `ℱ_t^u`. -/
theorem condExp_zoStochNoise_zoStochIter_zoPostDirFiltration
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ μ T₀ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF_meas : Measurable (Function.uncurry F))
    (hF_smooth : HasStochasticSmoothness ν L F) (hF_unbiased : HasUnbiasedStochasticGrad ν f F)
    (hF_subg : HasCondSubGaussianNoise ν σ f F)
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (t : ℕ) :
    P[fun ω ↦ zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ t ω) (ξ t ω) |
      zoPostDirFiltration u ξ t] =ᵐ[P] 0 := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let _ : IsProbabilityMeasure ν := by
    rw [← (hξ_law t).map_eq]
    exact isProbabilityMeasure_map' (hξ_meas t)
  have hm_le : zoPostDirFiltration u ξ t ≤ mΩ := (zoPostDirFiltration u ξ).le t
  let e : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ t ω) (ξ t ω)
  have he_int : Integrable e P :=
    integrable_zoStochNoise_zoStochIter hL hf hF_meas hF_smooth hF_unbiased hF_subg
      hu_meas hξ_meas hξ_law hindep t
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm_le he_int
    (fun s _ _ ↦ (integrable_const (0 : EuclideanSpace ℝ (Fin d))).integrableOn)
    (fun s hs _ ↦ ?_) stronglyMeasurable_const.aestronglyMeasurable
  have hs0 : MeasurableSet s := hm_le s hs
  let ind : Ω → ℝ := s.indicator fun _ ↦ (1 : ℝ)
  have hind_m : Measurable[zoPostDirFiltration u ξ t] ind := by
    let _ : MeasurableSpace Ω := zoPostDirFiltration u ξ t
    exact measurable_const.indicator hs
  let X : Ω → EuclideanSpace ℝ (Fin d) := zoStochIter F μ T₀ α x₀ u ξ t
  have hX_m : Measurable[zoPostDirFiltration u ξ t] X :=
    (stronglyAdapted_zoStochIter hF_meas hu_meas hξ_meas t).measurable.mono
      (zoPreDirFiltration_le_zoPostDirFiltration u ξ t) le_rfl
  let Y : Ω → ℝ × EuclideanSpace ℝ (Fin d) := fun ω ↦ (ind ω, X ω)
  have hY_m : Measurable[zoPostDirFiltration u ξ t] Y := hind_m.prodMk hX_m
  have hY_m0 : Measurable Y := hY_m.mono hm_le le_rfl
  have hindep_Yξ : ProbabilityTheory.IndepFun Y (ξ t) P :=
    indepFun_of_measurable_zoPostDirFiltration_xi hu_meas hξ_meas hindep hY_m
  have hmap : P.map (fun ω ↦ (Y ω, ξ t ω)) = (P.map Y).prod ν := by
    rw [hindep_Yξ.map_prod_eq_prod_map_map hY_m0.aemeasurable (hξ_meas t).aemeasurable,
      (hξ_law t).map_eq]
  let _ : IsProbabilityMeasure (P.map Y) := isProbabilityMeasure_map' hY_m0
  let Φ : (ℝ × EuclideanSpace ℝ (Fin d)) × Ξ → EuclideanSpace ℝ (Fin d) := fun p ↦
    clampUnit p.1.1 • zoStochNoise f F p.1.2 p.2
  have hnoise_base := aestronglyMeasurable_zoStochNoise_prod (P.map Y) Prod.snd measurable_snd
    hL hf hF_meas hF_smooth
  have hclamp_sm : AEStronglyMeasurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × Ξ ↦
      clampUnit p.1.1) ((P.map Y).prod ν) :=
    (continuous_clampUnit.measurable.comp
      (measurable_fst.comp measurable_fst)).stronglyMeasurable.aestronglyMeasurable
  have hΦ_sm : AEStronglyMeasurable Φ ((P.map Y).prod ν) := hclamp_sm.smul hnoise_base
  have hΦ_int : Integrable Φ ((P.map Y).prod ν) := by
    have hq_int := integrable_zoStochNoise_prod (P.map Y) Prod.snd measurable_snd hL hf hF_meas
      hF_smooth hF_unbiased hF_subg
    refine hq_int.norm.mono' hΦ_sm (ae_of_all _ fun p ↦ ?_)
    have hcl := clampUnit_mem_Icc p.1.1
    rw [norm_smul, Real.norm_of_nonneg hcl.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hcl.2
  have hΦ_comp (ω : Ω) : Φ (Y ω, ξ t ω) = s.indicator e ω := by
    dsimp [Φ, Y, ind, e, X]
    by_cases hω : ω ∈ s
    · simp [hω, clampUnit_eq_of_mem_Icc ⟨zero_le_one, le_rfl⟩]
    · simp [hω, clampUnit_eq_of_mem_Icc ⟨le_rfl, zero_le_one⟩]
  have hrhs : ∫ ω in s, e ω ∂P = ∫ p, Φ p ∂((P.map Y).prod ν) := by
    rw [← integral_indicator hs0]
    simp_rw [← hΦ_comp]
    rw [← hmap, integral_map (hY_m0.prodMk (hξ_meas t)).aemeasurable]
    simpa [hmap] using hΦ_sm
  rw [hrhs, integral_prod Φ hΦ_int]
  have hinner : ∀ y : ℝ × EuclideanSpace ℝ (Fin d), ∫ z : Ξ, Φ (y, z) ∂ν = 0 := fun y ↦ by
    dsimp [Φ]
    rw [integral_smul, hF_unbiased.integral_zoStochNoise y.2, smul_zero]
  simp_rw [hinner, integral_zero]
  simp only [Pi.zero_apply, integral_zero]

/-- Conditional zero-mean property of `e_t = zoStochNoise f F (x_t) (ξ_t)` with respect to the
pre-direction filtration `ℱ_t^-`. -/
theorem condExp_zoStochNoise_zoStochIter_zoPreDirFiltration
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ μ T₀ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF_meas : Measurable (Function.uncurry F))
    (hF_smooth : HasStochasticSmoothness ν L F) (hF_unbiased : HasUnbiasedStochasticGrad ν f F)
    (hF_subg : HasCondSubGaussianNoise ν σ f F)
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (t : ℕ) :
    P[fun ω ↦ zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ t ω) (ξ t ω) |
      zoPreDirFiltration u ξ t] =ᵐ[P] 0 := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have h12 := zoPreDirFiltration_le_zoPostDirFiltration u ξ t
  have h20 := (zoPostDirFiltration u ξ).le t
  have hpost := condExp_zoStochNoise_zoStochIter_zoPostDirFiltration (μ := μ) (T₀ := T₀) (α := α)
    (x₀ := x₀) hL hf hF_meas hF_smooth hF_unbiased hF_subg hu_meas hξ_meas hξ_law hindep t
  have htow := (condExp_condExp_of_le h12 h20 (μ := P)
    (f := fun ω ↦ zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ t ω) (ξ t ω))).symm
  refine htow.trans ((condExp_congr_ae hpost).trans ?_)
  exact EventuallyEq.of_eq (condExp_const ((zoPreDirFiltration u ξ).le t) 0)

/-- Integrability of `exp (lam * ‖e_t ω‖ ^ 2)` under `P` for `0 < lam < σ⁻¹ ^ 2`. -/
theorem integrable_exp_mul_norm_sq_zoStochNoise_zoStochIter
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ μ T₀ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF_meas : Measurable (Function.uncurry F))
    (hF_smooth : HasStochasticSmoothness ν L F)
    (hF_subg : HasCondSubGaussianNoise ν σ f F)
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (t : ℕ) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < σ⁻¹ ^ 2) :
    Integrable (fun ω ↦
      Real.exp (lam * ‖zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ t ω) (ξ t ω)‖ ^ 2)) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let _ : IsProbabilityMeasure ν := by
    rw [← (hξ_law t).map_eq]
    exact isProbabilityMeasure_map' (hξ_meas t)
  let X : Ω → EuclideanSpace ℝ (Fin d) := zoStochIter F μ T₀ α x₀ u ξ t
  have hX_filt : Measurable[zoPostDirFiltration u ξ t] X :=
    (stronglyAdapted_zoStochIter hF_meas hu_meas hξ_meas t).measurable.mono
      (zoPreDirFiltration_le_zoPostDirFiltration u ξ t) le_rfl
  have hX_meas : Measurable X := hX_filt.mono ((zoPostDirFiltration u ξ).le t) le_rfl
  have hindep_Xξ : ProbabilityTheory.IndepFun X (ξ t) P :=
    indepFun_of_measurable_zoPostDirFiltration_xi hu_meas hξ_meas hindep hX_filt
  have hmap : P.map (fun ω ↦ (X ω, ξ t ω)) = (P.map X).prod ν := by
    rw [hindep_Xξ.map_prod_eq_prod_map_map hX_meas.aemeasurable (hξ_meas t).aemeasurable,
      (hξ_law t).map_eq]
  let _ : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map' hX_meas
  have hint_prod := integrable_exp_zoStochNoise_prod (P.map X) id measurable_id hL hf hF_meas
    hF_smooth hF_subg hlam0 hlam1
  rw [← hmap] at hint_prod
  exact hint_prod.comp_aemeasurable (hX_meas.prodMk (hξ_meas t)).aemeasurable

/-- Conditional exponential-moment bound for `e_t = zoStochNoise f F (x_t) (ξ_t)` with respect to
the post-direction filtration `ℱ_t^u`. -/
theorem condExp_exp_mul_norm_sq_zoStochNoise_zoPostDirFiltration
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ μ T₀ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF_meas : Measurable (Function.uncurry F))
    (hF_smooth : HasStochasticSmoothness ν L F)
    (hF_subg : HasCondSubGaussianNoise ν σ f F)
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (t : ℕ) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < σ⁻¹ ^ 2) :
    P[fun ω ↦ Real.exp (lam * ‖zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ t ω) (ξ t ω)‖ ^ 2) |
      zoPostDirFiltration u ξ t] ≤ᵐ[P] fun _ ↦ Real.exp (lam * σ ^ 2) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let _ : IsProbabilityMeasure ν := by
    rw [← (hξ_law t).map_eq]
    exact isProbabilityMeasure_map' (hξ_meas t)
  have hm_le : zoPostDirFiltration u ξ t ≤ mΩ := (zoPostDirFiltration u ξ).le t
  let g : Ω → ℝ := fun ω ↦
    Real.exp (lam * ‖zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ t ω) (ξ t ω)‖ ^ 2)
  have hg_int : Integrable g P :=
    integrable_exp_mul_norm_sq_zoStochNoise_zoStochIter hL hf hF_meas hF_smooth hF_subg
      hu_meas hξ_meas hξ_law hindep t hlam0 hlam1
  let C : ℝ := Real.exp (lam * σ ^ 2)
  refine @ae_condExp_le_const_of_setIntegral_le Ω (zoPostDirFiltration u ξ t) mΩ hm_le P _ g hg_int
    C fun s hs ↦ ?_
  have hs0 : MeasurableSet s := hm_le s hs
  let ind : Ω → ℝ := s.indicator fun _ ↦ (1 : ℝ)
  have hind_m : Measurable[zoPostDirFiltration u ξ t] ind := by
    let _ : MeasurableSpace Ω := zoPostDirFiltration u ξ t
    exact measurable_const.indicator hs
  let X : Ω → EuclideanSpace ℝ (Fin d) := zoStochIter F μ T₀ α x₀ u ξ t
  have hX_m : Measurable[zoPostDirFiltration u ξ t] X :=
    (stronglyAdapted_zoStochIter hF_meas hu_meas hξ_meas t).measurable.mono
      (zoPreDirFiltration_le_zoPostDirFiltration u ξ t) le_rfl
  let Y : Ω → ℝ × EuclideanSpace ℝ (Fin d) := fun ω ↦ (ind ω, X ω)
  have hY_m : Measurable[zoPostDirFiltration u ξ t] Y := hind_m.prodMk hX_m
  have hY_m0 : Measurable Y := hY_m.mono hm_le le_rfl
  have hindep_Yξ : ProbabilityTheory.IndepFun Y (ξ t) P :=
    indepFun_of_measurable_zoPostDirFiltration_xi hu_meas hξ_meas hindep hY_m
  have hmap : P.map (fun ω ↦ (Y ω, ξ t ω)) = (P.map Y).prod ν := by
    rw [hindep_Yξ.map_prod_eq_prod_map_map hY_m0.aemeasurable (hξ_meas t).aemeasurable,
      (hξ_law t).map_eq]
  let _ : IsProbabilityMeasure (P.map Y) := isProbabilityMeasure_map' hY_m0
  let Φ : (ℝ × EuclideanSpace ℝ (Fin d)) × Ξ → ℝ := fun p ↦
    clampUnit p.1.1 * Real.exp (lam * ‖zoStochNoise f F p.1.2 p.2‖ ^ 2)
  have hnoise_sm := aestronglyMeasurable_zoStochNoise_prod (P.map Y) Prod.snd measurable_snd
    hL hf hF_meas hF_smooth
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ Real.exp (lam * ‖v‖ ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
  have hbase_sm : AEStronglyMeasurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × Ξ ↦
      Real.exp (lam * ‖zoStochNoise f F p.1.2 p.2‖ ^ 2)) ((P.map Y).prod ν) :=
    hcont.comp_aestronglyMeasurable hnoise_sm
  have hclamp_sm : AEStronglyMeasurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × Ξ ↦
      clampUnit p.1.1) ((P.map Y).prod ν) :=
    (continuous_clampUnit.measurable.comp
      (measurable_fst.comp measurable_fst)).stronglyMeasurable.aestronglyMeasurable
  have hΦ_sm : AEStronglyMeasurable Φ ((P.map Y).prod ν) := hclamp_sm.mul hbase_sm
  have hΦ_int : Integrable Φ ((P.map Y).prod ν) := by
    have hq_int := integrable_exp_zoStochNoise_prod (P.map Y) Prod.snd measurable_snd hL hf
      hF_meas hF_smooth hF_subg hlam0 hlam1
    refine hq_int.mono' hΦ_sm (ae_of_all _ fun p ↦ ?_)
    have hcl := clampUnit_mem_Icc p.1.1
    rw [Real.norm_of_nonneg (mul_nonneg hcl.1 (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hcl.2
  have hΦ_comp (ω : Ω) : Φ (Y ω, ξ t ω) = s.indicator g ω := by
    dsimp [Φ, Y, ind, g, X]
    by_cases hω : ω ∈ s
    · simp [hω, clampUnit_eq_of_mem_Icc ⟨zero_le_one, le_rfl⟩]
    · simp [hω, clampUnit_eq_of_mem_Icc ⟨le_rfl, zero_le_one⟩]
  have hlhs_eq : ∫ ω in s, g ω ∂P =
      ∫ y : ℝ × EuclideanSpace ℝ (Fin d),
        (∫ z : Ξ, Φ (y, z) ∂ν) ∂(P.map Y) := by
    rw [← integral_indicator hs0]
    simp_rw [← hΦ_comp]
    rw [← integral_map (hY_m0.prodMk (hξ_meas t)).aemeasurable (by simpa [hmap] using hΦ_sm),
      hmap, integral_prod Φ hΦ_int]
  have hinner_le : (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∫ z : Ξ, Φ (y, z) ∂ν) ≤
      fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ clampUnit y.1 * C := fun y ↦ by
    dsimp [Φ]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hF_subg.integral_exp_le y.2 hlam0 hlam1)
      (clampUnit_mem_Icc y.1).1
  have hleft_int : Integrable (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∫ z : Ξ, Φ (y, z) ∂ν)
      (P.map Y) :=
    hΦ_int.integral_prod_left
  have hright_int : Integrable (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ clampUnit y.1 * C)
      (P.map Y) :=
    (Integrable.of_bound
      ((continuous_clampUnit.comp
        continuous_fst).measurable.stronglyMeasurable.aestronglyMeasurable)
      1 (ae_of_all _ fun y ↦ by
        have hcl := clampUnit_mem_Icc y.1
        dsimp only [Function.comp_def]
        rw [Real.norm_of_nonneg hcl.1]
        exact hcl.2)).mul_const C
  have hmap_fst : ∫ y : ℝ × EuclideanSpace ℝ (Fin d), clampUnit y.1 ∂(P.map Y) = P.real s := by
    change ∫ y : ℝ × EuclideanSpace ℝ (Fin d), (clampUnit ∘ Prod.fst) y ∂(P.map Y) = P.real s
    rw [integral_map hY_m0.aemeasurable
      ((continuous_clampUnit.measurable.comp
        measurable_fst).stronglyMeasurable.aestronglyMeasurable)]
    have hind_clamp (ω : Ω) : (clampUnit ∘ Prod.fst) (Y ω) = ind ω := by
      dsimp [Y, ind]
      by_cases hω : ω ∈ s
      · simp [hω, clampUnit_eq_of_mem_Icc ⟨zero_le_one, le_rfl⟩]
      · simp [hω, clampUnit_eq_of_mem_Icc ⟨le_rfl, zero_le_one⟩]
    simp_rw [hind_clamp]
    rw [integral_indicator hs0, setIntegral_const, smul_eq_mul, mul_one]
  calc ∫ ω in s, g ω ∂P
      = ∫ y : ℝ × EuclideanSpace ℝ (Fin d), (∫ z : Ξ, Φ (y, z) ∂ν) ∂(P.map Y) := hlhs_eq
    _ ≤ ∫ y : ℝ × EuclideanSpace ℝ (Fin d), clampUnit y.1 * C ∂(P.map Y) :=
        integral_mono hleft_int hright_int hinner_le
    _ = P.real s * C := by rw [integral_mul_const, hmap_fst]

/-- Conditional exponential-moment bound for `e_t = zoStochNoise f F (x_t) (ξ_t)` with respect to
the pre-direction filtration `ℱ_t^-`. -/
theorem condExp_exp_mul_norm_sq_zoStochNoise_zoPreDirFiltration
    {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {ν : Measure Ξ}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L σ μ T₀ α : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ}
    (hL : 0 ≤ L) (hf : HasLipschitzGradient L f) (hF_meas : Measurable (Function.uncurry F))
    (hF_smooth : HasStochasticSmoothness ν L F)
    (hF_subg : HasCondSubGaussianNoise ν σ f F)
    (hu_meas : ∀ s, Measurable (u s)) (hξ_meas : ∀ s, Measurable (ξ s))
    (hξ_law : ∀ s, ProbabilityTheory.HasLaw (ξ s) ν P)
    (hindep : ProbabilityTheory.iIndep
      (Sum.elim (fun t ↦ MeasurableSpace.comap (u t) inferInstance)
        (fun t ↦ MeasurableSpace.comap (ξ t) inferInstance)) P)
    (t : ℕ) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < σ⁻¹ ^ 2) :
    P[fun ω ↦ Real.exp (lam * ‖zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ t ω) (ξ t ω)‖ ^ 2) |
      zoPreDirFiltration u ξ t] ≤ᵐ[P] fun _ ↦ Real.exp (lam * σ ^ 2) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have h12 := zoPreDirFiltration_le_zoPostDirFiltration u ξ t
  have h20 := (zoPostDirFiltration u ξ).le t
  have hpost := condExp_exp_mul_norm_sq_zoStochNoise_zoPostDirFiltration (μ := μ) (T₀ := T₀)
    (α := α) (x₀ := x₀) hL hf hF_meas hF_smooth hF_subg hu_meas hξ_meas hξ_law hindep t
    hlam0 hlam1
  have htow := (condExp_condExp_of_le h12 h20 (μ := P)
    (f := fun ω ↦ Real.exp
      (lam * ‖zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ t ω) (ξ t ω)‖ ^ 2))).symm
  have hmono := condExp_mono (m := zoPreDirFiltration u ξ t) integrable_condExp
    (integrable_const (Real.exp (lam * σ ^ 2))) hpost
  rw [condExp_const ((zoPreDirFiltration u ξ).le t) (Real.exp (lam * σ ^ 2))] at hmono
  exact htow.le.trans hmono

end ConditionalSubGaussian

/-! ### 3. One-Step Descent Lemma -/

section OneStepDescent

/-- Rank-one inner product identity `⟪g, ⟪u, e⟫_ℝ • u⟫_ℝ = ⟪g, u⟫_ℝ * ⟪u, e⟫_ℝ`. -/
theorem inner_gradient_smul_inner_eq {d : ℕ} (g u e : EuclideanSpace ℝ (Fin d)) :
    ⟪g, ⟪u, e⟫_ℝ • u⟫_ℝ = ⟪g, u⟫_ℝ * ⟪u, e⟫_ℝ := by
  rw [real_inner_smul_right, mul_comm]

/-- Deterministic one-step descent inequality (`\label{lem:dec_1}`, `\eqref{eq:dec_1}`,
`\eqref{eq:def}`): for `L`-smooth `μ`-strongly convex `f`, `L`-smooth sample `F (·; ξ)`, and
stepsize `0 ≤ η ≤ 1 / (8 * L * ‖u‖ ^ 2)` (including `u = 0`, where `η = 0` and both sides match),
`f (x - η • g) - f x^* ≤ (1 - (μ * η * ‖u‖ ^ 2 / 2) * zoDirProj f x u a) * (f x - f x^*) +
  η * ⟪gradient f x, ⟪u, e⟫_ℝ • u⟫_ℝ + 2 * L * η ^ 2 * ‖u‖ ^ 2 * ⟪u, e⟫_ℝ ^ 2 + Δ_{α,t}`. -/
theorem apply_zoStochStep_le {d : ℕ} {Ξ : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ α η : ℝ} (hL : 0 < L) (hα : 0 < α) (hμ : 0 < μ)
    (hf : HasLipschitzGradient L f) (hsc : StrongConvexOn Set.univ μ f)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinOn f Set.univ xStar)
    (x u a : EuclideanSpace ℝ (Fin d)) {ξ : Ξ}
    (hFξ : HasLipschitzGradient L (fun y ↦ F y ξ))
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / (8 * L * ‖u‖ ^ 2)) :
    f (x - η • twoPointStochGradEst F α x u ξ) - f xStar ≤
      (1 - (μ * η * ‖u‖ ^ 2 / 2) * zoDirProj f x u a) * (f x - f xStar) +
        η * ⟪gradient f x, ⟪u, zoStochNoise f F x ξ⟫_ℝ • u⟫_ℝ +
        2 * L * η ^ 2 * ‖u‖ ^ 2 * ⟪u, zoStochNoise f F x ξ⟫_ℝ ^ 2 +
        zoStochBias F L α η x u ξ := by
  have _ := hα
  have _ := hFξ
  let g := twoPointStochGradEst F α x u ξ
  let β := zoStochGradRem F α x u ξ
  let e := zoStochNoise f F x ξ
  let x' := x - η • g
  have hsmooth : f x' ≤ f x + ⟪gradient f x, x' - x⟫_ℝ + L / 2 * ‖x' - x‖ ^ 2 :=
    hf.apply_le_add_inner_gradient_add_half_norm_sq hL.le x x'
  have hdiff_x' : x' - x = -(η • g) := by
    dsimp [x']
    abel
  have hlin : ⟪gradient f x, x' - x⟫_ℝ = -(η * ⟪gradient f x, g⟫_ℝ) := by
    rw [hdiff_x', inner_neg_right, real_inner_smul_right]
  have hquad : L / 2 * ‖x' - x‖ ^ 2 = L * η ^ 2 / 2 * ‖g‖ ^ 2 := by
    rw [hdiff_x', norm_neg, norm_smul, Real.norm_of_nonneg hη0, mul_pow]
    ring
  rw [hlin, hquad] at hsmooth
  have hg_decomp : g = ⟪u, gradient (fun y ↦ F y ξ) x⟫_ℝ • u + β • u :=
    twoPointStochGradEst_eq_decomp F α x u ξ
  have he_eq : gradient (fun y ↦ F y ξ) x = gradient f x - e := by
    dsimp [e]
    rw [zoStochNoise_apply]
    abel
  have hinner_ξ : ⟪u, gradient (fun y ↦ F y ξ) x⟫_ℝ = ⟪u, gradient f x⟫_ℝ - ⟪u, e⟫_ℝ := by
    rw [he_eq, inner_sub_right]
  have hinner_g : ⟪gradient f x, g⟫_ℝ =
      ⟪u, gradient f x⟫_ℝ ^ 2 - ⟪gradient f x, ⟪u, e⟫_ℝ • u⟫_ℝ + β * ⟪u, gradient f x⟫_ℝ := by
    rw [hg_decomp, inner_add_right, real_inner_smul_right, real_inner_smul_right, hinner_ξ,
      real_inner_comm u (gradient f x), inner_gradient_smul_inner_eq,
      real_inner_comm (gradient f x) u]
    ring
  have hnorm_g_sq : ‖g‖ ^ 2 =
      (⟪u, gradient (fun y ↦ F y ξ) x⟫_ℝ + β) ^ 2 * ‖u‖ ^ 2 := by
    rw [hg_decomp, ← add_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsq1 : (⟪u, gradient (fun y ↦ F y ξ) x⟫_ℝ + β) ^ 2 ≤
      2 * (⟪u, gradient (fun y ↦ F y ξ) x⟫_ℝ ^ 2 + β ^ 2) := by
    nlinarith [sq_nonneg (⟪u, gradient (fun y ↦ F y ξ) x⟫_ℝ - β)]
  have hsq2 : ⟪u, gradient (fun y ↦ F y ξ) x⟫_ℝ ^ 2 ≤
      2 * (⟪u, gradient f x⟫_ℝ ^ 2 + ⟪u, e⟫_ℝ ^ 2) := by
    rw [hinner_ξ]
    nlinarith [sq_nonneg (⟪u, gradient f x⟫_ℝ + ⟪u, e⟫_ℝ)]
  have hnorm_bound : L * η ^ 2 / 2 * ‖g‖ ^ 2 ≤
      2 * L * η ^ 2 * ‖u‖ ^ 2 * ⟪u, gradient f x⟫_ℝ ^ 2 +
        2 * L * η ^ 2 * ‖u‖ ^ 2 * ⟪u, e⟫_ℝ ^ 2 +
        L * η ^ 2 * β ^ 2 * ‖u‖ ^ 2 := by
    rw [hnorm_g_sq]
    have h1 : ‖u‖ ^ 2 * (⟪u, gradient (fun y ↦ F y ξ) x⟫_ℝ + β) ^ 2 ≤
        ‖u‖ ^ 2 * (2 * (2 * (⟪u, gradient f x⟫_ℝ ^ 2 + ⟪u, e⟫_ℝ ^ 2) + β ^ 2)) := by
      gcongr
      linarith
    have hcoeff : 0 ≤ L * η ^ 2 / 2 := by positivity
    calc L * η ^ 2 / 2 * ((⟪u, gradient (fun y ↦ F y ξ) x⟫_ℝ + β) ^ 2 * ‖u‖ ^ 2)
        = (L * η ^ 2 / 2) * (‖u‖ ^ 2 * (⟪u, gradient (fun y ↦ F y ξ) x⟫_ℝ + β) ^ 2) := by ring
      _ ≤ (L * η ^ 2 / 2) *
            (‖u‖ ^ 2 * (2 * (2 * (⟪u, gradient f x⟫_ℝ ^ 2 + ⟪u, e⟫_ℝ ^ 2) + β ^ 2))) :=
          mul_le_mul_of_nonneg_left h1 hcoeff
      _ = 2 * L * η ^ 2 * ‖u‖ ^ 2 * ⟪u, gradient f x⟫_ℝ ^ 2 +
            2 * L * η ^ 2 * ‖u‖ ^ 2 * ⟪u, e⟫_ℝ ^ 2 +
            L * η ^ 2 * β ^ 2 * ‖u‖ ^ 2 := by ring
  have hamgm : -(η * (β * ⟪u, gradient f x⟫_ℝ)) ≤
      η * β ^ 2 / 2 + η * ⟪u, gradient f x⟫_ℝ ^ 2 / 2 := by
    have h0 : -(β * ⟪u, gradient f x⟫_ℝ) ≤ β ^ 2 / 2 + ⟪u, gradient f x⟫_ℝ ^ 2 / 2 := by
      nlinarith [sq_nonneg (β + ⟪u, gradient f x⟫_ℝ)]
    calc -(η * (β * ⟪u, gradient f x⟫_ℝ)) = η * (-(β * ⟪u, gradient f x⟫_ℝ)) := by ring
      _ ≤ η * (β ^ 2 / 2 + ⟪u, gradient f x⟫_ℝ ^ 2 / 2) := mul_le_mul_of_nonneg_left h0 hη0
      _ = η * β ^ 2 / 2 + η * ⟪u, gradient f x⟫_ℝ ^ 2 / 2 := by ring
  have hstep1 : f x' - f xStar ≤
      (f x - f xStar) - η / 2 * (1 - 4 * L * η * ‖u‖ ^ 2) * ⟪u, gradient f x⟫_ℝ ^ 2 +
        η * ⟪gradient f x, ⟪u, e⟫_ℝ • u⟫_ℝ +
        2 * L * η ^ 2 * ‖u‖ ^ 2 * ⟪u, e⟫_ℝ ^ 2 +
        zoStochBias F L α η x u ξ := by
    rw [hinner_g] at hsmooth
    rw [zoStochBias_apply]
    dsimp [x', β, e] at hsmooth hnorm_bound hamgm ⊢
    linarith
  have hη_bound : 4 * L * η * ‖u‖ ^ 2 ≤ 1 / 2 := by
    by_cases hu : u = 0
    · simp [hu]
    · have _hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
      have hmul : η * (8 * L * ‖u‖ ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).mp hη
      linarith
  have hstep2 : f x' - f xStar ≤
      (f x - f xStar) - η / 4 * ⟪u, gradient f x⟫_ℝ ^ 2 +
        η * ⟪gradient f x, ⟪u, e⟫_ℝ • u⟫_ℝ +
        2 * L * η ^ 2 * ‖u‖ ^ 2 * ⟪u, e⟫_ℝ ^ 2 +
        zoStochBias F L α η x u ξ := by
    have hcoef : 1 / 2 ≤ 1 - 4 * L * η * ‖u‖ ^ 2 := by linarith
    have hmul : η / 2 * (1 / 2) * ⟪u, gradient f x⟫_ℝ ^ 2 ≤
        η / 2 * (1 - 4 * L * η * ‖u‖ ^ 2) * ⟪u, gradient f x⟫_ℝ ^ 2 := by
      gcongr
    linarith
  have hpl_term : (μ * η * ‖u‖ ^ 2 / 2) * zoDirProj f x u a * (f x - f xStar) ≤
      η / 4 * ⟪u, gradient f x⟫_ℝ ^ 2 := by
    by_cases hg0 : gradient f x = 0
    · have hx_eq : x = xStar :=
        eq_of_gradient_eq_zero_of_strongConvexOn hμ hf.differentiable hsc hxStar hg0
      rw [hx_eq, sub_self, mul_zero]
      positivity
    · by_cases hu0 : u = 0
      · simp [hu0]
      · have hpl := two_mul_sub_le_norm_gradient_sq_of_strongConvexOn hμ.le hf.differentiable hsc x
          xStar
        have hproj := zoDirProj_eq_of_gradient_ne_zero hg0 u a
        have hg_sq_ne : ‖gradient f x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg0)
        have hu_sq_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
        have _hgap_nonneg : 0 ≤ f x - f xStar := sub_nonneg.mpr (hxStar (Set.mem_univ x))
        have hcoef_nonneg : 0 ≤ η / 4 * (⟪u, gradient f x⟫_ℝ ^ 2 / ‖gradient f x‖ ^ 2) := by
          positivity
        have hmul_pl : 2 * μ * (f x - f xStar) *
            (η / 4 * (⟪u, gradient f x⟫_ℝ ^ 2 / ‖gradient f x‖ ^ 2)) ≤
            ‖gradient f x‖ ^ 2 * (η / 4 * (⟪u, gradient f x⟫_ℝ ^ 2 / ‖gradient f x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hpl hcoef_nonneg
        have hlhs_eq : (μ * η * ‖u‖ ^ 2 / 2) * zoDirProj f x u a * (f x - f xStar) =
            2 * μ * (f x - f xStar) *
              (η / 4 * (⟪u, gradient f x⟫_ℝ ^ 2 / ‖gradient f x‖ ^ 2)) := by
          rw [hproj]
          field_simp [hu_sq_ne, hg_sq_ne]
          ring
        have hrhs_eq : ‖gradient f x‖ ^ 2 *
            (η / 4 * (⟪u, gradient f x⟫_ℝ ^ 2 / ‖gradient f x‖ ^ 2)) =
            η / 4 * ⟪u, gradient f x⟫_ℝ ^ 2 := by
          field_simp [hg_sq_ne]
        linarith
  have hrhs_rewrite : (1 - (μ * η * ‖u‖ ^ 2 / 2) * zoDirProj f x u a) * (f x - f xStar) =
      (f x - f xStar) - (μ * η * ‖u‖ ^ 2 / 2) * zoDirProj f x u a * (f x - f xStar) := by
    ring
  rw [hrhs_rewrite]
  dsimp [x', e] at hstep2 ⊢
  linarith

/-- Algorithm 1 one-step descent inequality at iterate `t` (`\label{lem:dec_1}`, `\eqref{eq:dec_1}`)
for `η_t = zoStochStepsize μ T₀ t (u t ω)`. -/
theorem apply_zoStochIter_succ_le_one_step {d : ℕ} {Ω Ξ : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} (hL : 0 < L) (hα : 0 < α) (hμ : 0 < μ) (hT₀ : 0 < T₀)
    (hf : HasLipschitzGradient L f) (hsc : StrongConvexOn Set.univ μ f)
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinOn f Set.univ xStar)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ} (t : ℕ) (ω : Ω)
    (a : EuclideanSpace ℝ (Fin d))
    (hFξ : HasLipschitzGradient L (fun y ↦ F y (ξ t ω)))
    (hη : zoStochStepsize μ T₀ t (u t ω) ≤ 1 / (8 * L * ‖u t ω‖ ^ 2)) :
    f (zoStochIter F μ T₀ α x₀ u ξ (t + 1) ω) - f xStar ≤
      (1 - (μ * zoStochStepsize μ T₀ t (u t ω) * ‖u t ω‖ ^ 2 / 2) *
          zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) a) *
        (f (zoStochIter F μ T₀ α x₀ u ξ t ω) - f xStar) +
        zoStochStepsize μ T₀ t (u t ω) *
          ⟪gradient f (zoStochIter F μ T₀ α x₀ u ξ t ω),
            ⟪u t ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ t ω) (ξ t ω)⟫_ℝ • u t ω⟫_ℝ +
        2 * L * zoStochStepsize μ T₀ t (u t ω) ^ 2 * ‖u t ω‖ ^ 2 *
          ⟪u t ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ t ω) (ξ t ω)⟫_ℝ ^ 2 +
        zoStochBias F L α (zoStochStepsize μ T₀ t (u t ω))
          (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) (ξ t ω) := by
  rw [zoStochIter_succ]
  dsimp only
  rw [zoStochStep_apply]
  exact apply_zoStochStep_le hL hα hμ hf hsc hxStar (zoStochIter F μ T₀ α x₀ u ξ t ω)
    (u t ω) a hFξ (zoStochStepsize_nonneg hμ.le hT₀.le t (u t ω)) hη

/-- Normalized-stepsize form of the one-step descent inequality for `T₀ = 32 * d * L / μ`,
simplifying `(μ * η_t * ‖u_t‖ ^ 2 / 2) * zoDirProj` to `(2 * d / (t + T₀)) * zoDirProj`
(`zo_hp_stochastic_subgaussian_arxiv.tex:L3094-3103`). -/
theorem apply_zoStochIter_succ_le_normalized {d : ℕ} {Ω Ξ : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {L μ T₀ α : ℝ} (hL : 0 < L) (hα : 0 < α) (hμ : 0 < μ) (hT₀ : 0 < T₀)
    (hf : HasLipschitzGradient L f) (hsc : StrongConvexOn Set.univ μ f)
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} (hxStar : IsMinOn f Set.univ xStar)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ξ : ℕ → Ω → Ξ} (t : ℕ) (ω : Ω)
    (a : EuclideanSpace ℝ (Fin d))
    (hFξ : HasLipschitzGradient L (fun y ↦ F y (ξ t ω)))
    (hη : zoStochStepsize μ T₀ t (u t ω) ≤ 1 / (8 * L * ‖u t ω‖ ^ 2)) :
    f (zoStochIter F μ T₀ α x₀ u ξ (t + 1) ω) - f xStar ≤
      (1 - 2 * (d : ℝ) / ((t : ℝ) + T₀) *
          zoDirProj f (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) a) *
        (f (zoStochIter F μ T₀ α x₀ u ξ t ω) - f xStar) +
        zoStochStepsize μ T₀ t (u t ω) *
          ⟪gradient f (zoStochIter F μ T₀ α x₀ u ξ t ω),
            ⟪u t ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ t ω) (ξ t ω)⟫_ℝ • u t ω⟫_ℝ +
        2 * L * zoStochStepsize μ T₀ t (u t ω) ^ 2 * ‖u t ω‖ ^ 2 *
          ⟪u t ω, zoStochNoise f F (zoStochIter F μ T₀ α x₀ u ξ t ω) (ξ t ω)⟫_ℝ ^ 2 +
        zoStochBias F L α (zoStochStepsize μ T₀ t (u t ω))
          (zoStochIter F μ T₀ α x₀ u ξ t ω) (u t ω) (ξ t ω) := by
  have hbase := apply_zoStochIter_succ_le_one_step hL hα hμ hT₀ hf hsc hxStar (x₀ := x₀)
    t ω a hFξ hη
  by_cases hu : u t ω = 0
  · refine hbase.trans_eq ?_
    simp [hu, zoDirProj_apply]
  · have hmul : μ * zoStochStepsize μ T₀ t (u t ω) * ‖u t ω‖ ^ 2 / 2 =
        2 * (d : ℝ) / ((t : ℝ) + T₀) := by
      rw [mul_assoc, zoStochStepsize_mul_norm_sq μ T₀ t hu]
      have ht_pos : (0 : ℝ) < (t : ℝ) + T₀ := by positivity
      field_simp [hμ.ne', ht_pos.ne']
      ring
    rwa [hmul] at hbase

end OneStepDescent

end Papers.arxiv_2605_26547

end
