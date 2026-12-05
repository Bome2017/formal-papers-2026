module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongseok Namkoong, "Local Sensitivity Under
   Transport Restrictions", arXiv:2606.04276, https://arxiv.org/abs/2606.04276. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04276.CausalBasic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Spatial Gradient of the Causal EIF and Unrestricted Gradient Energy

This module formalizes the continuous-coordinate Riesz--Fréchet spatial gradient of the causal
AIPW efficient influence function and its exact three-term unrestricted gradient energy
decomposition under standard Lean axioms:

1. **Continuous-coordinate spatial gradient**: we define `obsSpatialGrad` on `WithLp 2 (E × ℝ)`
   holding the discrete treatment indicator fixed, and compute its outcome
   (`obsSpatialGrad_causalEIF_snd`) and covariate (`obsSpatialGrad_causalEIF_fst`) components via
   Fréchet differentiation.
2. **Unrestricted gradient energy decomposition**: we establish $L^2(P_0)$ integrability
   (`causalEIFGradLp`) and prove the orthogonal three-term unrestricted gradient energy identity
   (`integral_norm_obsSpatialGrad_causalEIF_sq`) into regression-slope, propensity-slope, and
   outcome-coordinate terms.

## Main declarations

- `Papers.arxiv_2606_04276.obsSpatialGrad`, `Papers.arxiv_2606_04276.obsSpatialGrad_causalEIF`,
  `Papers.arxiv_2606_04276.obsSpatialGrad_causalEIF_snd`,
  `Papers.arxiv_2606_04276.obsSpatialGrad_causalEIF_fst`.
- `Papers.arxiv_2606_04276.memLp_obsSpatialGrad_causalEIF`,
  `Papers.arxiv_2606_04276.causalEIFGradLp`,
  `Papers.arxiv_2606_04276.integral_norm_obsSpatialGrad_causalEIF_sq`,
  `Papers.arxiv_2606_04276.norm_causalEIFGradLp_sq`,
  `Papers.arxiv_2606_04276.integral_norm_obsSpatialGrad_causalEIF_fst_sq`.

## Source correspondence

Source: `causal.tex`.

- `\label{eq:grad-mean}`, `\label{eq:grad-x}`: `obsSpatialGrad`,
  `measurable_obsSpatialGrad`, `obsSpatialGrad_causalEIF`, `obsSpatialGrad_causalEIF_snd`,
  `obsSpatialGrad_causalEIF_fst`.
- `\label{eq:grad-energy-aipw}`: `memLp_obsSpatialGrad_causalEIF`, `causalEIFGradLp`,
  `integrable_regression_slope_term`, `integrable_propensity_slope_term`,
  `integrable_outcome_coord_term`, `integral_norm_obsSpatialGrad_causalEIF_sq`,
  `integral_norm_obsSpatialGrad_causalEIF_sq_map_fst`,
  `integral_norm_obsSpatialGrad_causalEIF_fst_sq`.

## Formalization Notes

None.
-/

open MeasureTheory Filter InnerProductSpace
open scoped ENNReal Gradient InnerProductSpace ProbabilityTheory Topology

namespace Papers.arxiv_2606_04276

@[expose] public section

/-! ### 3. Genuine Spatial Gradient of the Causal EIF and Unrestricted Gradient Energy -/

section SpatialGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Continuous-coordinate Riesz--Fréchet spatial gradient of $f : E \times \mathrm{Bool} \times
\mathbb{R} \to \mathbb{R}$ on `WithLp 2 (E × ℝ)` holding the discrete treatment indicator
fixed. -/
noncomputable def obsSpatialGrad (f : E × Bool × ℝ → ℝ) (o : E × Bool × ℝ) :
    WithLp 2 (E × ℝ) :=
  gradient (fun z : WithLp 2 (E × ℝ) ↦ f ((WithLp.ofLp z).1, o.2.1, (WithLp.ofLp z).2))
    (WithLp.toLp 2 (o.1, o.2.2))

/-- Definitional equality for `obsSpatialGrad`. -/
theorem obsSpatialGrad_def (f : E × Bool × ℝ → ℝ) (o : E × Bool × ℝ) :
    obsSpatialGrad f o =
      gradient (fun z : WithLp 2 (E × ℝ) ↦ f ((WithLp.ofLp z).1, o.2.1, (WithLp.ofLp z).2))
        (WithLp.toLp 2 (o.1, o.2.2)) := rfl

/-- Squared Euclidean product norm of `obsSpatialGrad f o` as the sum of its covariate and
outcome gradient norm squares. -/
theorem norm_obsSpatialGrad_sq (f : E × Bool × ℝ → ℝ) (o : E × Bool × ℝ) :
    ‖obsSpatialGrad f o‖ ^ 2 =
      ‖(WithLp.ofLp (obsSpatialGrad f o)).1‖ ^ 2 +
        ‖(WithLp.ofLp (obsSpatialGrad f o)).2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 (obsSpatialGrad f o)

/-- Borel measurability of `obsSpatialGrad f` for every function $f : E \times \mathrm{Bool}
\times \mathbb{R} \to \mathbb{R}$. -/
theorem measurable_obsSpatialGrad [MeasurableSpace E] [BorelSpace E]
    (f : E × Bool × ℝ → ℝ) : Measurable (obsSpatialGrad f) := by
  let gTrue : WithLp 2 (E × ℝ) → ℝ := fun z ↦ f ((WithLp.ofLp z).1, true, (WithLp.ofLp z).2)
  let gFalse : WithLp 2 (E × ℝ) → ℝ := fun z ↦ f ((WithLp.ofLp z).1, false, (WithLp.ofLp z).2)
  let proj : E × Bool × ℝ → WithLp 2 (E × ℝ) := fun o ↦ WithLp.toLp 2 (o.1, o.2.2)
  have hproj : Measurable proj :=
    (WithLp.measurable_toLp 2 (E × ℝ)).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hite : obsSpatialGrad f =
      fun o ↦ if o.2.1 = true then ∇ gTrue (proj o) else ∇ gFalse (proj o) := by
    ext1 o
    rcases o with ⟨x, b, y⟩
    cases b <;> rfl
  rw [hite]
  exact Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
    ((TauCeti.measurable_gradient gTrue).comp hproj)
    ((TauCeti.measurable_gradient gFalse).comp hproj)

/-- Exact `HasGradientAt` of the continuous-coordinate slice of `causalEIF` on
`WithLp 2 (E × ℝ)`. -/
theorem hasGradientAt_causalEIF_slice [MeasurableSpace E]
    (P₀ : Measure (E × Bool × ℝ)) {π₀ μ₁ : E → ℝ} {o : E × Bool × ℝ}
    (hμ : DifferentiableAt ℝ μ₁ o.1) (hπ : DifferentiableAt ℝ π₀ o.1) (hπ_ne : π₀ o.1 ≠ 0) :
    HasGradientAt
      (fun z : WithLp 2 (E × ℝ) ↦
        causalEIF P₀ π₀ μ₁ ((WithLp.ofLp z).1, o.2.1, (WithLp.ofLp z).2))
      (WithLp.toLp 2
        ((1 - MeasureTheory.trtInd o / π₀ o.1) • ∇ μ₁ o.1 -
          (MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) / π₀ o.1 ^ 2) • ∇ π₀ o.1,
         MeasureTheory.trtInd o / π₀ o.1))
      (WithLp.toLp 2 (o.1, o.2.2)) := by
  let p₁ : WithLp 2 (E × ℝ) →L[ℝ] E := WithLp.fstL 2 ℝ E ℝ
  let p₂ : WithLp 2 (E × ℝ) →L[ℝ] ℝ := WithLp.sndL 2 ℝ E ℝ
  let z₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (o.1, o.2.2)
  let c : ℝ := MeasureTheory.trtInd o
  have hm₁ : HasFDerivAt (fun z : WithLp 2 (E × ℝ) ↦ μ₁ (WithLp.ofLp z).1)
      ((toDual ℝ E (∇ μ₁ o.1)).comp p₁) z₀ := by
    have h₁ : HasFDerivAt μ₁ (toDual ℝ E (∇ μ₁ o.1)) (p₁ z₀) := hμ.hasGradientAt.hasFDerivAt
    exact h₁.comp z₀ p₁.hasFDerivAt
  have hp₁ : HasFDerivAt (fun z : WithLp 2 (E × ℝ) ↦ π₀ (WithLp.ofLp z).1)
      ((toDual ℝ E (∇ π₀ o.1)).comp p₁) z₀ := by
    have h₁ : HasFDerivAt π₀ (toDual ℝ E (∇ π₀ o.1)) (p₁ z₀) := hπ.hasGradientAt.hasFDerivAt
    exact h₁.comp z₀ p₁.hasFDerivAt
  have hp_inv : HasFDerivAt (fun z : WithLp 2 (E × ℝ) ↦ c * (π₀ (WithLp.ofLp z).1)⁻¹)
      (c • (-(π₀ o.1 ^ 2)⁻¹ • ((toDual ℝ E (∇ π₀ o.1)).comp p₁))) z₀ :=
    ((hasDerivAt_inv hπ_ne).comp_hasFDerivAt z₀ hp₁).const_mul c
  have hres : HasFDerivAt (fun z : WithLp 2 (E × ℝ) ↦ (WithLp.ofLp z).2 - μ₁ (WithLp.ofLp z).1)
      (p₂ - (toDual ℝ E (∇ μ₁ o.1)).comp p₁) z₀ :=
    p₂.hasFDerivAt.sub hm₁
  have hfull := (hm₁.sub_const (targetMean P₀ μ₁)).add (hp_inv.mul hres)
  have hfun_eq :
      (fun z : WithLp 2 (E × ℝ) ↦
        causalEIF P₀ π₀ μ₁ ((WithLp.ofLp z).1, o.2.1, (WithLp.ofLp z).2)) =
      fun z : WithLp 2 (E × ℝ) ↦
        (μ₁ (WithLp.ofLp z).1 - targetMean P₀ μ₁) +
          (c * (π₀ (WithLp.ofLp z).1)⁻¹) * ((WithLp.ofLp z).2 - μ₁ (WithLp.ofLp z).1) := by
    ext z
    simp only [causalEIF_apply, c, MeasureTheory.trtInd_def, div_eq_mul_inv]
  rw [hasGradientAt_iff_hasFDerivAt, hfun_eq]
  refine hfull.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, toDual_apply_apply,
    WithLp.prod_inner_apply, add_apply, smul_apply, sub_apply, inner_sub_left,
    real_inner_smul_left, Real.inner_apply, smul_eq_mul, p₁, p₂, z₀, c,
    WithLp.fstL_apply, WithLp.sndL_apply, WithLp.ofLp_fst, WithLp.ofLp_snd]
  field_simp [hπ_ne]
  ring

/-- Full continuous-coordinate spatial gradient of `causalEIF` on `WithLp 2 (E × ℝ)`. -/
theorem obsSpatialGrad_causalEIF [MeasurableSpace E]
    (P₀ : Measure (E × Bool × ℝ)) {π₀ μ₁ : E → ℝ} {o : E × Bool × ℝ}
    (hμ : DifferentiableAt ℝ μ₁ o.1) (hπ : DifferentiableAt ℝ π₀ o.1) (hπ_ne : π₀ o.1 ≠ 0) :
    obsSpatialGrad (causalEIF P₀ π₀ μ₁) o =
      WithLp.toLp 2
        ((1 - MeasureTheory.trtInd o / π₀ o.1) • ∇ μ₁ o.1 -
          (MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) / π₀ o.1 ^ 2) • ∇ π₀ o.1,
         MeasureTheory.trtInd o / π₀ o.1) :=
  (hasGradientAt_causalEIF_slice P₀ hμ hπ hπ_ne).gradient

/-- Outcome partial derivative $\partial_y \psi(o) = a / \pi_0(x)$ of `causalEIF`. -/
theorem obsSpatialGrad_causalEIF_snd [MeasurableSpace E]
    (P₀ : Measure (E × Bool × ℝ)) {π₀ μ₁ : E → ℝ} {o : E × Bool × ℝ}
    (hμ : DifferentiableAt ℝ μ₁ o.1) (hπ : DifferentiableAt ℝ π₀ o.1) (hπ_ne : π₀ o.1 ≠ 0) :
    (WithLp.ofLp (obsSpatialGrad (causalEIF P₀ π₀ μ₁) o)).2 =
      MeasureTheory.trtInd o / π₀ o.1 := by
  rw [obsSpatialGrad_causalEIF P₀ hμ hπ hπ_ne]

/-- Covariate partial gradient $\partial_x \psi(o)$ of `causalEIF`. -/
theorem obsSpatialGrad_causalEIF_fst [MeasurableSpace E]
    (P₀ : Measure (E × Bool × ℝ)) {π₀ μ₁ : E → ℝ} {o : E × Bool × ℝ}
    (hμ : DifferentiableAt ℝ μ₁ o.1) (hπ : DifferentiableAt ℝ π₀ o.1) (hπ_ne : π₀ o.1 ≠ 0) :
    (WithLp.ofLp (obsSpatialGrad (causalEIF P₀ π₀ μ₁) o)).1 =
      (1 - MeasureTheory.trtInd o / π₀ o.1) • ∇ μ₁ o.1 -
        (MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) / π₀ o.1 ^ 2) • ∇ π₀ o.1 := by
  rw [obsSpatialGrad_causalEIF P₀ hμ hπ hπ_ne]

section GradientEnergy

variable [MeasurableSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem aestronglyMeasurable_covarSigma_of_measurable [BorelSpace E]
    {P₀ : Measure (E × Bool × ℝ)} {f : E → E} (hf_meas : Measurable f)
    (hf_ae : AEStronglyMeasurable (fun o : E × Bool × ℝ ↦ f o.1) P₀) :
    AEStronglyMeasurable[MeasureTheory.covarSigma E] (fun o : E × Bool × ℝ ↦ f o.1) P₀ := by
  let g := hf_ae.mk (fun o : E × Bool × ℝ ↦ f o.1)
  have hg_sm : StronglyMeasurable g := hf_ae.stronglyMeasurable_mk
  have hg_eq : (fun o : E × Bool × ℝ ↦ f o.1) =ᵐ[P₀] g := hf_ae.ae_eq_mk
  let B : Set E := f ⁻¹' closure (Set.range g)
  have hB : MeasurableSet B := hf_meas isClosed_closure.measurableSet
  let f₀ : E → E := B.indicator f
  have hf₀_meas : Measurable f₀ := hf_meas.indicator hB
  have hsep : TopologicalSpace.IsSeparable (closure (Set.range g) ∪ {0}) :=
    hg_sm.isSeparable_range.closure.union (Set.finite_singleton 0).isSeparable
  have hrange : Set.range f₀ ⊆ closure (Set.range g) ∪ {0} := by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ B
    · exact Or.inl (by simp only [f₀, Set.indicator_of_mem hx]; exact hx)
    · exact Or.inr (by simp [f₀, hx])
  have hf₀_sm : StronglyMeasurable f₀ :=
    stronglyMeasurable_iff_measurable_separable.mpr ⟨hf₀_meas, hsep.mono hrange⟩
  refine ⟨f₀ ∘ Prod.fst, hf₀_sm.comp_measurable (comap_measurable Prod.fst), ?_⟩
  filter_upwards [hg_eq] with o ho
  have hmem : o.1 ∈ B := by
    change f o.1 ∈ closure (Set.range g)
    rw [ho]
    exact subset_closure (Set.mem_range_self o)
  simp [f₀, hmem]

private theorem memLp_regGrad_part {P₀ : Measure (E × Bool × ℝ)}
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀) :
    MemLp (fun o : E × Bool × ℝ ↦
      (1 - MeasureTheory.trtInd o / π₀ o.1) • (gradient μ₁) o.1) 2 P₀ := by
  have hc_meas : Measurable (fun o : E × Bool × ℝ ↦ 1 - MeasureTheory.trtInd o / π₀ o.1) :=
    measurable_const.sub (measurable_trtInd_obs.div (h.measurable_propensity.comp measurable_fst))
  refine MemLp.of_le_mul (c := 1 + η⁻¹) hgradμ
    (hc_meas.aestronglyMeasurable.smul hgradμ.aestronglyMeasurable) ?_
  filter_upwards [h.ae_overlap] with o ho
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_sub_le (1 : ℝ) (MeasureTheory.trtInd o / π₀ o.1)).trans ?_
  rw [norm_one]
  refine add_le_add le_rfl ?_
  rw [norm_div, Real.norm_eq_abs (MeasureTheory.trtInd o),
    abs_of_nonneg (MeasureTheory.trtInd_nonneg o), Real.norm_eq_abs (π₀ o.1),
    abs_of_pos (h.overlap_pos.trans_le ho), ← one_div]
  exact div_le_div₀ zero_le_one (MeasureTheory.trtInd_le_one o) h.overlap_pos ho

private theorem memLp_propGrad_part {P₀ : Measure (E × Bool × ℝ)}
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    MemLp (fun o : E × Bool × ℝ ↦
      (MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) / π₀ o.1 ^ 2) • (gradient π₀) o.1) 2 P₀ := by
  have hrew : (fun o : E × Bool × ℝ ↦
      (MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) / π₀ o.1 ^ 2) • (gradient π₀) o.1) =
      fun o ↦ (π₀ o.1 ^ 2)⁻¹ •
        (MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1) := by
    ext o; simp only [smul_smul]; congr 1; ring
  rw [hrew]
  have hc_meas : Measurable (fun o : E × Bool × ℝ ↦ (π₀ o.1 ^ 2)⁻¹) :=
    ((h.measurable_propensity.pow_const 2).inv).comp measurable_fst
  refine MemLp.of_le_mul (c := (η ^ 2)⁻¹) hgradπ
    (hc_meas.aestronglyMeasurable.smul hgradπ.aestronglyMeasurable) ?_
  filter_upwards [h.ae_overlap] with o ho
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hsq_pos : 0 < η ^ 2 := sq_pos_of_pos h.overlap_pos
  have hsq_le : η ^ 2 ≤ π₀ o.1 ^ 2 := pow_le_pow_left₀ h.overlap_pos.le ho 2
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hsq_pos.trans_le hsq_le))]
  exact inv_anti₀ hsq_pos hsq_le

/-- Square-integrability of `obsSpatialGrad (causalEIF P₀ π₀ μ₁)` in
`Lp (WithLp 2 (E × ℝ)) 2 P₀`. -/
theorem memLp_obsSpatialGrad_causalEIF {P₀ : Measure (E × Bool × ℝ)} [IsFiniteMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    MemLp (obsSpatialGrad (causalEIF P₀ π₀ μ₁)) 2 P₀ := by
  rw [MeasureTheory.memLp_prodLp_iff]
  have hf_ae : (fun o ↦ (1 - MeasureTheory.trtInd o / π₀ o.1) • (gradient μ₁) o.1 -
      (MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) / π₀ o.1 ^ 2) • (gradient π₀) o.1) =ᵐ[P₀]
      fun o ↦ (obsSpatialGrad (causalEIF P₀ π₀ μ₁) o).fst := by
    filter_upwards [hdiff, h.ae_propensity_ne_zero] with o ⟨hμ_d, hπ_d⟩ hne
    exact (obsSpatialGrad_causalEIF_fst P₀ hμ_d hπ_d hne).symm
  have hs_lp : MemLp (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o / π₀ o.1) 2 P₀ := by
    refine MemLp.of_bound
      (measurable_trtInd_obs.div (h.measurable_propensity.comp measurable_fst)).aestronglyMeasurable
      η⁻¹ ?_
    filter_upwards [h.ae_overlap] with o ho
    rw [norm_div, Real.norm_eq_abs (MeasureTheory.trtInd o),
      abs_of_nonneg (MeasureTheory.trtInd_nonneg o), Real.norm_eq_abs (π₀ o.1),
      abs_of_pos (h.overlap_pos.trans_le ho), ← one_div]
    exact div_le_div₀ zero_le_one (MeasureTheory.trtInd_le_one o) h.overlap_pos ho
  have hs_ae : (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o / π₀ o.1) =ᵐ[P₀]
      fun o ↦ (obsSpatialGrad (causalEIF P₀ π₀ μ₁) o).snd := by
    filter_upwards [hdiff, h.ae_propensity_ne_zero] with o ⟨hμ_d, hπ_d⟩ hne
    exact (obsSpatialGrad_causalEIF_snd P₀ hμ_d hπ_d hne).symm
  exact ⟨((memLp_regGrad_part h hgradμ).sub (memLp_propGrad_part h hgradπ)).ae_eq hf_ae,
    hs_lp.ae_eq hs_ae⟩

/-- $L^2(P_0)$ equivalence class of the continuous-coordinate spatial gradient
$\nabla \psi \in L^2(P_0; E \times_2 \mathbb{R})$. -/
noncomputable def causalEIFGradLp {P₀ : Measure (E × Bool × ℝ)} [IsFiniteMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    Lp (WithLp 2 (E × ℝ)) 2 P₀ :=
  (memLp_obsSpatialGrad_causalEIF h hdiff hgradμ hgradπ).toLp (obsSpatialGrad (causalEIF P₀ π₀ μ₁))

/-- Definitional equality for `causalEIFGradLp`. -/
theorem causalEIFGradLp_def {P₀ : Measure (E × Bool × ℝ)} [IsFiniteMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    causalEIFGradLp h hdiff hgradμ hgradπ =
      (memLp_obsSpatialGrad_causalEIF h hdiff hgradμ hgradπ).toLp
        (obsSpatialGrad (causalEIF P₀ π₀ μ₁)) := rfl

/-- Almost-everywhere evaluation of `causalEIFGradLp` as `obsSpatialGrad (causalEIF P₀ π₀ μ₁)`. -/
theorem coeFn_causalEIFGradLp {P₀ : Measure (E × Bool × ℝ)} [IsFiniteMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    (causalEIFGradLp h hdiff hgradμ hgradπ : E × Bool × ℝ → WithLp 2 (E × ℝ)) =ᵐ[P₀]
      obsSpatialGrad (causalEIF P₀ π₀ μ₁) :=
  (memLp_obsSpatialGrad_causalEIF h hdiff hgradμ hgradπ).coeFn_toLp

/-- Almost-everywhere covariate component of `causalEIFGradLp`. -/
theorem coeFn_causalEIFGradLp_fst {P₀ : Measure (E × Bool × ℝ)} [IsFiniteMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    (fun o ↦ (WithLp.ofLp (causalEIFGradLp h hdiff hgradμ hgradπ o)).1) =ᵐ[P₀]
      fun o ↦ (1 - MeasureTheory.trtInd o / π₀ o.1) • (gradient μ₁) o.1 -
        (MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) / π₀ o.1 ^ 2) • (gradient π₀) o.1 := by
  filter_upwards [coeFn_causalEIFGradLp h hdiff hgradμ hgradπ, hdiff, h.ae_propensity_ne_zero]
    with o hcoe ⟨hμ_d, hπ_d⟩ hne
  rw [hcoe, obsSpatialGrad_causalEIF_fst P₀ hμ_d hπ_d hne]

/-- Almost-everywhere outcome component of `causalEIFGradLp`. -/
theorem coeFn_causalEIFGradLp_snd {P₀ : Measure (E × Bool × ℝ)} [IsFiniteMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    (fun o ↦ (WithLp.ofLp (causalEIFGradLp h hdiff hgradμ hgradπ o)).2) =ᵐ[P₀]
      fun o ↦ MeasureTheory.trtInd o / π₀ o.1 := by
  filter_upwards [coeFn_causalEIFGradLp h hdiff hgradμ hgradπ, hdiff, h.ae_propensity_ne_zero]
    with o hcoe ⟨hμ_d, hπ_d⟩ hne
  rw [hcoe, obsSpatialGrad_causalEIF_snd P₀ hμ_d hπ_d hne]

/-- Integrability of the regression-slope term $(1/\pi_0(X) - 1)\|\nabla\mu_1(X)\|^2$. -/
theorem integrable_regression_slope_term {P₀ : Measure (E × Bool × ℝ)}
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀) :
    Integrable (fun o : E × Bool × ℝ ↦ (1 / π₀ o.1 - 1) * ‖(gradient μ₁) o.1‖ ^ 2) P₀ := by
  refine hgradμ.norm.integrable_sq.bdd_mul (c := η⁻¹ + 1)
    ((measurable_const.div h.measurable_propensity).sub_const 1 |>.comp
      measurable_fst).aestronglyMeasurable ?_
  filter_upwards [h.ae_overlap] with o ho
  refine (norm_sub_le (1 / π₀ o.1) (1 : ℝ)).trans ?_
  rw [norm_one, one_div, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (h.overlap_pos.trans_le ho))]
  exact add_le_add (inv_anti₀ h.overlap_pos ho) le_rfl

private theorem condExp_propGrad_norm_sq_ae_eq [BorelSpace E]
    {P₀ : Measure (E × Bool × ℝ)} {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    P₀[fun o ↦ ‖(MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) / π₀ o.1 ^ 2) • (gradient π₀) o.1‖ ^ 2 |
      MeasureTheory.covarSigma E] =ᵐ[P₀]
        fun o ↦ σ₁Sq o.1 * ‖(gradient π₀) o.1‖ ^ 2 / π₀ o.1 ^ 3 := by
  let u₂ : E × Bool × ℝ → E :=
    fun o ↦ (MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) / π₀ o.1 ^ 2) • (gradient π₀) o.1
  let w : E × Bool × ℝ → ℝ := fun o ↦ (π₀ o.1 ^ 4)⁻¹ * ‖(gradient π₀) o.1‖ ^ 2
  let r : E × Bool × ℝ → ℝ := fun o ↦ MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) ^ 2
  have hu₂_int : Integrable (fun o ↦ ‖u₂ o‖ ^ 2) P₀ :=
    (memLp_propGrad_part h hgradπ).norm.integrable_sq
  have hw_sm : StronglyMeasurable[MeasureTheory.covarSigma E] w :=
    ((((h.measurable_propensity.pow_const 4).inv).mul
      ((TauCeti.measurable_gradient π₀).norm.pow_const 2)).comp
        (comap_measurable Prod.fst)).stronglyMeasurable
  have hr_int : Integrable r P₀ :=
    bdd_mul_trtInd ((h.memLp_outcome.sub h.memLp_regression).integrable_sq)
  have hfun_eq : (fun o ↦ ‖u₂ o‖ ^ 2) = w * r := by
    ext o
    have htrt_sq : MeasureTheory.trtInd o ^ 2 = MeasureTheory.trtInd o := by
      rw [sq, MeasureTheory.trtInd_mul_self]
    calc ‖u₂ o‖ ^ 2
        = (MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) / π₀ o.1 ^ 2) ^ 2 *
            ‖(gradient π₀) o.1‖ ^ 2 := by
            simp only [u₂, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      _ = ((π₀ o.1 ^ 4)⁻¹ * ‖(gradient π₀) o.1‖ ^ 2) *
            (MeasureTheory.trtInd o ^ 2 * (o.2.2 - μ₁ o.1) ^ 2) := by ring
      _ = (w * r) o := by rw [htrt_sq]; rfl
  have hwr_int : Integrable (w * r) P₀ := hfun_eq ▸ hu₂_int
  rw [hfun_eq]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hw_sm hwr_int hr_int,
    h.condExp_trtSqResid, h.ae_propensity_ne_zero] with o h₁ h₂ hne
  change P₀[w * r | MeasureTheory.covarSigma E] o =
    w o * P₀[r | MeasureTheory.covarSigma E] o at h₁
  rw [h₁, h₂]
  simp only [w]
  field_simp [hne]

/-- Integrability of the propensity-slope term $\sigma_1^2(X)\|\nabla\pi_0(X)\|^2 / \pi_0(X)^3$. -/
theorem integrable_propensity_slope_term [BorelSpace E] {P₀ : Measure (E × Bool × ℝ)}
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    Integrable (fun o : E × Bool × ℝ ↦ σ₁Sq o.1 * ‖(gradient π₀) o.1‖ ^ 2 / π₀ o.1 ^ 3) P₀ :=
  integrable_condExp.congr (condExp_propGrad_norm_sq_ae_eq h hgradπ)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Integrability of the outcome-coordinate inverse-overlap term $1 / \pi_0(X)$. -/
theorem integrable_outcome_coord_term {P₀ : Measure (E × Bool × ℝ)} [IsFiniteMeasure P₀]
    {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η) :
    Integrable (fun o : E × Bool × ℝ ↦ 1 / π₀ o.1) P₀ :=
  h.integrable_inv_propensity

private theorem integral_inner_regGrad_propGrad_eq_zero [BorelSpace E] {P₀ : Measure (E × Bool × ℝ)}
    [IsFiniteMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ} (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    ∫ o, ⟪(1 - MeasureTheory.trtInd o / π₀ o.1) • (gradient μ₁) o.1,
      (MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) / π₀ o.1 ^ 2) • (gradient π₀) o.1⟫_ℝ ∂P₀ = 0 := by
  let u₁ : E × Bool × ℝ → E := fun o ↦ (1 - MeasureTheory.trtInd o / π₀ o.1) • (gradient μ₁) o.1
  let u₂ : E × Bool × ℝ → E :=
    fun o ↦ (MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) / π₀ o.1 ^ 2) • (gradient π₀) o.1
  have hu₁_lp : MemLp u₁ 2 P₀ := memLp_regGrad_part h hgradμ
  have hu₂_lp : MemLp u₂ 2 P₀ := memLp_propGrad_part h hgradπ
  have hgradμ_cov : AEStronglyMeasurable[MeasureTheory.covarTrtSigma E]
      (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) P₀ :=
    (aestronglyMeasurable_covarSigma_of_measurable (TauCeti.measurable_gradient μ₁)
      hgradμ.aestronglyMeasurable).mono MeasureTheory.covarSigma_le_covarTrtSigma
  have hc_sm : StronglyMeasurable[MeasureTheory.covarTrtSigma E]
      (fun o : E × Bool × ℝ ↦ 1 - MeasureTheory.trtInd o / π₀ o.1) := by
    let projCT : E × Bool × ℝ → E × Bool := fun z ↦ (z.1, z.2.1)
    have hprojCT : @Measurable (E × Bool × ℝ) (E × Bool) (MeasureTheory.covarTrtSigma E)
        inferInstance projCT := comap_measurable projCT
    have htrt_m : Measurable[MeasureTheory.covarTrtSigma E] (MeasureTheory.trtInd (𝒲 := E)) := by
      change Measurable[MeasureTheory.covarTrtSigma E]
        (fun z : E × Bool × ℝ ↦ if (projCT z).2 = true then (1 : ℝ) else 0)
      exact Measurable.ite
        (((@measurable_snd E Bool _ _).comp hprojCT) (measurableSet_singleton true))
        measurable_const measurable_const
    have hπ_m : Measurable[MeasureTheory.covarTrtSigma E] (fun o : E × Bool × ℝ ↦ π₀ o.1) :=
      h.measurable_propensity.comp ((@measurable_fst E Bool _ _).comp hprojCT)
    exact (measurable_const.sub (htrt_m.div hπ_m)).stronglyMeasurable
  have hu₁_trt : AEStronglyMeasurable[MeasureTheory.covarTrtSigma E]
      (hu₁_lp.toLp u₁ : E × Bool × ℝ → E) P₀ :=
    (hc_sm.aestronglyMeasurable.smul hgradμ_cov).congr hu₁_lp.coeFn_toLp.symm
  have hu₂_ce_zero : (0 : E × Bool × ℝ → E) =ᵐ[P₀]
      P₀[u₂ | MeasureTheory.covarTrtSigma E] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq MeasureTheory.covarTrtSigma_le
      (hu₂_lp.integrable one_le_two) (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
      aestronglyMeasurable_zero
    simp only [Pi.zero_apply, integral_zero]
    symm
    refine ext_inner_left ℝ fun v ↦ ?_
    rw [inner_zero_right]
    have hcomm : innerSL ℝ v (∫ x in s, u₂ x ∂P₀) = ∫ x in s, innerSL ℝ v (u₂ x) ∂P₀ :=
      (ContinuousLinearMap.integral_comp_comm (innerSL ℝ v)
        (hu₂_lp.integrable one_le_two).integrableOn).symm
    change innerSL ℝ v (∫ x in s, u₂ x ∂P₀) = 0
    rw [hcomm]
    rcases hs with ⟨S, hS, rfl⟩
    let B₁ : Set E := (fun x : E ↦ (x, true)) ⁻¹' S
    have hs₁_cov : MeasurableSet[MeasureTheory.covarSigma E] (Prod.fst ⁻¹' B₁) :=
      ⟨B₁, (measurable_id.prodMk measurable_const) hS, rfl⟩
    let φ : E × Bool × ℝ → ℝ := fun o ↦ innerSL ℝ v (u₂ o)
    have hφ_int : Integrable φ P₀ := (innerSL ℝ v).integrable_comp (hu₂_lp.integrable one_le_two)
    have hind_eq : ((fun z : E × Bool × ℝ ↦ (z.1, z.2.1)) ⁻¹' S).indicator φ =
        (Prod.fst ⁻¹' B₁).indicator φ := by
      classical
      ext ⟨x, b, y⟩; cases b <;> simp [B₁, φ, u₂, Set.indicator_apply]
    let wv : E × Bool × ℝ → ℝ := fun o ↦ ⟪v, (gradient π₀) o.1⟫_ℝ * (π₀ o.1 ^ 2)⁻¹
    let r : E × Bool × ℝ → ℝ := fun o ↦ MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1)
    have hwv_sm : StronglyMeasurable[MeasureTheory.covarSigma E] wv :=
      (((((innerSL ℝ v).continuous.measurable.comp (TauCeti.measurable_gradient π₀)).mul
        ((h.measurable_propensity.pow_const 2).inv))).comp
          (comap_measurable Prod.fst)).stronglyMeasurable
    have hr_int : Integrable r P₀ :=
      bdd_mul_trtInd (h.integrable_outcome.sub h.integrable_regression)
    have hφ_eq : φ = wv * r := by
      ext o
      simp only [φ, wv, r, u₂, Pi.mul_apply, innerSL_apply_apply, real_inner_smul_right]
      ring
    have hce_φ : P₀[φ | MeasureTheory.covarSigma E] =ᵐ[P₀] 0 := by
      rw [hφ_eq]
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hwv_sm (hφ_eq ▸ hφ_int) hr_int,
        h.condExp_trtResid] with o h₁ h₂
      change P₀[wv * r | MeasureTheory.covarSigma E] o =
        wv o * P₀[r | MeasureTheory.covarSigma E] o at h₁
      rw [h₁, h₂, Pi.zero_apply, mul_zero]
    change ∫ o in (fun z : E × Bool × ℝ ↦ (z.1, z.2.1)) ⁻¹' S, φ o ∂P₀ = 0
    rw [← integral_indicator (MeasureTheory.covarTrtSigma_le _ ⟨S, hS, rfl⟩), hind_eq,
      integral_indicator (covarSigma_le_prod _ hs₁_cov),
      ← setIntegral_condExp covarSigma_le_prod hφ_int hs₁_cov,
      setIntegral_congr_ae (covarSigma_le_prod _ hs₁_cov) (hce_φ.mono fun _ hx _ ↦ hx)]
    simp
  have hcondL2_zero :
      (condExpL2 E ℝ MeasureTheory.covarTrtSigma_le (hu₂_lp.toLp u₂) : Lp E 2 P₀) = 0 := by
    rw [Lp.ext_iff]
    have h₁ : (condExpL2 E ℝ MeasureTheory.covarTrtSigma_le (hu₂_lp.toLp u₂) :
        E × Bool × ℝ → E) =ᵐ[P₀] P₀[u₂ | MeasureTheory.covarTrtSigma E] :=
      hu₂_lp.condExpL2_ae_eq_condExp MeasureTheory.covarTrtSigma_le
    exact h₁.trans (hu₂_ce_zero.symm.trans (Lp.coeFn_zero E 2 P₀).symm)
  have hinner_lp : ⟪hu₂_lp.toLp u₂, hu₁_lp.toLp u₁⟫_ℝ = 0 := by
    have heq :
        ⟪(condExpL2 E ℝ MeasureTheory.covarTrtSigma_le (hu₂_lp.toLp u₂) : Lp E 2 P₀),
          hu₁_lp.toLp u₁⟫_ℝ = ⟪hu₂_lp.toLp u₂, hu₁_lp.toLp u₁⟫_ℝ :=
      inner_condExpL2_eq_inner_fun MeasureTheory.covarTrtSigma_le
        (hu₂_lp.toLp u₂) (hu₁_lp.toLp u₁) hu₁_trt
    rw [← heq, hcondL2_zero, inner_zero_left]
  rw [L2.inner_def] at hinner_lp
  rw [← hinner_lp]
  refine integral_congr_ae ?_
  filter_upwards [hu₁_lp.coeFn_toLp, hu₂_lp.coeFn_toLp] with o h₁ h₂
  rw [h₁, h₂, real_inner_comm]

/-- **Covariate-block spatial gradient energy decomposition**: the $L^2(P_0)$ norm squared of
$\partial_x \psi$ decomposes into the regression-slope and propensity-slope energies. -/
theorem integral_norm_obsSpatialGrad_causalEIF_fst_sq [BorelSpace E] {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    ∫ o, ‖(WithLp.ofLp (obsSpatialGrad (causalEIF P₀ π₀ μ₁) o)).1‖ ^ 2 ∂P₀ =
      (∫ o, (1 / π₀ o.1 - 1) * ‖(gradient μ₁) o.1‖ ^ 2 ∂P₀) +
        (∫ o, σ₁Sq o.1 * ‖(gradient π₀) o.1‖ ^ 2 / π₀ o.1 ^ 3 ∂P₀) := by
  let u₁ : E × Bool × ℝ → E := fun o ↦ (1 - MeasureTheory.trtInd o / π₀ o.1) • (gradient μ₁) o.1
  let u₂ : E × Bool × ℝ → E :=
    fun o ↦ (MeasureTheory.trtInd o * (o.2.2 - μ₁ o.1) / π₀ o.1 ^ 2) • (gradient π₀) o.1
  have hu₁_lp : MemLp u₁ 2 P₀ := memLp_regGrad_part h hgradμ
  have hu₂_lp : MemLp u₂ 2 P₀ := memLp_propGrad_part h hgradπ
  have hf_ae : (fun o ↦ ‖(WithLp.ofLp (obsSpatialGrad (causalEIF P₀ π₀ μ₁) o)).1‖ ^ 2) =ᵐ[P₀]
      fun o ↦ (‖u₁ o‖ ^ 2 - 2 * ⟪u₁ o, u₂ o⟫_ℝ) + ‖u₂ o‖ ^ 2 := by
    filter_upwards [hdiff, h.ae_propensity_ne_zero] with o ⟨hμ_d, hπ_d⟩ hne
    rw [obsSpatialGrad_causalEIF_fst P₀ hμ_d hπ_d hne, norm_sub_sq_real]
  have hint_inner : Integrable (fun o ↦ ⟪u₁ o, u₂ o⟫_ℝ) P₀ := by
    have hlp := L2.integrable_inner (𝕜 := ℝ) (hu₁_lp.toLp u₁) (hu₂_lp.toLp u₂)
    refine hlp.congr ?_
    filter_upwards [hu₁_lp.coeFn_toLp, hu₂_lp.coeFn_toLp] with o h₁ h₂
    simp [h₁, h₂]
  have hu₁_sq_eq : ∫ o, ‖u₁ o‖ ^ 2 ∂P₀ = ∫ o, (1 / π₀ o.1 - 1) * ‖(gradient μ₁) o.1‖ ^ 2 ∂P₀ := by
    let w₁ : E × Bool × ℝ → ℝ := fun o ↦ ‖(gradient μ₁) o.1‖ ^ 2
    let q₁ : E × Bool × ℝ → ℝ := fun o ↦ (1 - MeasureTheory.trtInd o / π₀ o.1) ^ 2
    have hw₁_sm : StronglyMeasurable[MeasureTheory.covarSigma E] w₁ :=
      (((TauCeti.measurable_gradient μ₁).norm.pow_const 2).comp
        (comap_measurable Prod.fst)).stronglyMeasurable
    have hq₁_int : Integrable q₁ P₀ := by
      refine (integrable_const ((1 + η⁻¹) ^ 2)).mono'
        (((measurable_const.sub (measurable_trtInd_obs.div
          (h.measurable_propensity.comp measurable_fst))).pow_const 2)).aestronglyMeasurable ?_
      filter_upwards [h.ae_overlap] with o ho
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hbd : |1 - MeasureTheory.trtInd o / π₀ o.1| ≤ 1 + η⁻¹ := by
        refine (norm_sub_le (1 : ℝ) (MeasureTheory.trtInd o / π₀ o.1)).trans ?_
        rw [norm_one]
        refine add_le_add le_rfl ?_
        rw [norm_div, Real.norm_eq_abs (MeasureTheory.trtInd o),
          abs_of_nonneg (MeasureTheory.trtInd_nonneg o), Real.norm_eq_abs (π₀ o.1),
          abs_of_pos (h.overlap_pos.trans_le ho), ← one_div]
        exact div_le_div₀ zero_le_one (MeasureTheory.trtInd_le_one o) h.overlap_pos ho
      rw [show q₁ o = |1 - MeasureTheory.trtInd o / π₀ o.1| ^ 2 by simp only [q₁, sq_abs]]
      exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
    have hq₁_ce : P₀[q₁ | MeasureTheory.covarSigma E] =ᵐ[P₀]
        fun o ↦ 1 / π₀ o.1 - 1 := by
      let c₁ : E × Bool × ℝ → ℝ := fun o ↦ 2 * (π₀ o.1)⁻¹ - (π₀ o.1 ^ 2)⁻¹
      have hc₁_sm : StronglyMeasurable[MeasureTheory.covarSigma E] c₁ :=
        (((h.measurable_propensity.inv.const_mul 2).sub
          ((h.measurable_propensity.pow_const 2).inv)).comp
            (comap_measurable Prod.fst)).stronglyMeasurable
      have htrt_int : Integrable (MeasureTheory.trtInd (𝒲 := E)) P₀ := integrable_trtInd_obs P₀
      have hq₁_rew : q₁ = (fun _ ↦ (1 : ℝ)) - c₁ * MeasureTheory.trtInd := by
        ext o
        simp only [Pi.sub_apply, Pi.mul_apply, q₁, c₁]
        have htrt_sq : MeasureTheory.trtInd o ^ 2 = MeasureTheory.trtInd o := by
          rw [sq, MeasureTheory.trtInd_mul_self]
        calc (1 - MeasureTheory.trtInd o / π₀ o.1) ^ 2
            = 1 - 2 * (MeasureTheory.trtInd o / π₀ o.1) +
                MeasureTheory.trtInd o ^ 2 / π₀ o.1 ^ 2 := by ring
          _ = 1 - (2 * (π₀ o.1)⁻¹ - (π₀ o.1 ^ 2)⁻¹) * MeasureTheory.trtInd o := by
                rw [htrt_sq]; ring
      have hc₁A_int : Integrable (c₁ * MeasureTheory.trtInd) P₀ := by
        have hsub : c₁ * MeasureTheory.trtInd = (fun _ ↦ (1 : ℝ)) - q₁ := by
          rw [hq₁_rew]; ext o; simp
        rw [hsub]; exact (integrable_const 1).sub hq₁_int
      rw [hq₁_rew]
      filter_upwards [condExp_sub (integrable_const 1) hc₁A_int (MeasureTheory.covarSigma E),
        condExp_mul_of_stronglyMeasurable_left hc₁_sm hc₁A_int htrt_int,
        h.condExp_trtInd, h.ae_propensity_ne_zero] with o hsub hmul hπ_ce hne
      simp only [Pi.sub_apply] at hsub
      change P₀[c₁ * MeasureTheory.trtInd | MeasureTheory.covarSigma E] o =
        c₁ o * P₀[MeasureTheory.trtInd | MeasureTheory.covarSigma E] o at hmul
      rw [hsub, condExp_const covarSigma_le_prod (1 : ℝ), hmul, hπ_ce]
      simp only [c₁]
      field_simp [hne]
      ring
    have hu₁_rew : (fun o ↦ ‖u₁ o‖ ^ 2) = w₁ * q₁ := by
      ext o; simp only [u₁, w₁, q₁, Pi.mul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hw₁q₁_int : Integrable (w₁ * q₁) P₀ := hu₁_rew ▸ hu₁_lp.norm.integrable_sq
    have hce_w₁q₁ : P₀[w₁ * q₁ | MeasureTheory.covarSigma E] =ᵐ[P₀]
        fun o ↦ (1 / π₀ o.1 - 1) * ‖(gradient μ₁) o.1‖ ^ 2 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hw₁_sm hw₁q₁_int hq₁_int,
        hq₁_ce] with o h₁ h₂
      change P₀[w₁ * q₁ | MeasureTheory.covarSigma E] o =
        w₁ o * P₀[q₁ | MeasureTheory.covarSigma E] o at h₁
      rw [h₁, h₂]; simp only [w₁]; ring
    rw [hu₁_rew, ← integral_condExp covarSigma_le_prod, integral_congr_ae hce_w₁q₁]
  have hu₂_sq_eq : ∫ o, ‖u₂ o‖ ^ 2 ∂P₀ =
      ∫ o, σ₁Sq o.1 * ‖(gradient π₀) o.1‖ ^ 2 / π₀ o.1 ^ 3 ∂P₀ := by
    rw [← integral_condExp covarSigma_le_prod,
      integral_congr_ae (condExp_propGrad_norm_sq_ae_eq h hgradπ)]
  have hint_sub : Integrable (fun o ↦ ‖u₁ o‖ ^ 2 - 2 * ⟪u₁ o, u₂ o⟫_ℝ) P₀ :=
    hu₁_lp.norm.integrable_sq.sub (hint_inner.const_mul 2)
  have hadd := integral_add hint_sub hu₂_lp.norm.integrable_sq
  have hsub := integral_sub hu₁_lp.norm.integrable_sq (hint_inner.const_mul 2)
  rw [integral_congr_ae hf_ae]
  calc ∫ o, (‖u₁ o‖ ^ 2 - 2 * ⟪u₁ o, u₂ o⟫_ℝ) + ‖u₂ o‖ ^ 2 ∂P₀
      = (∫ o, ‖u₁ o‖ ^ 2 - 2 * ⟪u₁ o, u₂ o⟫_ℝ ∂P₀) + ∫ o, ‖u₂ o‖ ^ 2 ∂P₀ := hadd
    _ = ((∫ o, ‖u₁ o‖ ^ 2 ∂P₀) - ∫ o, 2 * ⟪u₁ o, u₂ o⟫_ℝ ∂P₀) + ∫ o, ‖u₂ o‖ ^ 2 ∂P₀ := by
          rw [hsub]
    _ = (∫ o, (1 / π₀ o.1 - 1) * ‖(gradient μ₁) o.1‖ ^ 2 ∂P₀) +
          (∫ o, σ₁Sq o.1 * ‖(gradient π₀) o.1‖ ^ 2 / π₀ o.1 ^ 3 ∂P₀) := by
          rw [integral_const_mul, integral_inner_regGrad_propGrad_eq_zero h hgradμ hgradπ,
            mul_zero, sub_zero, hu₁_sq_eq, hu₂_sq_eq]

/-- **Unrestricted spatial gradient energy decomposition of the causal EIF**:
$\mathbb{E}_{P_0}\|\nabla\psi\|^2$ equals the sum of the regression-slope, propensity-slope,
and outcome-coordinate inverse-overlap terms. -/
theorem integral_norm_obsSpatialGrad_causalEIF_sq [BorelSpace E] {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    ∫ o, ‖obsSpatialGrad (causalEIF P₀ π₀ μ₁) o‖ ^ 2 ∂P₀ =
      (∫ o, (1 / π₀ o.1 - 1) * ‖(gradient μ₁) o.1‖ ^ 2 ∂P₀) +
      (∫ o, σ₁Sq o.1 * ‖(gradient π₀) o.1‖ ^ 2 / π₀ o.1 ^ 3 ∂P₀) +
      (∫ o, 1 / π₀ o.1 ∂P₀) := by
  have hgrad_lp := memLp_obsSpatialGrad_causalEIF h hdiff hgradμ hgradπ
  have hf_int : Integrable
      (fun o ↦ ‖(WithLp.ofLp (obsSpatialGrad (causalEIF P₀ π₀ μ₁) o)).1‖ ^ 2) P₀ :=
    hgrad_lp.prodLp_fst.norm.integrable_sq
  have hs_int : Integrable
      (fun o ↦ ‖(WithLp.ofLp (obsSpatialGrad (causalEIF P₀ π₀ μ₁) o)).2‖ ^ 2) P₀ :=
    hgrad_lp.prodLp_snd.norm.integrable_sq
  have hs_eq : ∫ o, ‖(WithLp.ofLp (obsSpatialGrad (causalEIF P₀ π₀ μ₁) o)).2‖ ^ 2 ∂P₀ =
      ∫ o, 1 / π₀ o.1 ∂P₀ := by
    let w₃ : E × Bool × ℝ → ℝ := fun o ↦ (π₀ o.1 ^ 2)⁻¹
    have hw₃_sm : StronglyMeasurable[MeasureTheory.covarSigma E] w₃ :=
      (((h.measurable_propensity.pow_const 2).inv).comp
        (comap_measurable Prod.fst)).stronglyMeasurable
    have htrt_int : Integrable (MeasureTheory.trtInd (𝒲 := E)) P₀ := integrable_trtInd_obs P₀
    have hs_ae : (fun o ↦ ‖(WithLp.ofLp (obsSpatialGrad (causalEIF P₀ π₀ μ₁) o)).2‖ ^ 2) =ᵐ[P₀]
        w₃ * MeasureTheory.trtInd := by
      filter_upwards [hdiff, h.ae_propensity_ne_zero] with o ⟨hμ_d, hπ_d⟩ hne
      rw [obsSpatialGrad_causalEIF_snd P₀ hμ_d hπ_d hne, Real.norm_eq_abs, sq_abs]
      have htrt_sq : MeasureTheory.trtInd o ^ 2 = MeasureTheory.trtInd o := by
        rw [sq, MeasureTheory.trtInd_mul_self]
      change (MeasureTheory.trtInd o / π₀ o.1) ^ 2 = w₃ o * MeasureTheory.trtInd o
      rw [div_pow, htrt_sq]
      simp only [w₃, div_eq_mul_inv, mul_comm]
    have hw₃A_int : Integrable (w₃ * MeasureTheory.trtInd) P₀ := hs_int.congr hs_ae
    have hce₃ : P₀[w₃ * MeasureTheory.trtInd | MeasureTheory.covarSigma E] =ᵐ[P₀]
        fun o ↦ 1 / π₀ o.1 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hw₃_sm hw₃A_int htrt_int,
        h.condExp_trtInd, h.ae_propensity_ne_zero] with o h₁ h₂ hne
      change P₀[w₃ * MeasureTheory.trtInd | MeasureTheory.covarSigma E] o =
        w₃ o * P₀[MeasureTheory.trtInd | MeasureTheory.covarSigma E] o at h₁
      rw [h₁, h₂]
      simp only [w₃]
      field_simp [hne]
    rw [integral_congr_ae hs_ae, ← integral_condExp covarSigma_le_prod, integral_congr_ae hce₃]
  simp_rw [norm_obsSpatialGrad_sq]
  rw [integral_add hf_int hs_int,
    integral_norm_obsSpatialGrad_causalEIF_fst_sq h hdiff hgradμ hgradπ, hs_eq]

/-- $L^2(P_0)$ norm-squared form of the unrestricted gradient energy decomposition for
`causalEIFGradLp`. -/
theorem norm_causalEIFGradLp_sq [BorelSpace E] {P₀ : Measure (E × Bool × ℝ)}
    [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    ‖causalEIFGradLp h hdiff hgradμ hgradπ‖ ^ 2 =
      (∫ o, (1 / π₀ o.1 - 1) * ‖(gradient μ₁) o.1‖ ^ 2 ∂P₀) +
      (∫ o, σ₁Sq o.1 * ‖(gradient π₀) o.1‖ ^ 2 / π₀ o.1 ^ 3 ∂P₀) +
      (∫ o, 1 / π₀ o.1 ∂P₀) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def,
    ← integral_norm_obsSpatialGrad_causalEIF_sq h hdiff hgradμ hgradπ]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_causalEIFGradLp h hdiff hgradμ hgradπ] with o ho
  rw [ho, real_inner_self_eq_norm_sq]

/-- Covariate-marginal ($P_{0,X} = P_0 \circ \mathrm{fst}^{-1}$) form of the unrestricted
gradient energy decomposition. -/
theorem integral_norm_obsSpatialGrad_causalEIF_sq_map_fst [BorelSpace E]
    {P₀ : Measure (E × Bool × ℝ)} [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    ∫ o, ‖obsSpatialGrad (causalEIF P₀ π₀ μ₁) o‖ ^ 2 ∂P₀ =
      (∫ x, (1 / π₀ x - 1) * ‖(gradient μ₁) x‖ ^ 2 ∂(P₀.map Prod.fst)) +
      (∫ x, σ₁Sq x * ‖(gradient π₀) x‖ ^ 2 / π₀ x ^ 3 ∂(P₀.map Prod.fst)) +
      (∫ x, 1 / π₀ x ∂(P₀.map Prod.fst)) := by
  have hm₁ : Measurable (fun x : E ↦ (1 / π₀ x - 1) * ‖(gradient μ₁) x‖ ^ 2) :=
    ((measurable_const.div h.measurable_propensity).sub_const 1).mul
      ((TauCeti.measurable_gradient μ₁).norm.pow_const 2)
  have hm₂ : Measurable (fun x : E ↦ σ₁Sq x * ‖(gradient π₀) x‖ ^ 2 / π₀ x ^ 3) :=
    (h.measurable_condVar.mul ((TauCeti.measurable_gradient π₀).norm.pow_const 2)).div
      (h.measurable_propensity.pow_const 3)
  have hm₃ : Measurable (fun x : E ↦ 1 / π₀ x) := measurable_const.div h.measurable_propensity
  rw [integral_norm_obsSpatialGrad_causalEIF_sq h hdiff hgradμ hgradπ,
    integral_map measurable_fst.aemeasurable hm₁.aestronglyMeasurable,
    integral_map measurable_fst.aemeasurable hm₂.aestronglyMeasurable,
    integral_map measurable_fst.aemeasurable hm₃.aestronglyMeasurable]

end GradientEnergy

end SpatialGradient


end

end Papers.arxiv_2606_04276
