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

public import Papers.arxiv_2606_04276.KnownPropensity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Covariate-Shift Velocity Subspace and Non-Degenerate Smooth Observational Witness

This module complements `Papers/arxiv_2606_04276/KnownPropensity.lean` by formalizing:

1. **Covariate-shift velocity subspace** (`sec:causal` lines 74–81): `covariateShiftSubspace P₀`
   restricts velocities to $(v_x, 0)$ (holding outcomes fixed), `projCovariateCLM P₀` provides the
   continuous linear orthogonal projection onto it, `isClosed_covariateShiftSubspace` proves
   closedness, and `localSensitivity_covariateShiftSubspace_sq` computes
   $\mathsf{S}(\theta; \mathcal{T}_{\mathrm{cov}})^2 =
   \mathbb{E}_{P_0}[(1/\pi_0 - 1)\|\nabla\mu_1\|^2] +
   \mathbb{E}_{P_0}[\sigma_1^2 \|\nabla\pi_0\|^2 / \pi_0^3]$.
2. **Non-degenerate smooth observational witness**: `exists_smooth_observational_hahn_gap_pos`
   constructs an explicit smooth probability model on $\mathbb{R} \times \mathrm{Bool} \times
   \mathbb{R}$ with $X \sim \mathrm{Unif}(0, 1)$, nonconstant propensity $\pi_0(x) = \frac{1}{4} +
   \frac{1}{2} x$, linear regression $\mu_1(x) = x$, and unit conditional variance $\sigma_1^2 = 1$,
   jointly inhabiting `HasCausalNuisances` and proving strict positivity of the Hahn sensitivity
   gap $\mathsf{S}(\theta; \mathcal{T})^2 -
   \mathsf{S}(\theta; \mathcal{T}^{\mathrm{known}\text{-}\pi})^2 > 0$ alongside Hahn's
   efficiency variance invariance.

## Main declarations

- `Papers.arxiv_2606_04276.projCovariateVec`,
  `Papers.arxiv_2606_04276.covariateShiftSubspace`,
  `Papers.arxiv_2606_04276.projCovariateCLM`,
  `Papers.arxiv_2606_04276.isClosed_covariateShiftSubspace`,
  `Papers.arxiv_2606_04276.starProjection_covariateShiftSubspace`,
  `Papers.arxiv_2606_04276.localSensitivity_covariateShiftSubspace_sq`.
- `Papers.arxiv_2606_04276.exists_smooth_observational_hahn_gap_pos`.

## Source correspondence

Source: `causal.tex`.

- `\label{sec:causal}` (covariate-shift block): `covariateShiftSubspace`,
  `localSensitivity_covariateShiftSubspace_sq`.
- `\label{eq:hahn-gap}` (non-degenerate smooth observational witness):
  `exists_smooth_observational_hahn_gap_pos`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped ENNReal Gradient InnerProductSpace ProbabilityTheory Topology

namespace Papers.arxiv_2606_04276

section CovariateShiftSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- Pointwise projection of $(v_x, v_y)$ onto the covariate-only coordinate $(v_x, 0)$. -/
def projCovariateVec (z : WithLp 2 (E × ℝ)) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 ((WithLp.ofLp z).1, 0)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] in
@[simp]
theorem projCovariateVec_fst (z : WithLp 2 (E × ℝ)) :
    (projCovariateVec z).fst = z.fst := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] in
theorem projCovariateVec_ofLp_fst (z : WithLp 2 (E × ℝ)) :
    (WithLp.ofLp (projCovariateVec z)).1 = (WithLp.ofLp z).1 := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] in
@[simp]
theorem projCovariateVec_snd (z : WithLp 2 (E × ℝ)) :
    (projCovariateVec z).snd = 0 := rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] in
theorem projCovariateVec_ofLp_snd (z : WithLp 2 (E × ℝ)) :
    (WithLp.ofLp (projCovariateVec z)).2 = 0 := rfl

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] in
@[simp]
theorem projCovariateVec_add (z w : WithLp 2 (E × ℝ)) :
    projCovariateVec (z + w) = projCovariateVec z + projCovariateVec w := by
  apply WithLp.ofLp_injective
  ext <;> simp [projCovariateVec]

omit [CompleteSpace E] [MeasurableSpace E] in
@[simp]
theorem projCovariateVec_smul (c : ℝ) (z : WithLp 2 (E × ℝ)) :
    projCovariateVec (c • z) = c • projCovariateVec z := by
  apply WithLp.ofLp_injective
  ext <;> simp [projCovariateVec]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] in
theorem norm_projCovariateVec_le (z : WithLp 2 (E × ℝ)) : ‖projCovariateVec z‖ ≤ ‖z‖ := by
  have hsq : ‖projCovariateVec z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.ofLp (projCovariateVec z)).1‖ ^ 2 +
        ‖(WithLp.ofLp (projCovariateVec z)).2‖ ^ 2 ≤
      ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2
    rw [projCovariateVec_ofLp_fst, projCovariateVec_ofLp_snd, norm_zero,
      zero_pow two_ne_zero, add_zero]
    linarith [sq_nonneg ‖(WithLp.ofLp z).2‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Covariate-shift velocity subspace** $\mathcal{T}_{\mathrm{cov}}$ (`sec:causal` lines 74–81):
$L^2(P_0)$ velocity fields $v = (v_x, 0)$ perturbing the covariates alone while holding the
response fixed. -/
def covariateShiftSubspace (P₀ : Measure (E × Bool × ℝ)) :
    Submodule ℝ (Lp (WithLp 2 (E × ℝ)) 2 P₀) where
  carrier := {v | ∀ᵐ o ∂P₀, (WithLp.ofLp (v o)).2 = 0}
  add_mem' {u v} hu hv := by
    filter_upwards [hu, hv, Lp.coeFn_add u v] with o huo hvo hadd
    simp only [hadd, Pi.add_apply, WithLp.ofLp_add, Prod.snd_add, huo, hvo, add_zero]
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (WithLp 2 (E × ℝ)) 2 P₀] with o ho
    change (WithLp.ofLp ((0 : Lp (WithLp 2 (E × ℝ)) 2 P₀) o)).2 = 0
    rw [ho]
    simp
  smul_mem' c {v} hv := by
    filter_upwards [hv, Lp.coeFn_smul c v] with o hvo hsm
    change (WithLp.ofLp ((c • v : Lp (WithLp 2 (E × ℝ)) 2 P₀) o)).2 = 0
    rw [hsm, Pi.smul_apply, WithLp.ofLp_smul]
    change c • (WithLp.ofLp (v o)).2 = 0
    rw [hvo, smul_zero]

omit [CompleteSpace E] in
@[simp, grind =]
theorem mem_covariateShiftSubspace_iff {P₀ : Measure (E × Bool × ℝ)}
    {v : Lp (WithLp 2 (E × ℝ)) 2 P₀} :
    v ∈ covariateShiftSubspace P₀ ↔ ∀ᵐ o ∂P₀, (WithLp.ofLp (v o)).2 = 0 := Iff.rfl

/-- Orthogonal projection $P_{\mathrm{cov}} : L^2(P_0) \to L^2(P_0)$ onto
`covariateShiftSubspace P₀`. -/
def projCovariateCLM [BorelSpace E] [SecondCountableTopology E] (P₀ : Measure (E × Bool × ℝ)) :
    Lp (WithLp 2 (E × ℝ)) 2 P₀ →L[ℝ] Lp (WithLp 2 (E × ℝ)) 2 P₀ :=
  let T : Lp (WithLp 2 (E × ℝ)) 2 P₀ → Lp (WithLp 2 (E × ℝ)) 2 P₀ := fun v ↦
    have hmem : MemLp (fun o ↦ projCovariateVec (v o)) 2 P₀ := by
      refine (Lp.memLp v).of_le_mul (c := (1 : ℝ)) ?_ (Eventually.of_forall fun o ↦ ?_)
      · have hv_meas : Measurable (fun o ↦ WithLp.ofLp (v o)) :=
          (WithLp.measurable_ofLp 2 (E × ℝ)).comp (Lp.stronglyMeasurable v).measurable
        exact ((WithLp.measurable_toLp 2 (E × ℝ)).comp
          ((measurable_fst.comp hv_meas).prodMk measurable_const)).aestronglyMeasurable
      · simpa only [one_mul] using norm_projCovariateVec_le (v o)
    hmem.toLp (fun o ↦ projCovariateVec (v o))
  have hT_ae (v : Lp (WithLp 2 (E × ℝ)) 2 P₀) :
      (T v : E × Bool × ℝ → WithLp 2 (E × ℝ)) =ᵐ[P₀] fun o ↦ projCovariateVec (v o) :=
    MemLp.coeFn_toLp _
  let L : Lp (WithLp 2 (E × ℝ)) 2 P₀ →ₗ[ℝ] Lp (WithLp 2 (E × ℝ)) 2 P₀ :=
    { toFun := T
      map_add' := fun u v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [hT_ae (u + v), hT_ae u, hT_ae v, Lp.coeFn_add u v,
          Lp.coeFn_add (T u) (T v)] with o huv hu hv hadd1 hadd2
        rw [huv, hadd2, Pi.add_apply, hu, hv, hadd1, Pi.add_apply, projCovariateVec_add]
      map_smul' := fun c v ↦ by
        rw [Lp.ext_iff]
        filter_upwards [hT_ae (c • v), hT_ae v, Lp.coeFn_smul c v,
          Lp.coeFn_smul c (T v)] with o hcv hv hsm1 hsm2
        simp only [RingHom.id_apply]
        rw [hcv, hsm2, Pi.smul_apply, hv, hsm1, Pi.smul_apply, projCovariateVec_smul] }
  LinearMap.mkContinuous L 1 (fun v ↦ by
    rw [one_mul]
    have hnorm : eLpNorm (T v) 2 P₀ ≤ eLpNorm v 2 P₀ := by
      calc eLpNorm (T v) 2 P₀
          = eLpNorm (fun o ↦ projCovariateVec (v o)) 2 P₀ := eLpNorm_congr_ae (hT_ae v)
        _ ≤ eLpNorm (v : E × Bool × ℝ → WithLp 2 (E × ℝ)) 2 P₀ := by
            refine eLpNorm_mono_ae ?_ (Eventually.of_forall fun o ↦ norm_projCovariateVec_le (v o))
            have hv_meas : Measurable (fun o ↦ WithLp.ofLp (v o)) :=
              (WithLp.measurable_ofLp 2 (E × ℝ)).comp (Lp.stronglyMeasurable v).measurable
            exact ((WithLp.measurable_toLp 2 (E × ℝ)).comp
              ((measurable_fst.comp hv_meas).prodMk measurable_const)).aestronglyMeasurable
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) hnorm)

omit [CompleteSpace E] in
theorem coeFn_projCovariateCLM [BorelSpace E] [SecondCountableTopology E]
    (P₀ : Measure (E × Bool × ℝ))
    (v : Lp (WithLp 2 (E × ℝ)) 2 P₀) :
    (projCovariateCLM P₀ v : E × Bool × ℝ → WithLp 2 (E × ℝ)) =ᵐ[P₀]
      fun o ↦ projCovariateVec (v o) := by
  dsimp only [projCovariateCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

omit [CompleteSpace E] in
theorem projCovariateCLM_mem [BorelSpace E] [SecondCountableTopology E]
    (P₀ : Measure (E × Bool × ℝ)) (v : Lp (WithLp 2 (E × ℝ)) 2 P₀) :
    projCovariateCLM P₀ v ∈ covariateShiftSubspace P₀ := by
  rw [mem_covariateShiftSubspace_iff]
  filter_upwards [coeFn_projCovariateCLM P₀ v] with o ho
  rw [ho, projCovariateVec_ofLp_snd]

omit [CompleteSpace E] in
theorem projCovariateCLM_eq_self_iff [BorelSpace E] [SecondCountableTopology E]
    (P₀ : Measure (E × Bool × ℝ))
    (v : Lp (WithLp 2 (E × ℝ)) 2 P₀) :
    projCovariateCLM P₀ v = v ↔ v ∈ covariateShiftSubspace P₀ := by
  rw [mem_covariateShiftSubspace_iff, Lp.ext_iff]
  constructor
  · intro h
    filter_upwards [h, coeFn_projCovariateCLM P₀ v] with o ho1 ho2
    have h0 : projCovariateVec (v o) = v o := ho2.symm.trans ho1
    have h2 : (WithLp.ofLp (projCovariateVec (v o))).2 = (WithLp.ofLp (v o)).2 :=
      congrArg (fun u ↦ (WithLp.ofLp u).2) h0
    exact h2.symm
  · intro h
    filter_upwards [h, coeFn_projCovariateCLM P₀ v] with o ho hp
    refine hp.trans ?_
    apply WithLp.ofLp_injective
    ext
    · rfl
    · exact ho.symm

omit [CompleteSpace E] in
/-- Closedness of `covariateShiftSubspace P₀` in $L^2(P_0)$. -/
theorem isClosed_covariateShiftSubspace [BorelSpace E] [SecondCountableTopology E]
    (P₀ : Measure (E × Bool × ℝ)) :
    IsClosed (covariateShiftSubspace P₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀)) := by
  have heq : (covariateShiftSubspace P₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀)) =
      {v | projCovariateCLM P₀ v = v} := by
    ext v
    exact (projCovariateCLM_eq_self_iff P₀ v).symm
  rw [heq]
  exact isClosed_eq (projCovariateCLM P₀).continuous continuous_id

instance instCompleteSpaceCovariateShiftSubspace [BorelSpace E] [SecondCountableTopology E]
    (P₀ : Measure (E × Bool × ℝ)) :
    CompleteSpace (covariateShiftSubspace P₀) :=
  (isClosed_covariateShiftSubspace P₀).completeSpace_coe

theorem starProjection_covariateShiftSubspace [BorelSpace E] [SecondCountableTopology E]
    (P₀ : Measure (E × Bool × ℝ))
    (γ : Lp (WithLp 2 (E × ℝ)) 2 P₀) :
    (covariateShiftSubspace P₀).starProjection γ = projCovariateCLM P₀ γ := by
  refine (covariateShiftSubspace P₀).eq_starProjection_of_mem_orthogonal
    (projCovariateCLM_mem P₀ γ) ?_
  rw [Submodule.mem_orthogonal]
  intro w hw
  rw [L2.inner_def]
  have hae : (fun o ↦ inner ℝ (w o) ((γ - projCovariateCLM P₀ γ : Lp _ 2 P₀) o)) =ᵐ[P₀]
      fun _ ↦ 0 := by
    filter_upwards [hw, Lp.coeFn_sub γ (projCovariateCLM P₀ γ),
      coeFn_projCovariateCLM P₀ γ] with o hwo hsub hp
    rw [hsub, Pi.sub_apply, hp, real_inner_comm, WithLp.prod_inner_apply]
    change inner ℝ (WithLp.ofLp (γ o - projCovariateVec (γ o))).1 (WithLp.ofLp (w o)).1 +
        inner ℝ (WithLp.ofLp (γ o - projCovariateVec (γ o))).2 (WithLp.ofLp (w o)).2 = 0
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, projCovariateVec_ofLp_fst,
      projCovariateVec_ofLp_snd, sub_self, inner_zero_left, zero_add, hwo, inner_zero_right]
  rw [integral_congr_ae hae, integral_zero]

/-- **Covariate-shift sensitivity** (`sec:causal` lines 74–81): restricting perturbations to the
covariate block $\mathcal{T}_{\mathrm{cov}} = \{v = (v_x, 0)\}$ isolates the regression-slope and
propensity-slope gradient energies:
$$\mathsf{S}(\theta; \mathcal{T}_{\mathrm{cov}})^2 =
\mathbb{E}_{P_0}\!\bigl[(1/\pi_0 - 1)\|\nabla\mu_1\|^2\bigr] +
\mathbb{E}_{P_0}\!\bigl[\sigma_1^2 \|\nabla\pi_0\|^2 / \pi_0^3\bigr].$$ -/
theorem localSensitivity_covariateShiftSubspace_sq [BorelSpace E] [SecondCountableTopology E]
    {P₀ : Measure (E × Bool × ℝ)} [IsProbabilityMeasure P₀] {π₀ μ₁ σ₁Sq : E → ℝ} {η : ℝ}
    (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
    (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
    (hgradμ : MemLp (fun o : E × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
    (hgradπ : MemLp
      (fun o : E × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
      2 P₀) :
    localSensitivity (covariateShiftSubspace P₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
        (causalEIFGradLp h hdiff hgradμ hgradπ) ^ 2 =
      (∫ o, (1 / π₀ o.1 - 1) * ‖(gradient μ₁) o.1‖ ^ 2 ∂P₀) +
        (∫ o, σ₁Sq o.1 * ‖(gradient π₀) o.1‖ ^ 2 / π₀ o.1 ^ 3 ∂P₀) := by
  have hsens : localSensitivity (covariateShiftSubspace P₀ : Set (Lp (WithLp 2 (E × ℝ)) 2 P₀))
      (causalEIFGradLp h hdiff hgradμ hgradπ) =
      ‖projCovariateCLM P₀ (causalEIFGradLp h hdiff hgradμ hgradπ)‖ := by
    have h1 := localSensitivity_closedSubmodule_eq_norm_starProjection
      (covariateShiftSubspace P₀) (isClosed_covariateShiftSubspace P₀)
      (causalEIFGradLp h hdiff hgradμ hgradπ)
    dsimp only at h1
    exact h1.trans (congrArg norm (starProjection_covariateShiftSubspace P₀ _))
  rw [hsens, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun o ↦ inner ℝ ((projCovariateCLM P₀ (causalEIFGradLp h hdiff hgradμ hgradπ)) o)
      ((projCovariateCLM P₀ (causalEIFGradLp h hdiff hgradμ hgradπ)) o)) =ᵐ[P₀]
      fun o ↦ ‖(WithLp.ofLp (obsSpatialGrad (causalEIF P₀ π₀ μ₁) o)).1‖ ^ 2 := by
    filter_upwards [coeFn_projCovariateCLM P₀ (causalEIFGradLp h hdiff hgradμ hgradπ),
      coeFn_causalEIFGradLp h hdiff hgradμ hgradπ] with o hp hc
    rw [hp, real_inner_self_eq_norm_sq, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.ofLp (projCovariateVec (causalEIFGradLp h hdiff hgradμ hgradπ o))).1‖ ^ 2 +
        ‖(WithLp.ofLp (projCovariateVec (causalEIFGradLp h hdiff hgradμ hgradπ o))).2‖ ^ 2 =
      ‖(WithLp.ofLp (obsSpatialGrad (causalEIF P₀ π₀ μ₁) o)).1‖ ^ 2
    rw [projCovariateVec_ofLp_fst, projCovariateVec_ofLp_snd, norm_zero,
      zero_pow two_ne_zero, add_zero, hc]
  rw [integral_congr_ae hae]
  exact integral_norm_obsSpatialGrad_causalEIF_fst_sq h hdiff hgradμ hgradπ

end CovariateShiftSubspace

section ObservationalBenchmark

private def obsPi₀ : ℝ → ℝ := fun x ↦ 1 / 4 + 1 / 2 * x
private def obsMu₁ : ℝ → ℝ := fun x ↦ x
private def obsSigma₁Sq : ℝ → ℝ := fun _ ↦ 1
private def obsF₁ : ℝ → ℝ × Bool × ℝ := fun x ↦ (x, true, x + 1)
private def obsF₂ : ℝ → ℝ × Bool × ℝ := fun x ↦ (x, true, x - 1)
private def obsF₃ : ℝ → ℝ × Bool × ℝ := fun x ↦ (x, false, 0)

private lemma obsF₁_meas : Measurable obsF₁ := by unfold obsF₁; fun_prop
private lemma obsF₂_meas : Measurable obsF₂ := by unfold obsF₂; fun_prop
private lemma obsF₃_meas : Measurable obsF₃ := by unfold obsF₃; fun_prop

private def obsPref : Measure (ℝ × Bool × ℝ) :=
  unifIoo.map obsF₁ + unifIoo.map obsF₂ + unifIoo.map obsF₃

private def obsW : ℝ × Bool × ℝ → ℝ := fun o ↦
  if o.1 ∈ Set.Ioo (0 : ℝ) 1 then
    if o.2.1 then obsPi₀ o.1 / 2 else 1 - obsPi₀ o.1
  else 0

private lemma obsW_meas : Measurable obsW := by
  have hm1 : MeasurableSet {o : ℝ × Bool × ℝ | o.1 ∈ Set.Ioo (0 : ℝ) 1} :=
    measurable_fst measurableSet_Ioo
  have hm2 : MeasurableSet {o : ℝ × Bool × ℝ | o.2.1 = true} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
  have hπ_m : Measurable (fun o : ℝ × Bool × ℝ ↦ obsPi₀ o.1) := by
    change Measurable (fun o : ℝ × Bool × ℝ ↦ 1 / 4 + 1 / 2 * o.1)
    fun_prop
  unfold obsW
  exact Measurable.ite hm1
    (Measurable.ite hm2 (hπ_m.div_const 2) (measurable_const.sub hπ_m)) measurable_const

@[irreducible] private def obsP₀ : Measure (ℝ × Bool × ℝ) :=
  obsPref.withDensity (fun o ↦ ENNReal.ofReal (obsW o))

private lemma obsP₀_def : obsP₀ = obsPref.withDensity (fun o ↦ ENNReal.ofReal (obsW o)) := by
  with_unfolding_all rfl

private lemma obsW_nonneg (o : ℝ × Bool × ℝ) : 0 ≤ obsW o := by
  dsimp only [obsW, obsPi₀]
  split_ifs with h1 h2
  · linarith [h1.1]
  · linarith [h1.2]
  · exact le_rfl

private lemma obsW_le_one (o : ℝ × Bool × ℝ) : obsW o ≤ 1 := by
  dsimp only [obsW, obsPi₀]
  split_ifs with h1 h2
  · linarith [h1.2]
  · linarith [h1.1]
  · exact zero_le_one

private lemma hunif_ae_Ioo : ∀ᵐ x ∂unifIoo, x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [unifIoo_def, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun _ hx ↦ hx

private lemma obsP₀_ae_support : ∀ᵐ o ∂obsP₀, o.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ |o.2.2| ≤ 2 := by
  have hwE_meas : Measurable (fun o ↦ ENNReal.ofReal (obsW o)) := obsW_meas.ennreal_ofReal
  rw [obsP₀_def]
  refine (ae_withDensity_iff hwE_meas).mpr ?_
  let S : Set (ℝ × Bool × ℝ) := {o | o.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ |o.2.2| ≤ 2}
  have hS : MeasurableSet S :=
    (measurable_fst measurableSet_Ioo).inter
      (measurableSet_le (measurable_snd.comp measurable_snd).norm measurable_const)
  have hnull : ∀ {f : ℝ → ℝ × Bool × ℝ}, Measurable f →
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, f x ∈ S) → (unifIoo.map f) Sᶜ = 0 := by
    intro f hf hsub
    rw [Measure.map_apply hf hS.compl, unifIoo_def, Measure.restrict_apply (hf hS.compl)]
    convert measure_empty (μ := volume)
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hnot hx
    exact hnot (hsub x hx)
  have hn₁ : (unifIoo.map obsF₁) Sᶜ = 0 := hnull obsF₁_meas fun x hx ↦
    ⟨hx, abs_le.mpr ⟨by dsimp [obsF₁]; linarith [hx.1], by dsimp [obsF₁]; linarith [hx.2]⟩⟩
  have hn₂ : (unifIoo.map obsF₂) Sᶜ = 0 := hnull obsF₂_meas fun x hx ↦
    ⟨hx, abs_le.mpr ⟨by dsimp [obsF₂]; linarith [hx.1], by dsimp [obsF₂]; linarith [hx.2]⟩⟩
  have hn₃ : (unifIoo.map obsF₃) Sᶜ = 0 := hnull obsF₃_meas fun x hx ↦
    ⟨hx, by norm_num [obsF₃]⟩
  have hPref_ae : ∀ᵐ o ∂obsPref, o ∈ S := by
    rw [ae_iff]
    change obsPref Sᶜ = 0
    simp [obsPref, hn₁, hn₂, hn₃]
  exact hPref_ae.mono fun _ ho _ ↦ ho

private lemma obsP₀_integral_eq {g : ℝ × Bool × ℝ → ℝ} (B : ℝ) (hg : Measurable g)
    (hbd : ∀ o, o.1 ∈ Set.Ioo (0 : ℝ) 1 → |o.2.2| ≤ 2 → |g o| ≤ B) :
    Integrable g obsP₀ ∧
      ∫ o, g o ∂obsP₀ = ∫ x, ((obsPi₀ x / 2) * g (obsF₁ x) + (obsPi₀ x / 2) * g (obsF₂ x) +
        (1 - obsPi₀ x) * g (obsF₃ x)) ∂unifIoo := by
  let wE : ℝ × Bool × ℝ → ℝ≥0∞ := fun o ↦ ENNReal.ofReal (obsW o)
  have hwE_meas : Measurable wE := obsW_meas.ennreal_ofReal
  have hwE_lt_top : ∀ᵐ o ∂obsPref, wE o < ⊤ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hmap_wg : ∀ {f : ℝ → ℝ × Bool × ℝ}, Measurable f →
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, (f x).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ |(f x).2.2| ≤ 2) →
      Integrable (fun o ↦ obsW o * g o) (unifIoo.map f) ∧
        ∫ o, obsW o * g o ∂(unifIoo.map f) = ∫ x, obsW (f x) * g (f x) ∂unifIoo := by
    intro f hf hS_f
    have hwg_m : Measurable (fun o ↦ obsW o * g o) := obsW_meas.mul hg
    have hi : Integrable (fun x ↦ obsW (f x) * g (f x)) unifIoo := by
      refine Integrable.of_bound (hwg_m.comp hf).aestronglyMeasurable (max B 0) ?_
      filter_upwards [hunif_ae_Ioo] with x hx
      have hwx : |obsW (f x)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [obsW_nonneg (f x)], obsW_le_one (f x)⟩
      have hgx : |g (f x)| ≤ B := hbd (f x) (hS_f x hx).1 (hS_f x hx).2
      rw [Real.norm_eq_abs, abs_mul]
      calc |obsW (f x)| * |g (f x)| ≤ 1 * max B 0 :=
            mul_le_mul hwx (hgx.trans (le_max_left B 0)) (abs_nonneg _) zero_le_one
        _ = max B 0 := one_mul _
    exact ⟨(integrable_map_measure hwg_m.aestronglyMeasurable hf.aemeasurable).mpr hi,
      integral_map hf.aemeasurable hwg_m.aestronglyMeasurable⟩
  obtain ⟨hi1, he1⟩ := hmap_wg obsF₁_meas fun x hx ↦
    ⟨hx, abs_le.mpr ⟨by dsimp [obsF₁]; linarith [hx.1], by dsimp [obsF₁]; linarith [hx.2]⟩⟩
  obtain ⟨hi2, he2⟩ := hmap_wg obsF₂_meas fun x hx ↦
    ⟨hx, abs_le.mpr ⟨by dsimp [obsF₂]; linarith [hx.1], by dsimp [obsF₂]; linarith [hx.2]⟩⟩
  obtain ⟨hi3, he3⟩ := hmap_wg obsF₃_meas fun x hx ↦ ⟨hx, by norm_num [obsF₃]⟩
  have hint_ref : Integrable (fun o ↦ (wE o).toReal • g o) obsPref := by
    have heq_w : (fun o ↦ (wE o).toReal • g o) = fun o ↦ obsW o * g o := by
      ext o; rw [smul_eq_mul, ENNReal.toReal_ofReal (obsW_nonneg o)]
    rw [heq_w]
    exact (hi1.add_measure hi2).add_measure hi3
  rw [obsP₀_def]
  have hint_P₀ : Integrable g (obsPref.withDensity (fun o ↦ ENNReal.ofReal (obsW o))) :=
    (integrable_withDensity_iff_integrable_smul₀' hwE_meas.aemeasurable hwE_lt_top).mpr hint_ref
  refine ⟨hint_P₀, ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul₀ hwE_meas.aemeasurable hwE_lt_top]
  have heq_w : (fun o ↦ (wE o).toReal • g o) = fun o ↦ obsW o * g o := by
    ext o; rw [smul_eq_mul, ENNReal.toReal_ofReal (obsW_nonneg o)]
  rw [heq_w, obsPref, integral_add_measure (hi1.add_measure hi2) hi3,
    integral_add_measure hi1 hi2, he1, he2, he3]
  have hi1' : Integrable (fun x ↦ obsW (obsF₁ x) * g (obsF₁ x)) unifIoo :=
    (integrable_map_measure (obsW_meas.mul hg).aestronglyMeasurable
      obsF₁_meas.aemeasurable).mp hi1
  have hi2' : Integrable (fun x ↦ obsW (obsF₂ x) * g (obsF₂ x)) unifIoo :=
    (integrable_map_measure (obsW_meas.mul hg).aestronglyMeasurable
      obsF₂_meas.aemeasurable).mp hi2
  have hi3' : Integrable (fun x ↦ obsW (obsF₃ x) * g (obsF₃ x)) unifIoo :=
    (integrable_map_measure (obsW_meas.mul hg).aestronglyMeasurable
      obsF₃_meas.aemeasurable).mp hi3
  have hsum12 : (∫ x, obsW (obsF₁ x) * g (obsF₁ x) ∂unifIoo) +
      (∫ x, obsW (obsF₂ x) * g (obsF₂ x) ∂unifIoo) =
      ∫ x, obsW (obsF₁ x) * g (obsF₁ x) + obsW (obsF₂ x) * g (obsF₂ x) ∂unifIoo :=
    (integral_add hi1' hi2').symm
  have hsum123 : (∫ x, obsW (obsF₁ x) * g (obsF₁ x) + obsW (obsF₂ x) * g (obsF₂ x) ∂unifIoo) +
      (∫ x, obsW (obsF₃ x) * g (obsF₃ x) ∂unifIoo) =
      ∫ x, (obsW (obsF₁ x) * g (obsF₁ x) + obsW (obsF₂ x) * g (obsF₂ x)) +
        obsW (obsF₃ x) * g (obsF₃ x) ∂unifIoo :=
    (integral_add (hi1'.add hi2') hi3').symm
  change (∫ x, obsW (obsF₁ x) * g (obsF₁ x) ∂unifIoo) +
      (∫ x, obsW (obsF₂ x) * g (obsF₂ x) ∂unifIoo) +
      (∫ x, obsW (obsF₃ x) * g (obsF₃ x) ∂unifIoo) = _
  rw [hsum12, hsum123]
  refine integral_congr_ae ?_
  filter_upwards [hunif_ae_Ioo] with x hx
  simp only [obsW, obsF₁, obsF₂, obsF₃, hx, Bool.false_eq_true, ↓reduceIte]

private lemma obsP₀_isProbabilityMeasure : IsProbabilityMeasure obsP₀ := by
  refine ⟨?_⟩
  have h1 := (obsP₀_integral_eq (g := fun _ ↦ (1 : ℝ)) 1 measurable_const
    (fun _ _ _ ↦ by norm_num)).2
  have hint_one : ∫ x, ((obsPi₀ x / 2) * 1 + (obsPi₀ x / 2) * 1 + (1 - obsPi₀ x) * 1) ∂unifIoo =
      1 := by
    have heq1 : (fun x : ℝ ↦ (obsPi₀ x / 2) * 1 + (obsPi₀ x / 2) * 1 + (1 - obsPi₀ x) * 1) =
        fun _ ↦ 1 := by ext x; ring
    rw [heq1, integral_const, probReal_univ, one_smul]
  rw [integral_const, smul_eq_mul, mul_one] at h1
  have hP₀_real : obsP₀.real Set.univ = 1 := h1.trans hint_one
  rw [Measure.real, ENNReal.toReal_eq_one_iff] at hP₀_real
  exact hP₀_real

private lemma obsP₀_condExp_eq {g : ℝ × Bool × ℝ → ℝ} {q : ℝ → ℝ} (B : ℝ)
    (hg : Measurable g) (hq : Measurable q)
    (hbd_g : ∀ o, o.1 ∈ Set.Ioo (0 : ℝ) 1 → |o.2.2| ≤ 2 → |g o| ≤ B)
    (hrel : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |q x| ≤ B ∧
      (obsPi₀ x / 2) * g (obsF₁ x) + (obsPi₀ x / 2) * g (obsF₂ x) +
        (1 - obsPi₀ x) * g (obsF₃ x) = q x) :
    obsP₀[g | MeasureTheory.covarSigma ℝ] =ᵐ[obsP₀] fun o ↦ q o.1 := by
  have hprob : IsProbabilityMeasure obsP₀ := obsP₀_isProbabilityMeasure
  have hg_int : Integrable g obsP₀ := (obsP₀_integral_eq B hg hbd_g).1
  have hq_int : Integrable (fun o : ℝ × Bool × ℝ ↦ q o.1) obsP₀ :=
    (obsP₀_integral_eq B (hq.comp measurable_fst) fun o ho1 _ ↦ (hrel o.1 ho1).1).1
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq covarSigma_le_prod hg_int
    (fun _ _ _ ↦ hq_int.integrableOn) (fun s hs _ ↦ ?_)
    ((hq.comp (comap_measurable Prod.fst)).stronglyMeasurable).aestronglyMeasurable
  rcases hs with ⟨C, hC, rfl⟩
  have ht_meas : MeasurableSet (Prod.fst ⁻¹' C : Set (ℝ × Bool × ℝ)) := measurable_fst hC
  rw [← integral_indicator ht_meas, ← integral_indicator ht_meas]
  have h1 := (obsP₀_integral_eq (max B 0) ((hq.comp measurable_fst).indicator ht_meas)
    fun o ho1 _ ↦ by
      by_cases hoC : o ∈ Prod.fst ⁻¹' C
      · rw [Set.indicator_of_mem hoC]; exact (hrel o.1 ho1).1.trans (le_max_left B 0)
      · rw [Set.indicator_of_notMem hoC, abs_zero]; exact le_max_right B 0).2
  have h2 := (obsP₀_integral_eq (max B 0) (hg.indicator ht_meas) fun o ho1 ho2 ↦ by
      by_cases hoC : o ∈ Prod.fst ⁻¹' C
      · rw [Set.indicator_of_mem hoC]; exact (hbd_g o ho1 ho2).trans (le_max_left B 0)
      · rw [Set.indicator_of_notMem hoC, abs_zero]; exact le_max_right B 0).2
  have h1' : ∫ o, (Prod.fst ⁻¹' C).indicator (fun o : ℝ × Bool × ℝ ↦ q o.1) o ∂obsP₀ =
      ∫ x, (obsPi₀ x / 2) * (Prod.fst ⁻¹' C).indicator (q ∘ Prod.fst) (obsF₁ x) +
        (obsPi₀ x / 2) * (Prod.fst ⁻¹' C).indicator (q ∘ Prod.fst) (obsF₂ x) +
        (1 - obsPi₀ x) * (Prod.fst ⁻¹' C).indicator (q ∘ Prod.fst) (obsF₃ x) ∂unifIoo := h1
  rw [h1', h2]
  refine integral_congr_ae ?_
  filter_upwards [hunif_ae_Ioo] with x hx
  by_cases hxC : x ∈ C
  · have hf1 : obsF₁ x ∈ Prod.fst ⁻¹' C := hxC
    have hf2 : obsF₂ x ∈ Prod.fst ⁻¹' C := hxC
    have hf3 : obsF₃ x ∈ Prod.fst ⁻¹' C := hxC
    simp only [Set.indicator_of_mem hf1, Set.indicator_of_mem hf2, Set.indicator_of_mem hf3]
    have hr := (hrel x hx).2
    change (obsPi₀ x / 2) * q (obsF₁ x).1 + (obsPi₀ x / 2) * q (obsF₂ x).1 +
        (1 - obsPi₀ x) * q (obsF₃ x).1 = _
    dsimp only [obsF₁, obsF₂, obsF₃] at hr ⊢
    calc (obsPi₀ x / 2) * q x + (obsPi₀ x / 2) * q x + (1 - obsPi₀ x) * q x
        = q x := by ring
      _ = (obsPi₀ x / 2) * g (x, true, x + 1) + (obsPi₀ x / 2) * g (x, true, x - 1) +
            (1 - obsPi₀ x) * g (x, false, 0) := hr.symm
  · have hf1 : obsF₁ x ∉ Prod.fst ⁻¹' C := hxC
    have hf2 : obsF₂ x ∉ Prod.fst ⁻¹' C := hxC
    have hf3 : obsF₃ x ∉ Prod.fst ⁻¹' C := hxC
    simp only [Set.indicator_of_notMem hf1, Set.indicator_of_notMem hf2,
      Set.indicator_of_notMem hf3, mul_zero, add_zero]

private lemma obs_hahn_gap_pos_of_nuisances (P₀ : Measure (ℝ × Bool × ℝ)) [IsProbabilityMeasure P₀]
    (hsupp : ∀ᵐ o ∂P₀, o.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ |o.2.2| ≤ 2)
    (hceA : P₀[MeasureTheory.trtInd | MeasureTheory.covarSigma ℝ] =ᵐ[P₀] fun o ↦ obsPi₀ o.1)
    (hceAY : P₀[fun o ↦ MeasureTheory.trtInd o * o.2.2 | MeasureTheory.covarSigma ℝ] =ᵐ[P₀]
      fun o ↦ obsPi₀ o.1 * obsMu₁ o.1)
    (hceAR2 : P₀[fun o ↦ MeasureTheory.trtInd o * (o.2.2 - obsMu₁ o.1) ^ 2 |
      MeasureTheory.covarSigma ℝ] =ᵐ[P₀] fun o ↦ obsPi₀ o.1 * obsSigma₁Sq o.1) :
    ∃ (h : HasCausalNuisances P₀ obsPi₀ obsMu₁ obsSigma₁Sq (1 / 4))
      (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ obsMu₁ o.1 ∧ DifferentiableAt ℝ obsPi₀ o.1)
      (hgradμ : MemLp (fun o : ℝ × Bool × ℝ ↦ (gradient obsMu₁) o.1) 2 P₀)
      (hgradπ : MemLp
        (fun o : ℝ × Bool × ℝ ↦
          MeasureTheory.trtInd o • (o.2.2 - obsMu₁ o.1) • (gradient obsPi₀) o.1) 2 P₀),
      0 < localSensitivity (Set.univ : Set (Lp (WithLp 2 (ℝ × ℝ)) 2 P₀))
            (causalEIFGradLp h hdiff hgradμ hgradπ) ^ 2 -
          localSensitivity (knownPropensitySubspace P₀ obsPi₀ :
              Set (Lp (WithLp 2 (ℝ × ℝ)) 2 P₀))
            (causalEIFGradLp h hdiff hgradμ hgradπ) ^ 2 ∧
      (knownPropensityScoreSubspace P₀).starProjection (causalEIFLp h) = causalEIFLp h := by
  have hY_lp : MemLp (fun o : ℝ × Bool × ℝ ↦ o.2.2) 2 P₀ :=
    MemLp.of_bound (measurable_snd.comp measurable_snd).aestronglyMeasurable 2
      (hsupp.mono fun _ ho ↦ by rw [Real.norm_eq_abs]; exact ho.2)
  have hμ_lp : MemLp (fun o : ℝ × Bool × ℝ ↦ obsMu₁ o.1) 2 P₀ :=
    MemLp.of_bound measurable_fst.aestronglyMeasurable 1
      (hsupp.mono fun _ ho ↦ by
        rw [Real.norm_eq_abs]
        dsimp only [obsMu₁]
        exact abs_le.mpr ⟨by linarith [ho.1.1], by linarith [ho.1.2]⟩)
  have hpi_meas : Measurable obsPi₀ := by unfold obsPi₀; fun_prop
  have hnuis : HasCausalNuisances P₀ obsPi₀ obsMu₁ obsSigma₁Sq (1 / 4) :=
    ⟨hpi_meas, measurable_id, measurable_const, by norm_num,
      hsupp.mono fun o ho ↦ by dsimp [obsPi₀]; linarith [ho.1.1], hY_lp, hμ_lp,
      integrable_const 1, hceA, hceAY, hceAR2⟩
  have hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ obsMu₁ o.1 ∧ DifferentiableAt ℝ obsPi₀ o.1 :=
    Eventually.of_forall fun o ↦ ⟨differentiableAt_id, by unfold obsPi₀; fun_prop⟩
  have hgradμ : MemLp (fun o : ℝ × Bool × ℝ ↦ (gradient obsMu₁) o.1) 2 P₀ := by
    have hg1 : ∀ x : ℝ, (gradient obsMu₁) x = 1 := fun x ↦ by
      rw [gradient_eq_deriv']
      exact (hasDerivAt_id x).deriv
    simp_rw [hg1]
    exact memLp_const 1
  have hgp_eq : ∀ x : ℝ, (gradient obsPi₀) x = 1 / 2 := fun x ↦ by
    have hd : HasDerivAt obsPi₀ (1 / 2) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t) (1 / 2) x := by
        simpa only [mul_one] using (hasDerivAt_id' x).const_mul (1 / 2 : ℝ)
      have h2 := (hasDerivAt_const x (1 / 4 : ℝ)).add h1
      rw [zero_add] at h2
      exact h2
    rw [gradient_eq_deriv', hd.deriv]
  have hgradπ : MemLp (fun o : ℝ × Bool × ℝ ↦
      MeasureTheory.trtInd o • (o.2.2 - obsMu₁ o.1) • (gradient obsPi₀) o.1) 2 P₀ := by
    have hm_gp : Measurable (fun o : ℝ × Bool × ℝ ↦ (gradient obsPi₀) o.1) := by
      simp_rw [hgp_eq]
      exact measurable_const
    refine MemLp.of_bound
      ((measurable_trtInd_obs.smul
        (((measurable_snd.comp measurable_snd).sub measurable_fst).smul
          hm_gp)).aestronglyMeasurable)
      2 ?_
    filter_upwards [hsupp] with o ho
    rw [hgp_eq o.1, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (MeasureTheory.trtInd_nonneg o), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsub : |o.2.2 - obsMu₁ o.1| ≤ 3 := by
      dsimp only [obsMu₁]
      have ho1_abs : |o.1| ≤ 1 := abs_le.mpr ⟨by linarith [ho.1.1], by linarith [ho.1.2]⟩
      calc |o.2.2 - o.1| ≤ |o.2.2| + |o.1| := abs_sub o.2.2 o.1
        _ ≤ 2 + 1 := add_le_add ho.2 ho1_abs
        _ = 3 := by norm_num
    have h1 := MeasureTheory.trtInd_le_one o
    nlinarith [MeasureTheory.trtInd_nonneg o, abs_nonneg (o.2.2 - obsMu₁ o.1)]
  refine ⟨hnuis, hdiff, hgradμ, hgradπ, ?_,
    starProjection_knownPropensityScoreSubspace_causalEIFLp hnuis⟩
  rw [inductiveBiasGap_knownPropensitySubspace_pos_iff hnuis hdiff hgradμ hgradπ
    isOpen_Ioo (hsupp.mono fun _ ho ↦ ho.1)
    (fun x hx ↦ by dsimp [obsPi₀]; linarith [hx.2])]
  intro hae
  have hgp_ne : ∀ᵐ o ∂P₀, ∇ obsPi₀ o.1 ≠ 0 := by
    refine Eventually.of_forall fun o ↦ ?_
    rw [hgp_eq o.1]
    norm_num
  have hcontra : ∀ᵐ o ∂P₀, False := by
    filter_upwards [hae, hgp_ne] with o ho hne
    have h1 := (ho hne).1
    dsimp [obsSigma₁Sq] at h1
    norm_num at h1
  have h0 : P₀ Set.univ = 0 := by
    rw [← ae_iff.mp hcontra]
    congr 1
    ext x
    simp
  rw [measure_univ] at h0
  exact one_ne_zero h0

/-- **Non-degenerate smooth observational witness**: on $X \sim \mathrm{Unif}(0, 1)$ with smooth
strictly increasing propensity $\pi_0(x) = \frac{1}{4} + \frac{1}{2} x$, linear regression
$\mu_1(x) = x$, and unit conditional variance $\sigma_1^2(x) = 1$, all hypotheses of
`localSensitivity_knownPropensitySubspace_sq`, `inductiveBiasGap_knownPropensitySubspace_pos_iff`,
and `localSensitivity_covariateShiftSubspace_sq` are jointly inhabited and the sensitivity gap
$\mathsf{S}(\theta; \mathcal{T})^2 - \mathsf{S}(\theta; \mathcal{T}^{\mathrm{known}\text{-}\pi})^2$
is strictly positive while Hahn's asymptotic efficiency variance invariance holds. -/
theorem exists_smooth_observational_hahn_gap_pos :
    ∃ (P₀ : Measure (ℝ × Bool × ℝ)) (_ : IsProbabilityMeasure P₀)
      (π₀ μ₁ σ₁Sq : ℝ → ℝ) (η : ℝ)
      (h : HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η)
      (hdiff : ∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1)
      (hgradμ : MemLp (fun o : ℝ × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀)
      (hgradπ : MemLp
        (fun o : ℝ × Bool × ℝ ↦ MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1)
        2 P₀),
      0 < localSensitivity (Set.univ : Set (Lp (WithLp 2 (ℝ × ℝ)) 2 P₀))
            (causalEIFGradLp h hdiff hgradμ hgradπ) ^ 2 -
          localSensitivity (knownPropensitySubspace P₀ π₀ : Set (Lp (WithLp 2 (ℝ × ℝ)) 2 P₀))
            (causalEIFGradLp h hdiff hgradμ hgradπ) ^ 2 ∧
      (knownPropensityScoreSubspace P₀).starProjection (causalEIFLp h) = causalEIFLp h := by
  have hprob : IsProbabilityMeasure obsP₀ := obsP₀_isProbabilityMeasure
  have hpi_meas : Measurable obsPi₀ := by unfold obsPi₀; fun_prop
  have hceA : obsP₀[MeasureTheory.trtInd | MeasureTheory.covarSigma ℝ] =ᵐ[obsP₀]
      fun o ↦ obsPi₀ o.1 :=
    obsP₀_condExp_eq 4 measurable_trtInd_obs hpi_meas
      (fun o _ _ ↦ by
        rw [abs_of_nonneg (MeasureTheory.trtInd_nonneg o)]
        linarith [MeasureTheory.trtInd_le_one o])
      (fun x hx ↦ ⟨by dsimp [obsPi₀]; rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2],
        by simp [obsF₁, obsF₂, obsF₃]⟩)
  have hceAY : obsP₀[fun o ↦ MeasureTheory.trtInd o * o.2.2 | MeasureTheory.covarSigma ℝ] =ᵐ[obsP₀]
      fun o ↦ obsPi₀ o.1 * obsMu₁ o.1 :=
    obsP₀_condExp_eq 4 (measurable_trtInd_obs.mul (measurable_snd.comp measurable_snd))
      (hpi_meas.mul measurable_id)
      (fun o _ ho2 ↦ by
        change |MeasureTheory.trtInd o * o.2.2| ≤ 4
        rw [abs_mul, abs_of_nonneg (MeasureTheory.trtInd_nonneg o)]
        calc MeasureTheory.trtInd o * |o.2.2| ≤ 1 * 2 :=
              mul_le_mul (MeasureTheory.trtInd_le_one o) ho2 (abs_nonneg _) zero_le_one
          _ ≤ 4 := by norm_num)
      (fun x hx ↦ ⟨by
        dsimp [obsPi₀, obsMu₁]
        rw [abs_mul, abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg hx.1.le]
        nlinarith [hx.1, hx.2],
        by simp [obsF₁, obsF₂, obsF₃]; ring⟩)
  have hceAR2 : obsP₀[fun o ↦ MeasureTheory.trtInd o * (o.2.2 - obsMu₁ o.1) ^ 2 |
      MeasureTheory.covarSigma ℝ] =ᵐ[obsP₀] fun o ↦ obsPi₀ o.1 * obsSigma₁Sq o.1 :=
    obsP₀_condExp_eq 10
      (measurable_trtInd_obs.mul
        (((measurable_snd.comp measurable_snd).sub measurable_fst).pow_const 2))
      (hpi_meas.mul measurable_const)
      (fun o ho1 ho2 ↦ by
        change |MeasureTheory.trtInd o * (o.2.2 - obsMu₁ o.1) ^ 2| ≤ 10
        rw [abs_mul, abs_of_nonneg (MeasureTheory.trtInd_nonneg o), abs_of_nonneg (sq_nonneg _)]
        have hsub : |o.2.2 - obsMu₁ o.1| ≤ 3 := by
          dsimp [obsMu₁]
          have ho1_abs : |o.1| ≤ 1 := abs_le.mpr ⟨by linarith [ho1.1], by linarith [ho1.2]⟩
          calc |o.2.2 - o.1| ≤ |o.2.2| + |o.1| := abs_sub o.2.2 o.1
            _ ≤ 2 + 1 := add_le_add ho2 ho1_abs
            _ = 3 := by norm_num
        have hsq : (o.2.2 - obsMu₁ o.1) ^ 2 ≤ 9 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (o.2.2 - obsMu₁ o.1)]
        calc MeasureTheory.trtInd o * (o.2.2 - obsMu₁ o.1) ^ 2 ≤ 1 * 9 :=
              mul_le_mul (MeasureTheory.trtInd_le_one o) hsq (sq_nonneg _) zero_le_one
          _ ≤ 10 := by norm_num)
      (fun x hx ↦ ⟨by
        change |obsPi₀ x * obsSigma₁Sq x| ≤ 10
        dsimp [obsPi₀, obsSigma₁Sq]
        rw [mul_one, abs_of_nonneg (by linarith [hx.1])]
        linarith [hx.2],
        by
          change (obsPi₀ x / 2) * (MeasureTheory.trtInd (obsF₁ x) *
                ((obsF₁ x).2.2 - obsMu₁ (obsF₁ x).1) ^ 2) +
              (obsPi₀ x / 2) * (MeasureTheory.trtInd (obsF₂ x) *
                ((obsF₂ x).2.2 - obsMu₁ (obsF₂ x).1) ^ 2) +
              (1 - obsPi₀ x) * (MeasureTheory.trtInd (obsF₃ x) *
                ((obsF₃ x).2.2 - obsMu₁ (obsF₃ x).1) ^ 2) = obsPi₀ x * obsSigma₁Sq x
          simp [obsF₁, obsF₂, obsF₃, obsMu₁, obsSigma₁Sq]⟩)
  obtain ⟨h, hdiff, hgradμ, hgradπ, hgap, hproj⟩ :=
    obs_hahn_gap_pos_of_nuisances obsP₀ obsP₀_ae_support hceA hceAY hceAR2
  exact ⟨obsP₀, hprob, obsPi₀, obsMu₁, obsSigma₁Sq, 1 / 4, h, hdiff, hgradμ, hgradπ, hgap, hproj⟩

end ObservationalBenchmark

end Papers.arxiv_2606_04276
