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

public import PaperLib.MeasureTheory.OptimalTransport.LionsDerivative
public import PaperLib.Statistics.Semiparametric.CanonicalGradient.Basic
public import PaperLib.Statistics.Semiparametric.CanonicalGradient.EfficientScore
public import Papers.arxiv_2606_04276.InductiveBias

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.PotentialEnergy

/-!
# Wasserstein DRO First-Order Slope and Semiparametric Efficiency Rayleigh Bound

This module formalizes the two remaining subsections of Section 2 (`sensitivity.tex`) of
`arXiv:2606.04276` under standard Lean axioms:

1. **First-order Wasserstein DRO expansion**: we define the uniform coupling-displacement Taylor
   predicate `HasWassersteinTaylorAt` over `TauCeti.WassersteinSpace 2 E`, verify it for smooth
   linear functionals `∫ V dQ` with Lipschitz gradient
   (`hasWassersteinTaylorAt_integral_of_lipschitz_gradient`), and prove the first-order DRO radius
   slope identity `tendsto_wassersteinDRO_slope`.
2. **Semiparametric efficiency Rayleigh quotient**: we construct the concrete $L^2(P_0)$ stratified
   spatial gradient `stratumGradLp` and regular velocity embedding `velocityStratumLp`, establish
   the integration-by-parts Hilbert pairing `inner_stratumGradLp_eq_inner_transportScoreLp` and the
   linear score operator `transportScoreLinearMap` on `regularVelocitySubmodule`, prove the full
   three-part Rayleigh identity and Hájek–Le Cam variance bound
   `efficiencyRayleigh_transportScore_eq_norm_starProjection_sq` (together with
   `scoreRayleigh_eq_norm_starProjection_sq` and `efficiencyRayleigh_velocitySubmodule`), and build
   an oscillatory witness `exists_unit_variance_arbitrary_gradient_energy` demonstrating that an
   estimand can have fixed unit variance while its gradient energy grows without bound.

## Main declarations

- `Papers.arxiv_2606_04276.HasWassersteinTaylorAt`,
  `Papers.arxiv_2606_04276.hasWassersteinTaylorAt_integral_of_lipschitz_gradient`,
  `Papers.arxiv_2606_04276.tendsto_wassersteinDRO_slope`.
- `Papers.arxiv_2606_04276.scoreRayleigh_eq_norm_starProjection_sq`,
  `Papers.arxiv_2606_04276.stratumGradLp`,
  `Papers.arxiv_2606_04276.velocityStratumLp`,
  `Papers.arxiv_2606_04276.inner_stratumGradLp_velocityStratumLp`,
  `Papers.arxiv_2606_04276.inner_stratumGradLp_eq_inner_transportScoreLp`,
  `Papers.arxiv_2606_04276.regularVelocitySubmodule`,
  `Papers.arxiv_2606_04276.transportScoreLinearMap`,
  `Papers.arxiv_2606_04276.efficiencyRayleigh_transportScore_eq_norm_starProjection_sq`,
  `Papers.arxiv_2606_04276.efficiencyRayleigh_velocitySubmodule`,
  `Papers.arxiv_2606_04276.exists_unit_variance_arbitrary_gradient_energy`.

## Source correspondence

Source: `sensitivity.tex`.

- `\label{eq:dro-firstorder}`: `HasWassersteinTaylorAt`,
  `hasWassersteinTaylorAt_integral_of_lipschitz_gradient`, `tendsto_wassersteinDRO_slope`.
- `\label{eq:efficiency-bound}`: `scoreRayleigh_eq_norm_starProjection_sq`,
  `stratumGradLp`, `velocityStratumLp`, `inner_stratumGradLp_velocityStratumLp`,
  `inner_stratumGradLp_eq_inner_transportScoreLp`, `regularVelocitySubmodule`,
  `transportScoreLinearMap`, `efficiencyRayleigh_transportScore_eq_norm_starProjection_sq`,
  `efficiencyRayleigh_velocitySubmodule`, `exists_unit_variance_arbitrary_gradient_energy`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_04276

section WassersteinDRO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Uniform first-order Wasserstein Taylor expansion of a functional
$\theta : \mathcal{P}_2(E) \to \mathbb{R}$ around $P_0 \in \mathcal{P}_2(E)$ with
influence-gradient representer $\gamma \in L^2(P_0; E)$: for every coupling $\pi$ of $P_0$ and
$Q$ whose $L^2(\pi)$ displacement $\sqrt{\int \|y - x\|^2\, d\pi(x, y)}$ is below $\delta$,
$|\theta(Q) - \theta(P_0) - \int \langle \gamma(x), y - x \rangle \, d\pi(x, y)| \le
\varepsilon \sqrt{\int \|y - x\|^2 \, d\pi(x, y)}$. -/
def HasWassersteinTaylorAt (θ : TauCeti.WassersteinSpace 2 E → ℝ)
    (P₀ : TauCeti.WassersteinSpace 2 E) (γ : Lp E 2 (P₀ : Measure E)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (Q : TauCeti.WassersteinSpace 2 E) (π : Measure (E × E)),
    TauCeti.IsCoupling π (P₀ : Measure E) (Q : Measure E) →
    √(∫ z : E × E, ‖z.2 - z.1‖ ^ 2 ∂π) < δ →
      |θ Q - θ P₀ - ∫ z : E × E, inner ℝ ((γ : E → E) z.1) (z.2 - z.1) ∂π| ≤
        ε * √(∫ z : E × E, ‖z.2 - z.1‖ ^ 2 ∂π)

/-- Definitional unfolding of `HasWassersteinTaylorAt`. -/
lemma hasWassersteinTaylorAt_def (θ : TauCeti.WassersteinSpace 2 E → ℝ)
    (P₀ : TauCeti.WassersteinSpace 2 E) (γ : Lp E 2 (P₀ : Measure E)) :
    HasWassersteinTaylorAt θ P₀ γ =
      ∀ ε > 0, ∃ δ > 0, ∀ (Q : TauCeti.WassersteinSpace 2 E) (π : Measure (E × E)),
        TauCeti.IsCoupling π (P₀ : Measure E) (Q : Measure E) →
        √(∫ z : E × E, ‖z.2 - z.1‖ ^ 2 ∂π) < δ →
          |θ Q - θ P₀ - ∫ z : E × E, inner ℝ ((γ : E → E) z.1) (z.2 - z.1) ∂π| ≤
            ε * √(∫ z : E × E, ‖z.2 - z.1‖ ^ 2 ∂π) := rfl

omit [InnerProductSpace ℝ E] in
private lemma coupling_prod_norm_sq_integrable
    [BorelSpace E] [SecondCountableTopology E]
    {P₀ Q : TauCeti.WassersteinSpace 2 E} {π : Measure (E × E)}
    (hπ : TauCeti.IsCoupling π (P₀ : Measure E) (Q : Measure E)) :
    Integrable (fun z : E × E ↦ ‖z.2 - z.1‖ ^ 2) π := by
  have : IsProbabilityMeasure (P₀ : Measure E) := (P₀ : ProbabilityMeasure E).prop
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hint : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) π :=
    TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
      (hπ.fst_eq ▸ TauCeti.WassersteinSpace.hasFiniteMoment P₀)
      (hπ.snd_eq ▸ TauCeti.WassersteinSpace.hasFiniteMoment Q)
  refine hint.congr (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [norm_sub_rev]

omit [InnerProductSpace ℝ E] in
private lemma coupling_prod_norm_sq_eq_dist_sq
    [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P₀ Q : TauCeti.WassersteinSpace 2 E} {π : Measure (E × E)}
    (hopt : TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) π
      (P₀ : Measure E) (Q : Measure E)) :
    ∫ z : E × E, ‖z.2 - z.1‖ ^ 2 ∂π = dist Q P₀ ^ 2 := by
  have h1 : ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂π = dist P₀ Q ^ 2 :=
    (TauCeti.WassersteinSpace.dist_sq_eq_integral hopt).symm
  rw [dist_comm] at h1
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [norm_sub_rev]

/-- Every $C^1$ linear functional $\theta(Q) = \int V \, dQ$ whose gradient $\nabla V$ is
$L$-Lipschitz and bounded satisfies `HasWassersteinTaylorAt` with representer $\nabla V$. -/
theorem hasWassersteinTaylorAt_integral_of_lipschitz_gradient
    [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E]
    (V : E → ℝ) (hV_diff : Differentiable ℝ V)
    (L C : ℝ≥0) (hV_lip : LipschitzWith L (gradient V))
    (hV_bnd : ∀ x, ‖gradient V x‖ ≤ (C : ℝ))
    (P₀ : TauCeti.WassersteinSpace 2 E) :
    have hgrad_memLp : MemLp (gradient V) 2 (P₀ : Measure E) :=
      MemLp.of_bound
        ((hV_lip.continuous.measurable).aestronglyMeasurable) (C : ℝ)
        (Eventually.of_forall hV_bnd)
    HasWassersteinTaylorAt (fun Q ↦ ∫ x, V x ∂(Q : Measure E)) P₀
      (hgrad_memLp.toLp (gradient V)) := by
  intro hgrad_memLp ε hε
  rcases eq_or_lt_of_le (L : ℝ≥0).coe_nonneg with hL0 | hLpos
  · refine ⟨1, zero_lt_one, fun Q π hπ _ ↦ ?_⟩
    have : IsProbabilityMeasure (P₀ : Measure E) := (P₀ : ProbabilityMeasure E).prop
    have : IsProbabilityMeasure (Q : Measure E) := (Q : ProbabilityMeasure E).prop
    have hintV_P : Integrable V (P₀ : Measure E) :=
      TauCeti.integrable_comp_of_norm_gradient_le (C := (C : ℝ)) hV_diff
        (fun x ↦ (hV_bnd x).trans (le_mul_of_one_le_right C.coe_nonneg
          (by linarith [norm_nonneg x])))
        ((TauCeti.WassersteinSpace.hasFiniteMoment P₀).memLp_id)
    have hintV_Q : Integrable V (Q : Measure E) :=
      TauCeti.integrable_comp_of_norm_gradient_le (C := (C : ℝ)) hV_diff
        (fun x ↦ (hV_bnd x).trans (le_mul_of_one_le_right C.coe_nonneg
          (by linarith [norm_nonneg x])))
        ((TauCeti.WassersteinSpace.hasFiniteMoment Q).memLp_id)
    have hconst : ∀ x y : E, gradient V x = gradient V y := fun x y ↦ by
      have hd := hV_lip.dist_le_mul x y
      rw [← hL0, zero_mul, dist_le_zero] at hd
      exact hd
    have hV_lin : ∀ x y : E, V y - V x = inner ℝ (gradient V x) (y - x) := fun x y ↦ by
      let φ : ℝ → ℝ := fun s ↦ V (x + s • (y - x))
      have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt φ (inner ℝ (gradient V x) (y - x)) s := by
        intro s _
        have hl : HasDerivAt (fun r : ℝ ↦ x + r • (y - x)) (y - x) s := by
          simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x
        have hf := (hV_diff (x + s • (y - x))).hasFDerivAt.comp_hasDerivAt s hl
        have hgd : fderiv ℝ V (x + s • (y - x)) (y - x) =
            inner ℝ (gradient V (x + s • (y - x))) (y - x) := by
          rw [gradient, InnerProductSpace.toDual_symm_apply]
        dsimp only [Function.comp_def] at hf
        rw [hgd, hconst (x + s • (y - x)) x] at hf
        exact hf
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
        (fun s hs ↦ hderiv s (by simpa [Set.uIcc_of_le zero_le_one] using hs))
        (continuous_const.intervalIntegrable 0 1)
      simpa [φ] using hftc.symm
    have hπ_int1 : Integrable (fun z : E × E ↦ V z.2) π :=
      hπ.integrable_comp_snd hintV_Q
    have hπ_int2 : Integrable (fun z : E × E ↦ V z.1) π :=
      hπ.integrable_comp_fst hintV_P
    have h1 : (fun z : E × E ↦ (hgrad_memLp.toLp (gradient V) : E → E) z.1) =ᵐ[π]
        fun z : E × E ↦ gradient V z.1 :=
      hπ.measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp hgrad_memLp.coeFn_toLp
    have heq_Q : ∫ x, V x ∂(Q : Measure E) = ∫ z : E × E, V z.2 ∂π :=
      (hπ.integral_comp_snd hintV_Q.aestronglyMeasurable).symm
    have heq_P : ∫ x, V x ∂(P₀ : Measure E) = ∫ z : E × E, V z.1 ∂π :=
      (hπ.integral_comp_fst hintV_P.aestronglyMeasurable).symm
    have heq_g :
        ∫ z : E × E, inner ℝ ((hgrad_memLp.toLp (gradient V) : E → E) z.1) (z.2 - z.1) ∂π =
          ∫ z : E × E, (V z.2 - V z.1) ∂π := by
      refine integral_congr_ae ?_
      filter_upwards [h1] with z hz
      rw [hz, hV_lin z.1 z.2]
    dsimp only
    rw [heq_Q, heq_P, heq_g, ← integral_sub hπ_int1 hπ_int2, sub_self, abs_zero]
    positivity
  · let δ : ℝ := ε / (L : ℝ)
    refine ⟨δ, by positivity, fun Q π hπ hdisp ↦ ?_⟩
    have : IsProbabilityMeasure (P₀ : Measure E) := (P₀ : ProbabilityMeasure E).prop
    have : IsProbabilityMeasure (Q : Measure E) := (Q : ProbabilityMeasure E).prop
    have hintV_P : Integrable V (P₀ : Measure E) :=
      TauCeti.integrable_comp_of_norm_gradient_le (C := (C : ℝ)) hV_diff
        (fun x ↦ (hV_bnd x).trans (le_mul_of_one_le_right C.coe_nonneg
          (by linarith [norm_nonneg x])))
        ((TauCeti.WassersteinSpace.hasFiniteMoment P₀).memLp_id)
    have hintV_Q : Integrable V (Q : Measure E) :=
      TauCeti.integrable_comp_of_norm_gradient_le (C := (C : ℝ)) hV_diff
        (fun x ↦ (hV_bnd x).trans (le_mul_of_one_le_right C.coe_nonneg
          (by linarith [norm_nonneg x])))
        ((TauCeti.WassersteinSpace.hasFiniteMoment Q).memLp_id)
    have hpt_bound : ∀ x y : E,
        |V y - V x - inner ℝ (gradient V x) (y - x)| ≤ (L : ℝ) * ‖y - x‖ ^ 2 := by
      intro x y
      let φ : ℝ → ℝ := fun s ↦ V (x + s • (y - x)) - s * inner ℝ (gradient V x) (y - x)
      have hderiv (s : ℝ) : HasDerivAt φ
          (inner ℝ (gradient V (x + s • (y - x)) - gradient V x) (y - x)) s := by
        have hl : HasDerivAt (fun r : ℝ ↦ x + r • (y - x)) (y - x) s := by
          simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x
        have hf := (hV_diff (x + s • (y - x))).hasFDerivAt.comp_hasDerivAt s hl
        have hgd : fderiv ℝ V (x + s • (y - x)) (y - x) =
            inner ℝ (gradient V (x + s • (y - x))) (y - x) := by
          rw [gradient, InnerProductSpace.toDual_symm_apply]
        dsimp only [Function.comp_def] at hf
        rw [hgd] at hf
        have hlin : HasDerivAt (fun r : ℝ ↦ r * inner ℝ (gradient V x) (y - x))
            (inner ℝ (gradient V x) (y - x)) s := by
          simpa using (hasDerivAt_id s).mul_const (inner ℝ (gradient V x) (y - x))
        have hsub := hf.fun_sub hlin
        have heq : inner ℝ (gradient V (x + s • (y - x))) (y - x) - inner ℝ (gradient V x) (y - x) =
            inner ℝ (gradient V (x + s • (y - x)) - gradient V x) (y - x) := by
          rw [inner_sub_left]
        simpa only [φ, heq] using hsub
      have hmvt : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          ‖inner ℝ (gradient V (x + s • (y - x)) - gradient V x) (y - x)‖ ≤
            (L : ℝ) * ‖y - x‖ ^ 2 := by
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hcs := norm_inner_le_norm (𝕜 := ℝ)
          (gradient V (x + s • (y - x)) - gradient V x) (y - x)
        have hlip := hV_lip.dist_le_mul (x + s • (y - x)) x
        rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hs.1] at hlip
        have hs1 : s * ‖y - x‖ ≤ ‖y - x‖ := mul_le_of_le_one_left (norm_nonneg _) hs.2
        calc ‖inner ℝ (gradient V (x + s • (y - x)) - gradient V x) (y - x)‖
            ≤ ‖gradient V (x + s • (y - x)) - gradient V x‖ * ‖y - x‖ := hcs
          _ ≤ ((L : ℝ) * (s * ‖y - x‖)) * ‖y - x‖ :=
              mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
          _ ≤ ((L : ℝ) * ‖y - x‖) * ‖y - x‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hs1 L.coe_nonneg) (norm_nonneg _)
          _ = (L : ℝ) * ‖y - x‖ ^ 2 := by ring
      have hmvt_apply := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hderiv s).hasDerivWithinAt)
        (fun s hs ↦ hmvt s (by rwa [Set.uIcc_of_le zero_le_one]))
        (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      have hφ1 : φ 1 = V y - inner ℝ (gradient V x) (y - x) := by simp [φ]
      have hφ0 : φ 0 = V x := by simp [φ]
      rw [hφ1, hφ0, Real.norm_eq_abs, sub_zero, norm_one, mul_one] at hmvt_apply
      rwa [show V y - inner ℝ (gradient V x) (y - x) - V x =
        V y - V x - inner ℝ (gradient V x) (y - x) by ring] at hmvt_apply
    have hnorm_int := coupling_prod_norm_sq_integrable hπ
    have hπ_int1 : Integrable (fun z : E × E ↦ V z.2) π :=
      hπ.integrable_comp_snd hintV_Q
    have hπ_int2 : Integrable (fun z : E × E ↦ V z.1) π :=
      hπ.integrable_comp_fst hintV_P
    have hπ_int_g : Integrable
        (fun z : E × E ↦
          inner ℝ ((hgrad_memLp.toLp (gradient V) : E → E) z.1) (z.2 - z.1)) π := by
      have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
      have hmem1 : MemLp (fun z : E × E ↦ (hgrad_memLp.toLp (gradient V) : E → E) z.1) 2 π :=
        (Lp.memLp _).comp_measurePreserving hπ.measurePreserving_fst
      have hmem2 : MemLp (fun z : E × E ↦ z.2 - z.1) 2 π :=
        TauCeti.memLp_sub_of_hasFiniteMoment
          (hπ.fst_eq ▸ TauCeti.WassersteinSpace.hasFiniteMoment P₀)
          (hπ.snd_eq ▸ TauCeti.WassersteinSpace.hasFiniteMoment Q)
      exact (L2.integrable_inner (𝕜 := ℝ) hmem1.toLp hmem2.toLp).congr (by
        filter_upwards [hmem1.coeFn_toLp, hmem2.coeFn_toLp] with z hz1 hz2
        simp [hz1, hz2, real_inner_comm])
    have h1 : (fun z : E × E ↦ (hgrad_memLp.toLp (gradient V) : E → E) z.1) =ᵐ[π]
        fun z : E × E ↦ gradient V z.1 :=
      hπ.measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp hgrad_memLp.coeFn_toLp
    have heq_Q : ∫ x, V x ∂(Q : Measure E) = ∫ z : E × E, V z.2 ∂π :=
      (hπ.integral_comp_snd hintV_Q.aestronglyMeasurable).symm
    have heq_P : ∫ x, V x ∂(P₀ : Measure E) = ∫ z : E × E, V z.1 ∂π :=
      (hπ.integral_comp_fst hintV_P.aestronglyMeasurable).symm
    have hdiff_eq : (∫ x, V x ∂(Q : Measure E) - ∫ x, V x ∂(P₀ : Measure E)) -
        ∫ z : E × E, inner ℝ ((hgrad_memLp.toLp (gradient V) : E → E) z.1) (z.2 - z.1) ∂π =
        ∫ z : E × E, (V z.2 - V z.1 -
          inner ℝ ((hgrad_memLp.toLp (gradient V) : E → E) z.1) (z.2 - z.1)) ∂π := by
      rw [heq_Q, heq_P, ← integral_sub hπ_int1 hπ_int2]
      exact (integral_sub (hπ_int1.sub hπ_int2) hπ_int_g).symm
    dsimp only
    rw [hdiff_eq]
    set s : ℝ := √(∫ z : E × E, ‖z.2 - z.1‖ ^ 2 ∂π)
    have hs_sq : s ^ 2 = ∫ z : E × E, ‖z.2 - z.1‖ ^ 2 ∂π :=
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    calc |∫ z : E × E, (V z.2 - V z.1 -
            inner ℝ ((hgrad_memLp.toLp (gradient V) : E → E) z.1) (z.2 - z.1)) ∂π|
        ≤ ∫ z : E × E, ‖V z.2 - V z.1 -
            inner ℝ ((hgrad_memLp.toLp (gradient V) : E → E) z.1) (z.2 - z.1)‖ ∂π := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
      _ ≤ ∫ z : E × E, (L : ℝ) * ‖z.2 - z.1‖ ^ 2 ∂π := by
          refine integral_mono_ae ((hπ_int1.sub hπ_int2).sub hπ_int_g).norm (hnorm_int.const_mul _)
            ?_
          filter_upwards [h1] with z hz
          rw [hz, Real.norm_eq_abs]
          exact hpt_bound z.1 z.2
      _ = (L : ℝ) * s ^ 2 := by rw [integral_const_mul, hs_sq]
      _ ≤ ε * s := by
          have hLs : (L : ℝ) * s ≤ ε := ((lt_div_iff₀' hLpos).mp hdisp).le
          calc (L : ℝ) * s ^ 2 = ((L : ℝ) * s) * s := by ring
            _ ≤ ε * s := mul_le_mul_of_nonneg_right hLs (Real.sqrt_nonneg _)

end WassersteinDRO

section WassersteinDROSlope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [PolishSpace E]

/-- **Wasserstein DRO first-order slope**: under `HasWassersteinTaylorAt θ P₀ γ`,
$\delta^{-1} \sup_{Q : W_2(Q, P_0) \le \delta} |\theta(Q) - \theta(P_0)| \to
\|\gamma\|_{L^2(P_0)}$ as $\delta \to 0^+$. -/
theorem tendsto_wassersteinDRO_slope
    {θ : TauCeti.WassersteinSpace 2 E → ℝ} {P₀ : TauCeti.WassersteinSpace 2 E}
    {γ : Lp E 2 (P₀ : Measure E)} (hθ : HasWassersteinTaylorAt θ P₀ γ) :
    Tendsto (fun δ : ℝ ↦
      δ⁻¹ * sSup ((fun Q ↦ |θ Q - θ P₀|) '' Metric.closedBall P₀ δ))
      (𝓝[>] 0) (𝓝 ‖γ‖) := by
  have : IsProbabilityMeasure (P₀ : Measure E) := (P₀ : ProbabilityMeasure E).prop
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hθ (ε / 2) (half_pos hε)
  refine ⟨δ₀, hδ₀_pos, fun δ hδ_pos hδ_lt ↦ ?_⟩
  have hδ_pos' : 0 < δ := hδ_pos
  have hδ_abs : δ < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos'] at hδ_lt
    exact hδ_lt
  let S : Set ℝ := (fun Q ↦ |θ Q - θ P₀|) '' Metric.closedBall P₀ δ
  have hS_ne : S.Nonempty := ⟨0, P₀, Metric.mem_closedBall_self hδ_pos'.le, by simp⟩
  have hS_upper : ∀ Q ∈ Metric.closedBall P₀ δ, |θ Q - θ P₀| ≤ (‖γ‖ + ε / 2) * δ := by
    intro Q hQ
    have : IsProbabilityMeasure (Q : Measure E) := (Q : ProbabilityMeasure E).prop
    have hdistQ : dist Q P₀ ≤ δ := Metric.mem_closedBall.mp hQ
    obtain ⟨π, hπ_opt⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow
      (P₀ : Measure E) (Q : Measure E) 2
    have hπ_coup := hπ_opt.toIsCoupling
    have : IsProbabilityMeasure π := hπ_coup.isProbabilityMeasure
    have hnorm_int := coupling_prod_norm_sq_integrable hπ_coup
    have hnorm_eq : ∫ z : E × E, ‖z.2 - z.1‖ ^ 2 ∂π = dist Q P₀ ^ 2 :=
      coupling_prod_norm_sq_eq_dist_sq (P₀ := P₀) (Q := Q) hπ_opt
    have hdisp_eq : √(∫ z : E × E, ‖z.2 - z.1‖ ^ 2 ∂π) = dist Q P₀ := by
      rw [hnorm_eq, Real.sqrt_sq dist_nonneg]
    have hrem := hδ₀ Q π hπ_coup (hdisp_eq.symm ▸ hdistQ.trans_lt hδ_abs)
    rw [hdisp_eq] at hrem
    have hmem1 : MemLp (fun z : E × E ↦ (γ : E → E) z.1) 2 π :=
      (Lp.memLp γ).comp_measurePreserving hπ_coup.measurePreserving_fst
    have hmem2 : MemLp (fun z : E × E ↦ z.2 - z.1) 2 π :=
      TauCeti.memLp_sub_of_hasFiniteMoment
        (hπ_coup.fst_eq ▸ TauCeti.WassersteinSpace.hasFiniteMoment P₀)
        (hπ_coup.snd_eq ▸ TauCeti.WassersteinSpace.hasFiniteMoment Q)
    have hcs : |∫ z : E × E, inner ℝ ((γ : E → E) z.1) (z.2 - z.1) ∂π| ≤ ‖γ‖ * dist Q P₀ := by
      have hinner_eq : ∫ z : E × E, inner ℝ ((γ : E → E) z.1) (z.2 - z.1) ∂π =
          inner ℝ (hmem1.toLp _) (hmem2.toLp _) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hmem1.coeFn_toLp, hmem2.coeFn_toLp] with z h1 h2
        simp [h1, h2, real_inner_comm]
      have hnorm1 : ‖hmem1.toLp _‖ = ‖γ‖ := by
        have heq12 : ‖hmem1.toLp _‖ ^ 2 = ‖γ‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def,
            ← real_inner_self_eq_norm_sq, L2.inner_def]
          have hcongr : ∫ z : E × E,
              inner ℝ ((hmem1.toLp _ : E × E → E) z) ((hmem1.toLp _ : E × E → E) z) ∂π =
              ∫ z : E × E, inner ℝ ((γ : E → E) z.1) ((γ : E → E) z.1) ∂π := by
            refine integral_congr_ae ?_
            filter_upwards [hmem1.coeFn_toLp] with z hz
            rw [hz]
          rw [hcongr]
          have hin : AEStronglyMeasurable (fun x : E ↦ inner ℝ ((γ : E → E) x) ((γ : E → E) x))
              (P₀ : Measure E) :=
            (Lp.aestronglyMeasurable γ).inner (Lp.aestronglyMeasurable γ)
          exact hπ_coup.integral_comp_fst hin
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq12
      have hnorm2 : ‖hmem2.toLp _‖ = dist Q P₀ := by
        have heq2 : ‖hmem2.toLp _‖ ^ 2 = dist Q P₀ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hcongr : ∫ z : E × E,
              inner ℝ ((hmem2.toLp _ : E × E → E) z) ((hmem2.toLp _ : E × E → E) z) ∂π =
              ∫ z : E × E, ‖z.2 - z.1‖ ^ 2 ∂π := by
            refine integral_congr_ae ?_
            filter_upwards [hmem2.coeFn_toLp] with z hz
            rw [hz, real_inner_self_eq_norm_sq]
          rw [hcongr, hnorm_eq]
        exact (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).mp heq2
      rw [hinner_eq, ← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans (by rw [hnorm1, hnorm2])
    have htri : |θ Q - θ P₀| ≤
        |θ Q - θ P₀ - ∫ z : E × E, inner ℝ ((γ : E → E) z.1) (z.2 - z.1) ∂π| +
        |∫ z : E × E, inner ℝ ((γ : E → E) z.1) (z.2 - z.1) ∂π| := by
      simpa [sub_add_cancel] using abs_add_le
        (θ Q - θ P₀ - ∫ z : E × E, inner ℝ ((γ : E → E) z.1) (z.2 - z.1) ∂π)
        (∫ z : E × E, inner ℝ ((γ : E → E) z.1) (z.2 - z.1) ∂π)
    calc |θ Q - θ P₀|
        ≤ (ε / 2) * dist Q P₀ + ‖γ‖ * dist Q P₀ := htri.trans (add_le_add hrem hcs)
      _ = (‖γ‖ + ε / 2) * dist Q P₀ := by ring
      _ ≤ (‖γ‖ + ε / 2) * δ := mul_le_mul_of_nonneg_left hdistQ (by positivity)
  have hbdd : BddAbove S := ⟨(‖γ‖ + ε / 2) * δ, by
    rintro _ ⟨Q, hQ, hQeq⟩; rw [← hQeq]; exact hS_upper Q hQ⟩
  have hsup_le : δ⁻¹ * sSup S ≤ ‖γ‖ + ε / 2 := by
    have hsup : sSup S ≤ (‖γ‖ + ε / 2) * δ :=
      csSup_le hS_ne fun _ ⟨Q, hQ, hQeq⟩ ↦ by rw [← hQeq]; exact hS_upper Q hQ
    calc δ⁻¹ * sSup S ≤ δ⁻¹ * ((‖γ‖ + ε / 2) * δ) :=
          mul_le_mul_of_nonneg_left hsup (inv_nonneg.mpr hδ_pos'.le)
      _ = ‖γ‖ + ε / 2 := by field_simp [hδ_pos'.ne']
  have hsup_ge : ‖γ‖ - ε / 2 ≤ δ⁻¹ * sSup S := by
    by_cases hγ : γ = 0
    · subst hγ
      have h0_mem : (0 : ℝ) ∈ S := ⟨P₀, Metric.mem_closedBall_self hδ_pos'.le, by simp⟩
      have h0_le : 0 ≤ δ⁻¹ * sSup S := mul_nonneg (inv_nonneg.mpr hδ_pos'.le) (le_csSup hbdd h0_mem)
      linarith [norm_zero (E := Lp E 2 (P₀ : Measure E))]
    · have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
      let t : ℝ := δ / ‖γ‖
      have ht_pos : 0 < t := div_pos hδ_pos' hγ_pos
      let P₀_meas : Measure E := (P₀ : Measure E)
      have hm_id : MemLp id 2 P₀_meas := (TauCeti.WassersteinSpace.hasFiniteMoment P₀).memLp_id
      let Z₀ : Lp E 2 P₀_meas := hm_id.toLp id
      let Zt : Lp E 2 P₀_meas := Z₀ + t • γ
      let Q : TauCeti.WassersteinSpace 2 E := MeasureTheory.lawToWassersteinSpace Zt
      have hP₀_law : MeasureTheory.lawToWassersteinSpace Z₀ = P₀ := by
        apply TauCeti.WassersteinSpace.ext
        apply ProbabilityMeasure.toMeasure_injective
        rw [MeasureTheory.coe_lawToWassersteinSpace]
        refine (Measure.map_congr hm_id.coeFn_toLp).trans ?_
        exact Measure.map_id
      have hdistQ : dist Q P₀ ≤ δ := by
        rw [← hP₀_law]
        refine (MeasureTheory.dist_lawToWassersteinSpace_le Zt Z₀).trans ?_
        rw [show Zt - Z₀ = t • γ by dsimp [Zt]; abel, norm_smul, Real.norm_of_nonneg ht_pos.le]
        dsimp [t]
        rw [div_mul_cancel₀ _ hγ_pos.ne']
      let Φ : E → E × E := fun x ↦ (x, (Zt : E → E) x)
      have hΦ_meas : Measurable Φ := measurable_id.prodMk (Lp.stronglyMeasurable Zt).measurable
      let π : Measure (E × E) := P₀_meas.map Φ
      have hπ_coup : TauCeti.IsCoupling π (P₀ : Measure E) (Q : Measure E) := by
        refine ⟨?_, ?_⟩
        · change (P₀_meas.map Φ).fst = P₀_meas
          rw [Measure.fst, Measure.map_map measurable_fst hΦ_meas]
          exact Measure.map_id
        · change (P₀_meas.map Φ).snd = (Q : Measure E)
          rw [Measure.snd, Measure.map_map measurable_snd hΦ_meas,
            MeasureTheory.coe_lawToWassersteinSpace]
          rfl
      have hdisp_eq : ∫ z : E × E, ‖z.2 - z.1‖ ^ 2 ∂π = δ ^ 2 := by
        have hm_sub : Measurable (fun z : E × E ↦ ‖z.2 - z.1‖ ^ 2) :=
          ((measurable_snd.sub measurable_fst).norm.pow_const 2)
        rw [integral_map hΦ_meas.aemeasurable hm_sub.aestronglyMeasurable]
        have hae : (fun x : E ↦ ‖(Zt : E → E) x - x‖ ^ 2) =ᵐ[P₀_meas]
            fun x : E ↦ ‖t • (γ : E → E) x‖ ^ 2 := by
          filter_upwards [Lp.coeFn_add Z₀ (t • γ), hm_id.coeFn_toLp,
            Lp.coeFn_smul t γ] with x hx h0 hsm
          have hzx : (Zt : E → E) x - x = t • (γ : E → E) x := by
            change ((Z₀ + t • γ : Lp E 2 P₀_meas) : E → E) x - x = _
            rw [hx, Pi.add_apply, h0, id_eq, hsm, Pi.smul_apply, add_sub_cancel_left]
          rw [hzx]
        rw [integral_congr_ae hae]
        have hsq : ∫ x : E, ‖t • (γ : E → E) x‖ ^ 2 ∂P₀_meas = ‖t • γ‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul t γ] with x hx
          rw [real_inner_self_eq_norm_sq, hx, Pi.smul_apply]
        rw [hsq, norm_smul, Real.norm_of_nonneg ht_pos.le]
        dsimp [t]
        rw [mul_pow, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hγ_pos.ne')]
      have hsqrt_disp : √(∫ z : E × E, ‖z.2 - z.1‖ ^ 2 ∂π) = δ := by
        rw [hdisp_eq, Real.sqrt_sq hδ_pos'.le]
      have hrem := hδ₀ Q π hπ_coup (hsqrt_disp.symm ▸ hδ_abs)
      rw [hsqrt_disp] at hrem
      have hlin_val : ∫ z : E × E, inner ℝ ((γ : E → E) z.1) (z.2 - z.1) ∂π = δ * ‖γ‖ := by
        have hmem_in : Measurable (fun z : E × E ↦ inner ℝ ((γ : E → E) z.1) (z.2 - z.1)) :=
          continuous_inner.measurable.comp
            (((Lp.stronglyMeasurable γ).measurable.comp measurable_fst).prodMk
              (measurable_snd.sub measurable_fst))
        rw [integral_map hΦ_meas.aemeasurable hmem_in.aestronglyMeasurable]
        have hae : (fun x : E ↦ inner ℝ ((γ : E → E) x) ((Zt : E → E) x - x)) =ᵐ[P₀_meas]
            fun x : E ↦ t * ‖(γ : E → E) x‖ ^ 2 := by
          filter_upwards [Lp.coeFn_add Z₀ (t • γ), hm_id.coeFn_toLp,
            Lp.coeFn_smul t γ] with x hx h0 hsm
          have hzx : (Zt : E → E) x - x = t • (γ : E → E) x := by
            change ((Z₀ + t • γ : Lp E 2 P₀_meas) : E → E) x - x = _
            rw [hx, Pi.add_apply, h0, id_eq, hsm, Pi.smul_apply, add_sub_cancel_left]
          rw [hzx, inner_smul_right, real_inner_self_eq_norm_sq]
        rw [integral_congr_ae hae, integral_const_mul]
        have hγ_sq : ∫ x : E, ‖(γ : E → E) x‖ ^ 2 ∂P₀_meas = ‖γ‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          exact Eventually.of_forall fun x ↦ (real_inner_self_eq_norm_sq _).symm
        rw [hγ_sq]
        dsimp [t]
        field_simp [hγ_pos.ne']
      have hQ_ge : (‖γ‖ - ε / 2) * δ ≤ |θ Q - θ P₀| := by
        have htri := abs_sub_abs_le_abs_sub
          (∫ z : E × E, inner ℝ ((γ : E → E) z.1) (z.2 - z.1) ∂π) (θ Q - θ P₀)
        rw [hlin_val, abs_of_nonneg (mul_nonneg hδ_pos'.le hγ_pos.le)] at htri
        have hsym : |δ * ‖γ‖ - (θ Q - θ P₀)| ≤ ε / 2 * δ := by
          rw [← hlin_val, abs_sub_comm]
          exact hrem
        linarith
      have hQ_mem : |θ Q - θ P₀| ∈ S := ⟨Q, Metric.mem_closedBall.mpr hdistQ, rfl⟩
      have hsSup_ge : (‖γ‖ - ε / 2) * δ ≤ sSup S := hQ_ge.trans (le_csSup hbdd hQ_mem)
      calc ‖γ‖ - ε / 2 = δ⁻¹ * ((‖γ‖ - ε / 2) * δ) := by field_simp [hδ_pos'.ne']
        _ ≤ δ⁻¹ * sSup S := mul_le_mul_of_nonneg_left hsSup_ge (inv_nonneg.mpr hδ_pos'.le)
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end WassersteinDROSlope

section EfficiencyRayleigh

private theorem efficiencyRayleigh_eq_norm_starProjection_sq
    {ι₀ : Type*} {α : Type*} [MeasurableSpace α] {P₀ : Measure α}
    (T : Set ι₀) (Φ : ι₀ → Lp ℝ 2 P₀) (L : ι₀ → ℝ) (ψ : Lp ℝ 2 P₀)
    (hpair : ∀ v ∈ T, L v = inner ℝ ψ (Φ v))
    (M : Submodule ℝ (Lp ℝ 2 P₀)) (hM_closed : IsClosed (M : Set (Lp ℝ 2 P₀)))
    (hM_eq : (M : Set (Lp ℝ 2 P₀)) = closure (Φ '' T)) :
    have : CompleteSpace M := hM_closed.completeSpace_coe
    sSup ((fun v ↦ (L v) ^ 2 / ‖Φ v‖ ^ 2) '' {v ∈ T | Φ v ≠ 0}) =
      ‖M.starProjection ψ‖ ^ 2 := by
  have : CompleteSpace M := hM_closed.completeSpace_coe
  let pψ : Lp ℝ 2 P₀ := M.starProjection ψ
  have hpψ_mem : pψ ∈ M := M.starProjection_apply_mem ψ
  have hsub_orth : ψ - pψ ∈ Mᗮ := M.sub_starProjection_mem_orthogonal ψ
  have hinner_pψ (g : Lp ℝ 2 P₀) (hg : g ∈ M) : inner ℝ ψ g = inner ℝ pψ g := by
    have h0 : inner ℝ g (ψ - pψ) = 0 := (Submodule.mem_orthogonal M _).mp hsub_orth g hg
    rw [real_inner_comm, inner_sub_left, sub_eq_zero] at h0
    exact h0
  let R : Set ℝ := (fun v ↦ (L v) ^ 2 / ‖Φ v‖ ^ 2) '' {v ∈ T | Φ v ≠ 0}
  have hR_upper : ∀ r ∈ R, r ≤ ‖pψ‖ ^ 2 := by
    rintro _ ⟨v, ⟨hvT, hΦne⟩, rfl⟩
    have hΦ_mem : Φ v ∈ M := by
      change Φ v ∈ (M : Set (Lp ℝ 2 P₀))
      rw [hM_eq]
      exact subset_closure ⟨v, hvT, rfl⟩
    change (L v) ^ 2 / ‖Φ v‖ ^ 2 ≤ ‖pψ‖ ^ 2
    rw [hpair v hvT, hinner_pψ (Φ v) hΦ_mem]
    have hcs : (inner ℝ pψ (Φ v)) ^ 2 ≤ (‖pψ‖ * ‖Φ v‖) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact abs_real_inner_le_norm pψ (Φ v))
    have hnorm_pos : 0 < ‖Φ v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hΦne)
    calc (inner ℝ pψ (Φ v)) ^ 2 / ‖Φ v‖ ^ 2
        ≤ (‖pψ‖ * ‖Φ v‖) ^ 2 / ‖Φ v‖ ^ 2 := div_le_div_of_nonneg_right hcs hnorm_pos.le
      _ = ‖pψ‖ ^ 2 := by field_simp [hnorm_pos.ne']
  change sSup R = ‖pψ‖ ^ 2
  by_cases hp0 : pψ = 0
  · rw [hp0, norm_zero, zero_pow two_ne_zero]
    by_cases hne : {v ∈ T | Φ v ≠ 0}.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hne
      have hr0 : (0 : ℝ) ∈ R := by
        refine ⟨v₀, hv₀, ?_⟩
        change (L v₀) ^ 2 / ‖Φ v₀‖ ^ 2 = 0
        rw [hpair v₀ hv₀.1, hinner_pψ (Φ v₀) (by
          change Φ v₀ ∈ (M : Set (Lp ℝ 2 P₀))
          rw [hM_eq]
          exact subset_closure ⟨v₀, hv₀.1, rfl⟩), hp0, inner_zero_left]
        simp
      exact le_antisymm (csSup_le ⟨0, hr0⟩ (fun r hr ↦ (hR_upper r hr).trans (by simp [hp0])))
        (le_csSup ⟨‖pψ‖ ^ 2, hR_upper⟩ hr0)
    · have hR_empty : R = ∅ := by
        ext r
        simp only [R, Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_exists, not_and]
        intro v hv _
        exact hne ⟨v, hv⟩
      rw [hR_empty, Real.sSup_empty]
  · have hp_pos : 0 < ‖pψ‖ := norm_pos_iff.mpr hp0
    have hR_ne : R.Nonempty := by
      by_contra hempty
      have hzero : ∀ v ∈ T, Φ v = 0 := fun v hv ↦ by
        by_contra hne
        exact hempty ⟨_, v, ⟨hv, hne⟩, rfl⟩
      have hM_bot : (M : Set (Lp ℝ 2 P₀)) ⊆ {(0 : Lp ℝ 2 P₀)} := by
        rw [hM_eq]
        refine closure_minimal ?_ isClosed_singleton
        rintro _ ⟨v, hvT, rfl⟩
        exact Set.mem_singleton_iff.mpr (hzero v hvT)
      exact hp0 (Set.mem_singleton_iff.mp (hM_bot hpψ_mem))
    have hbdd : BddAbove R := ⟨‖pψ‖ ^ 2, hR_upper⟩
    refine le_antisymm (csSup_le hR_ne hR_upper) ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hseq : ∃ v ∈ T, ‖Φ v - pψ‖ < min (‖pψ‖ / 2) (ε / (18 * ‖pψ‖ + 1)) := by
      have hp_cl : pψ ∈ closure (Φ '' T) := by
        change pψ ∈ (M : Set (Lp ℝ 2 P₀)) at hpψ_mem
        rwa [hM_eq] at hpψ_mem
      have hδ_pos : 0 < min (‖pψ‖ / 2) (ε / (18 * ‖pψ‖ + 1)) :=
        lt_min (by positivity) (by positivity)
      rcases Metric.mem_closure_iff.mp hp_cl _ hδ_pos with ⟨g, ⟨v, hvT, rfl⟩, hdist⟩
      rw [dist_eq_norm, norm_sub_rev] at hdist
      exact ⟨v, hvT, hdist⟩
    obtain ⟨v, hvT, hclose⟩ := hseq
    have hclose1 : ‖Φ v - pψ‖ < ‖pψ‖ / 2 := hclose.trans_le (min_le_left _ _)
    have hclose2 : ‖Φ v - pψ‖ < ε / (18 * ‖pψ‖ + 1) := hclose.trans_le (min_le_right _ _)
    have hΦ_ge : ‖pψ‖ / 2 < ‖Φ v‖ := by
      have htri := norm_le_norm_add_norm_sub' pψ (Φ v)
      rw [norm_sub_rev] at htri
      linarith
    have hΦ_ne : Φ v ≠ 0 := norm_ne_zero_iff.mp (by linarith : ‖Φ v‖ ≠ 0)
    have hΦ_le : ‖Φ v‖ ≤ 3 / 2 * ‖pψ‖ := by
      have htri : ‖Φ v‖ - ‖pψ‖ ≤ ‖Φ v - pψ‖ := norm_sub_norm_le (Φ v) pψ
      linarith
    have hΦ_mem : Φ v ∈ M := by
      change Φ v ∈ (M : Set (Lp ℝ 2 P₀))
      rw [hM_eq]
      exact subset_closure ⟨v, hvT, rfl⟩
    have hpair_v : L v = inner ℝ pψ (Φ v) :=
      (hpair v hvT).trans (hinner_pψ (Φ v) hΦ_mem)
    have hinner_diff : ‖pψ‖ ^ 2 - ‖pψ‖ * ‖Φ v - pψ‖ ≤ inner ℝ pψ (Φ v) := by
      have hcs := real_inner_le_norm pψ (pψ - Φ v)
      rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_rev] at hcs
      linarith
    have hRay_mem : (L v) ^ 2 / ‖Φ v‖ ^ 2 ∈ R := ⟨v, ⟨hvT, hΦ_ne⟩, rfl⟩
    have hRay_le : (L v) ^ 2 / ‖Φ v‖ ^ 2 ≤ sSup R := le_csSup hbdd hRay_mem
    have h_ratio_err : ‖pψ‖ ^ 2 - (inner ℝ pψ (Φ v)) ^ 2 / ‖Φ v‖ ^ 2 ≤ ε := by
      have hnorm_diff_sq : |‖Φ v‖ ^ 2 - ‖pψ‖ ^ 2| ≤ (5 / 2 * ‖pψ‖) * ‖Φ v - pψ‖ := by
        have h1 : |‖Φ v‖ - ‖pψ‖| ≤ ‖Φ v - pψ‖ := abs_norm_sub_norm_le _ _
        have h2 : |‖Φ v‖ + ‖pψ‖| ≤ 5 / 2 * ‖pψ‖ := by
          rw [abs_of_nonneg (by positivity)]
          linarith
        calc |‖Φ v‖ ^ 2 - ‖pψ‖ ^ 2| = |‖Φ v‖ - ‖pψ‖| * |‖Φ v‖ + ‖pψ‖| := by
              rw [sq_sub_sq, abs_mul, mul_comm]
          _ ≤ ‖Φ v - pψ‖ * (5 / 2 * ‖pψ‖) :=
              mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
          _ = (5 / 2 * ‖pψ‖) * ‖Φ v - pψ‖ := by ring
      have h_num_bound : ‖pψ‖ ^ 2 * ‖Φ v‖ ^ 2 - (inner ℝ pψ (Φ v)) ^ 2 ≤
          ‖pψ‖ ^ 2 * ((9 / 2 * ‖pψ‖) * ‖Φ v - pψ‖) := by
        have h_in_pos : 0 ≤ ‖pψ‖ ^ 2 - ‖pψ‖ * ‖Φ v - pψ‖ := by nlinarith
        have h_in_sq : (‖pψ‖ ^ 2 - ‖pψ‖ * ‖Φ v - pψ‖) ^ 2 ≤ (inner ℝ pψ (Φ v)) ^ 2 :=
          pow_le_pow_left₀ h_in_pos hinner_diff 2
        have h_p4 : ‖pψ‖ ^ 4 - (inner ℝ pψ (Φ v)) ^ 2 ≤
            2 * ‖pψ‖ ^ 3 * ‖Φ v - pψ‖ := by
          have h0 : (‖pψ‖ ^ 2 - ‖pψ‖ * ‖Φ v - pψ‖) ^ 2 =
              ‖pψ‖ ^ 4 - 2 * ‖pψ‖ ^ 3 * ‖Φ v - pψ‖ + ‖pψ‖ ^ 2 * ‖Φ v - pψ‖ ^ 2 := by ring
          nlinarith [sq_nonneg (‖pψ‖ * ‖Φ v - pψ‖)]
        have h_nd : ‖Φ v‖ ^ 2 - ‖pψ‖ ^ 2 ≤ (5 / 2 * ‖pψ‖) * ‖Φ v - pψ‖ :=
          (le_abs_self _).trans hnorm_diff_sq
        nlinarith [sq_nonneg ‖pψ‖]
      have hΦ_sq_ge : ‖pψ‖ ^ 2 / 4 ≤ ‖Φ v‖ ^ 2 := by nlinarith
      have hΦ_sq_pos : 0 < ‖Φ v‖ ^ 2 := by positivity
      calc ‖pψ‖ ^ 2 - (inner ℝ pψ (Φ v)) ^ 2 / ‖Φ v‖ ^ 2
          = (‖pψ‖ ^ 2 * ‖Φ v‖ ^ 2 - (inner ℝ pψ (Φ v)) ^ 2) / ‖Φ v‖ ^ 2 := by
            field_simp [hΦ_sq_pos.ne']
        _ ≤ (‖pψ‖ ^ 2 * ((9 / 2 * ‖pψ‖) * ‖Φ v - pψ‖)) / (‖pψ‖ ^ 2 / 4) := by
            refine div_le_div₀ (by positivity) h_num_bound (by positivity) hΦ_sq_ge
        _ = 18 * ‖pψ‖ * ‖Φ v - pψ‖ := by field_simp [hp_pos.ne']; ring
        _ ≤ 18 * ‖pψ‖ * (ε / (18 * ‖pψ‖ + 1)) :=
            mul_le_mul_of_nonneg_left hclose2.le (by positivity)
        _ ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
    rw [← hpair_v] at h_ratio_err
    linarith

private lemma norm_starProjection_sq_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M : Submodule ℝ H) (hM_closed : IsClosed (M : Set H)) (ψ : H) :
    have : CompleteSpace M := hM_closed.completeSpace_coe
    ‖M.starProjection ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have hsum := M.starProjection_add_starProjection_orthogonal ψ
  have horth : inner ℝ (M.starProjection ψ) (Mᗮ.starProjection ψ) = 0 :=
    (Submodule.mem_orthogonal M _).mp (Mᗮ.starProjection_apply_mem ψ) _
      (M.starProjection_apply_mem ψ)
  have hpyth : ‖ψ‖ ^ 2 = ‖M.starProjection ψ‖ ^ 2 + ‖Mᗮ.starProjection ψ‖ ^ 2 := by
    conv_lhs => rw [← hsum]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  linarith [sq_nonneg ‖Mᗮ.starProjection ψ‖]

/-- **Score-subspace Rayleigh identity**: for any closed subspace $M \subseteq L^2(P_0)$ and
$\psi \in L^2(P_0)$, the supremum squared pairing-to-Fisher ratio
$\sup_{g \in M,\, g \neq 0} \langle \psi, g \rangle^2 / \|g\|^2$ equals
$\|\Pi_M \psi\|_{L^2(P_0)}^2$. -/
theorem scoreRayleigh_eq_norm_starProjection_sq
    {α : Type*} [MeasurableSpace α] {P₀ : Measure α}
    (M : Submodule ℝ (Lp ℝ 2 P₀)) (hM_closed : IsClosed (M : Set (Lp ℝ 2 P₀)))
    (ψ : Lp ℝ 2 P₀) :
    have : CompleteSpace M := hM_closed.completeSpace_coe
    sSup ((fun g : Lp ℝ 2 P₀ ↦ (inner ℝ ψ g) ^ 2 / ‖g‖ ^ 2) ''
        {g ∈ (M : Set (Lp ℝ 2 P₀)) | g ≠ 0}) =
      ‖M.starProjection ψ‖ ^ 2 :=
  efficiencyRayleigh_eq_norm_starProjection_sq (M : Set (Lp ℝ 2 P₀)) id (inner ℝ ψ) ψ
    (fun _ _ ↦ rfl) M hM_closed (by rw [Set.image_id]; exact hM_closed.closure_eq.symm)

section RegularVelocityAlgebra

variable {𝒜 : Type*} {Z : 𝒜 → Type*} [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]

/-- The zero velocity field is a regular velocity on any stratified open family `U`. -/
theorem IsRegularVelocity.zero (U : (a : 𝒜) → Set (Z a)) :
    IsRegularVelocity U 0 where
  contDiff _ := contDiff_const
  hasCompactSupport _ := HasCompactSupport.of_support_subset_isCompact isCompact_empty (by simp)
  tsupport_subset _ := (closure_minimal (by simp) isClosed_empty).trans (empty_subset _)

/-- Regular velocity fields are closed under addition. -/
theorem IsRegularVelocity.add {U : (a : 𝒜) → Set (Z a)} {v w : (a : 𝒜) → Z a → Z a}
    (hv : IsRegularVelocity U v) (hw : IsRegularVelocity U w) :
    IsRegularVelocity U (v + w) where
  contDiff a := (hv.contDiff a).add (hw.contDiff a)
  hasCompactSupport a := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((hv.hasCompactSupport a).union (hw.hasCompactSupport a)) fun z hz ↦ ?_
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot.1,
      image_eq_zero_of_notMem_tsupport hnot.2])
  tsupport_subset a := by
    refine (closure_minimal ?_
      ((isClosed_tsupport (v a)).union (isClosed_tsupport (w a)))).trans
      (union_subset (hv.tsupport_subset a) (hw.tsupport_subset a))
    intro z hz
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot.1,
      image_eq_zero_of_notMem_tsupport hnot.2])

/-- Regular velocity fields are closed under real scalar multiplication. -/
theorem IsRegularVelocity.smul {U : (a : 𝒜) → Set (Z a)} {v : (a : 𝒜) → Z a → Z a}
    (c : ℝ) (hv : IsRegularVelocity U v) :
    IsRegularVelocity U (c • v) where
  contDiff a := (hv.contDiff a).const_smul c
  hasCompactSupport a := by
    refine HasCompactSupport.of_support_subset_isCompact (hv.hasCompactSupport a) fun z hz ↦ ?_
    by_contra hnot
    exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
  tsupport_subset a :=
    (tsupport_smul_subset_right (fun _ : Z a ↦ c) (v a)).trans (hv.tsupport_subset a)

/-- The $\mathbb{R}$-submodule of stratified $C^1_c(U_a)$ regular velocity fields
$v : (a : \mathcal{A}) \to Z_a \to Z_a$. -/
def regularVelocitySubmodule (U : (a : 𝒜) → Set (Z a)) :
    Submodule ℝ ((a : 𝒜) → Z a → Z a) where
  carrier := {v | IsRegularVelocity U v}
  zero_mem' := IsRegularVelocity.zero U
  add_mem' hv hw := hv.add hw
  smul_mem' c _ hv := IsRegularVelocity.smul c hv

/-- Definitional carrier of `regularVelocitySubmodule`. -/
lemma regularVelocitySubmodule_def (U : (a : 𝒜) → Set (Z a)) :
    (regularVelocitySubmodule U : Set ((a : 𝒜) → Z a → Z a)) = {v | IsRegularVelocity U v} := rfl

/-- Membership characterization for `regularVelocitySubmodule`. -/
@[simp, grind =]
theorem mem_regularVelocitySubmodule_iff
    {U : (a : 𝒜) → Set (Z a)} {v : (a : 𝒜) → Z a → Z a} :
    v ∈ regularVelocitySubmodule U ↔ IsRegularVelocity U v := Iff.rfl

end RegularVelocityAlgebra

section StratumGradLp

variable {𝒜 : Type*} {Z : 𝒜 → Type*}
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, InnerProductSpace ℝ (Z a)]
  [∀ a, FiniteDimensional ℝ (Z a)] [∀ a, MeasurableSpace (Z a)]

/-- Concrete $L^2(P_0)$ stratified spatial gradient
$(\nabla_z \psi(a, \cdot))_{a \in \mathcal{A}} \in
\bigoplus_{a \in \mathcal{A}} L^2(P_0^{(a)}; Z_a)$ of a regular efficient influence function
$\psi$. -/
def stratumGradLp {U : (a : 𝒜) → Set (Z a)} {P₀ : Measure ((a : 𝒜) × Z a)}
    {ψ : ((a : 𝒜) × Z a) → ℝ} (hψ : IsRegularEIF U P₀ ψ) :
    PiLp 2 (fun a : 𝒜 ↦ Lp (Z a) 2 (stratumMeasure P₀ a)) :=
  WithLp.toLp 2 (fun a ↦ (hψ.memLp_stratumGrad a).toLp (stratumGrad ψ a))

/-- Definitional unfolding of `stratumGradLp`. -/
lemma stratumGradLp_def {U : (a : 𝒜) → Set (Z a)} {P₀ : Measure ((a : 𝒜) × Z a)}
    {ψ : ((a : 𝒜) × Z a) → ℝ} (hψ : IsRegularEIF U P₀ ψ) :
    stratumGradLp hψ =
      WithLp.toLp 2 (fun a ↦ (hψ.memLp_stratumGrad a).toLp (stratumGrad ψ a)) := rfl

/-- Stratum component evaluation of `stratumGradLp`. -/
@[simp, grind =]
theorem stratumGradLp_apply {U : (a : 𝒜) → Set (Z a)} {P₀ : Measure ((a : 𝒜) × Z a)}
    {ψ : ((a : 𝒜) × Z a) → ℝ} (hψ : IsRegularEIF U P₀ ψ) (a : 𝒜) :
    stratumGradLp hψ a = (hψ.memLp_stratumGrad a).toLp (stratumGrad ψ a) := rfl

end StratumGradLp

section StratifiedEfficiency

variable {𝒜 : Type*} [Fintype 𝒜] {Z : 𝒜 → Type*}
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, InnerProductSpace ℝ (Z a)]
  [∀ a, FiniteDimensional ℝ (Z a)] [∀ a, MeasurableSpace (Z a)] [∀ a, BorelSpace (Z a)]
  {U : (a : 𝒜) → Set (Z a)} {p : (a : 𝒜) → Z a → ℝ}
  {P₀ : Measure ((a : 𝒜) × Z a)}

/-- Every component `v a` of a regular velocity field belongs to $L^2$ of the stratum measure
`stratumMeasure P₀ a`. -/
theorem memLp_velocity_stratum {v : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀) (hv : IsRegularVelocity U v) (a : 𝒜) :
    MemLp (v a) 2 (stratumMeasure P₀ a) := by
  have := hP.isProbabilityMeasure
  have hle : (stratumMeasure P₀ a).map (Sigma.mk a) ≤ P₀ := by
    conv_rhs => rw [hP.measure_eq]
    simp_rw [← hP.stratumMeasure_eq]
    exact Finset.single_le_sum
      (fun b _ ↦ Measure.zero_le ((stratumMeasure P₀ b).map (Sigma.mk b)))
      (Finset.mem_univ a)
  have hσ : Measurable (Sigma.mk a : Z a → (b : 𝒜) × Z b) :=
    fun _ hs ↦ (MeasurableSpace.measurableSet_iInf.mp hs) a
  have : IsFiniteMeasure (stratumMeasure P₀ a) := ⟨by
    rw [← preimage_univ (f := Sigma.mk a), ← Measure.map_apply hσ MeasurableSet.univ]
    exact (hle univ).trans_lt (measure_lt_top P₀ univ)⟩
  obtain ⟨C, hC⟩ :=
    (hv.contDiff a).continuous.norm.bddAbove_range_of_hasCompactSupport
      (hv.hasCompactSupport a).norm
  exact MemLp.of_bound (hv.contDiff a).continuous.aestronglyMeasurable C
    (Eventually.of_forall fun z ↦ hC ⟨z, rfl⟩)

/-- Concrete $L^2(P_0)$ embedding
$(v_a)_{a \in \mathcal{A}} \in \bigoplus_{a \in \mathcal{A}} L^2(P_0^{(a)}; Z_a)$ of a regular
velocity field $v$. -/
def velocityStratumLp {v : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀) (hv : IsRegularVelocity U v) :
    PiLp 2 (fun a : 𝒜 ↦ Lp (Z a) 2 (stratumMeasure P₀ a)) :=
  WithLp.toLp 2 (fun a ↦ (memLp_velocity_stratum hP hv a).toLp (v a))

/-- Definitional unfolding of `velocityStratumLp`. -/
lemma velocityStratumLp_def {v : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀) (hv : IsRegularVelocity U v) :
    velocityStratumLp hP hv =
      WithLp.toLp 2 (fun a ↦ (memLp_velocity_stratum hP hv a).toLp (v a)) := rfl

/-- Stratum component evaluation of `velocityStratumLp`. -/
@[simp, grind =]
theorem velocityStratumLp_apply {v : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀) (hv : IsRegularVelocity U v) (a : 𝒜) :
    velocityStratumLp hP hv a = (memLp_velocity_stratum hP hv a).toLp (v a) := rfl

/-- The Hilbert inner product of `stratumGradLp hψ` and `velocityStratumLp hP hv` equals the sum of
stratum gradient-velocity expectations $\sum_a \int \langle \nabla_z \psi(a, z), v_a(z) \rangle
\, \mathrm{d}P_0^{(a)}(z)$. -/
theorem inner_stratumGradLp_velocityStratumLp {ψ : ((a : 𝒜) × Z a) → ℝ}
    {v : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀) (hψ : IsRegularEIF U P₀ ψ)
    (hv : IsRegularVelocity U v) :
    inner ℝ (stratumGradLp hψ) (velocityStratumLp hP hv) =
      ∑ a : 𝒜, ∫ z, inner ℝ (stratumGrad ψ a z) (v a z) ∂(stratumMeasure P₀ a) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [stratumGradLp_apply, velocityStratumLp_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hψ.memLp_stratumGrad a).coeFn_toLp,
    (memLp_velocity_stratum hP hv a).coeFn_toLp] with z hz1 hz2
  rw [hz1, hz2]

/-- Integration-by-parts Hilbert pairing identity
$\langle \nabla \psi, v \rangle_{L^2(P_0)} = \langle \psi, g_v \rangle_{L^2(P_0)}$ between
`stratumGradLp` and `transportScoreLp`. -/
theorem inner_stratumGradLp_eq_inner_transportScoreLp {ψ : ((a : 𝒜) × Z a) → ℝ}
    {v : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀) (hψ : IsRegularEIF U P₀ ψ)
    (hv : IsRegularVelocity U v) :
    have := hP.isProbabilityMeasure
    inner ℝ (stratumGradLp hψ) (velocityStratumLp hP hv) =
      inner ℝ (hψ.memLp.toLp ψ) (transportScoreLp hP hv) := by
  rw [inner_stratumGradLp_velocityStratumLp hP hψ hv,
    ← integral_mul_transportScore_eq_sum_stratum hP hψ hv, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ.memLp.coeFn_toLp, coeFn_transportScoreLp hP hv] with o h1 h2
  simp [h1, h2, mul_comm]

private lemma transportScore_add_of_regular {v w : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀)
    (hv : IsRegularVelocity U v) (hw : IsRegularVelocity U w)
    (o : (a : 𝒜) × Z a) :
    transportScore p (v + w) o = transportScore p v o + transportScore p w o := by
  rcases o with ⟨a, z⟩
  let fv : Z a → Z a := fun y ↦ p a y • v a y
  let fw : Z a → Z a := fun y ↦ p a y • w a y
  have hdv : DifferentiableAt ℝ fv z :=
    (contDiff_flux_of_regular (hP.isOpen a) (hP.contDiffOn a) (hv.contDiff a)
      (hv.tsupport_subset a)).differentiable one_ne_zero z
  have hdw : DifferentiableAt ℝ fw z :=
    (contDiff_flux_of_regular (hP.isOpen a) (hP.contDiffOn a) (hw.contDiff a)
      (hw.tsupport_subset a)).differentiable one_ne_zero z
  have hfd : fderiv ℝ (fun y ↦ p a y • (v + w) a y) z = fderiv ℝ fv z + fderiv ℝ fw z := by
    have heq : (fun y ↦ p a y • (v + w) a y) = fun y ↦ fv y + fw y := by
      ext y
      simp [fv, fw, smul_add]
    rw [heq]
    exact (hdv.hasFDerivAt.add hdw.hasFDerivAt).fderiv
  rw [transportScore_mk, transportScore_mk, transportScore_mk,
    spatialDiv_def, spatialDiv_def, spatialDiv_def, hfd,
    ContinuousLinearMap.toLinearMap_add, map_add]
  ring

private lemma transportScore_smul_of_regular {v : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀) (c : ℝ) (hv : IsRegularVelocity U v)
    (o : (a : 𝒜) × Z a) :
    transportScore p (c • v) o = c * transportScore p v o := by
  rcases o with ⟨a, z⟩
  let fv : Z a → Z a := fun y ↦ p a y • v a y
  have hdv : DifferentiableAt ℝ fv z :=
    (contDiff_flux_of_regular (hP.isOpen a) (hP.contDiffOn a) (hv.contDiff a)
      (hv.tsupport_subset a)).differentiable one_ne_zero z
  have hfd : fderiv ℝ (fun y ↦ p a y • (c • v) a y) z = c • fderiv ℝ fv z := by
    have heq : (fun y ↦ p a y • (c • v) a y) = fun y ↦ c • fv y := by
      ext y
      dsimp only [fv, Pi.smul_apply]
      rw [smul_comm]
    rw [heq]
    exact (hdv.hasFDerivAt.const_smul c).fderiv
  rw [transportScore_mk, transportScore_mk, spatialDiv_def, spatialDiv_def, hfd,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]
  ring

/-- Additivity of `transportScoreLp` on regular velocity fields. -/
theorem transportScoreLp_add {v w : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀)
    (hv : IsRegularVelocity U v) (hw : IsRegularVelocity U w) :
    transportScoreLp hP (hv.add hw) = transportScoreLp hP hv + transportScoreLp hP hw := by
  apply Lp.ext
  filter_upwards [coeFn_transportScoreLp hP (hv.add hw),
    Lp.coeFn_add (transportScoreLp hP hv) (transportScoreLp hP hw),
    coeFn_transportScoreLp hP hv, coeFn_transportScoreLp hP hw] with o h1 hadd h2 h3
  rw [h1, hadd, Pi.add_apply, h2, h3, transportScore_add_of_regular hP hv hw o]

/-- Scalar homogeneity of `transportScoreLp` on regular velocity fields. -/
theorem transportScoreLp_smul {v : (a : 𝒜) → Z a → Z a}
    (hP : IsStratifiedC1Density U p P₀) (c : ℝ) (hv : IsRegularVelocity U v) :
    transportScoreLp hP (IsRegularVelocity.smul c hv) = c • transportScoreLp hP hv := by
  apply Lp.ext
  filter_upwards [coeFn_transportScoreLp hP (IsRegularVelocity.smul c hv),
    Lp.coeFn_smul c (transportScoreLp hP hv),
    coeFn_transportScoreLp hP hv] with o h1 hsm h2
  rw [h1, hsm, Pi.smul_apply, h2, smul_eq_mul, transportScore_smul_of_regular hP c hv o]

/-- Continuity-equation score operator $\Phi : v \mapsto g_v$ as an $\mathbb{R}$-linear map from
`regularVelocitySubmodule U` into $L^2(P_0)$. -/
def transportScoreLinearMap (hP : IsStratifiedC1Density U p P₀) :
    regularVelocitySubmodule U →ₗ[ℝ] Lp ℝ 2 P₀ where
  toFun v := transportScoreLp hP v.2
  map_add' v w := transportScoreLp_add hP v.2 w.2
  map_smul' c v := transportScoreLp_smul hP c v.2

/-- Definitional unfolding of `transportScoreLinearMap`. -/
lemma transportScoreLinearMap_def (hP : IsStratifiedC1Density U p P₀)
    (v : regularVelocitySubmodule U) :
    transportScoreLinearMap hP v = transportScoreLp hP v.2 := rfl

/-- Evaluation of `transportScoreLinearMap` on a regular velocity field. -/
@[simp, grind =]
theorem transportScoreLinearMap_apply (hP : IsStratifiedC1Density U p P₀)
    (v : regularVelocitySubmodule U) :
    transportScoreLinearMap hP v = transportScoreLp hP v.2 := rfl

/-- **Semiparametric efficiency Rayleigh bound for stratified transport scores**: for a class
$\mathcal{T}$ of regular stratified velocity fields on a $C^1$ baseline density $(U, p, P_0)$, a
regular EIF $\psi$, and a closed subspace $M = \overline{\Phi(\mathcal{T})} \subseteq L^2(P_0)$
equal to the closure of the induced continuity-equation scores, the supremum squared
gradient-velocity pairing-to-Fisher ratio equals the score-subspace Rayleigh supremum over
$g \in M \setminus \{0\}$, which equals $\|\Pi_M \psi\|_{L^2(P_0)}^2$ and is bounded above by the
Hájek–Le Cam variance $\|\psi\|_{L^2(P_0)}^2$. -/
theorem efficiencyRayleigh_transportScore_eq_norm_starProjection_sq
    {ψ : ((a : 𝒜) × Z a) → ℝ}
    (hP : IsStratifiedC1Density U p P₀) (hψ : IsRegularEIF U P₀ ψ)
    (T : Set ((a : 𝒜) → Z a → Z a)) (hT : ∀ v ∈ T, IsRegularVelocity U v)
    (M : Submodule ℝ (Lp ℝ 2 P₀)) (hM_closed : IsClosed (M : Set (Lp ℝ 2 P₀)))
    (hM_eq : (M : Set (Lp ℝ 2 P₀)) =
      closure {g | ∃ (v : (a : 𝒜) → Z a → Z a) (hv : v ∈ T),
        g = transportScoreLp hP (hT v hv)}) :
    have : IsProbabilityMeasure P₀ := hP.isProbabilityMeasure
    have : CompleteSpace M := hM_closed.completeSpace_coe
    sSup {r : ℝ | ∃ (v : (a : 𝒜) → Z a → Z a) (hv : v ∈ T),
        transportScoreLp hP (hT v hv) ≠ 0 ∧
        r = (inner ℝ (stratumGradLp hψ) (velocityStratumLp hP (hT v hv))) ^ 2 /
          ‖transportScoreLp hP (hT v hv)‖ ^ 2} =
      sSup ((fun g : Lp ℝ 2 P₀ ↦ (inner ℝ (hψ.memLp.toLp ψ) g) ^ 2 / ‖g‖ ^ 2) ''
        {g ∈ (M : Set (Lp ℝ 2 P₀)) | g ≠ 0}) ∧
    sSup ((fun g : Lp ℝ 2 P₀ ↦ (inner ℝ (hψ.memLp.toLp ψ) g) ^ 2 / ‖g‖ ^ 2) ''
        {g ∈ (M : Set (Lp ℝ 2 P₀)) | g ≠ 0}) =
      ‖M.starProjection (hψ.memLp.toLp ψ)‖ ^ 2 ∧
    ‖M.starProjection (hψ.memLp.toLp ψ)‖ ^ 2 ≤ ‖hψ.memLp.toLp ψ‖ ^ 2 := by
  let Φ : {v : (a : 𝒜) → Z a → Z a // v ∈ T} → Lp ℝ 2 P₀ :=
    fun u ↦ transportScoreLp hP (hT u.1 u.2)
  let L : {v : (a : 𝒜) → Z a → Z a // v ∈ T} → ℝ :=
    fun u ↦ inner ℝ (stratumGradLp hψ) (velocityStratumLp hP (hT u.1 u.2))
  have himg : Φ '' Set.univ =
      {g | ∃ (v : (a : 𝒜) → Z a → Z a) (hv : v ∈ T), g = transportScoreLp hP (hT v hv)} := by
    ext g
    simp only [Φ, Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨v, hv, hg⟩ ↦ ⟨v, hv, hg.symm⟩, fun ⟨v, hv, hg⟩ ↦ ⟨v, hv, hg.symm⟩⟩
  have hray_set :
      {r : ℝ | ∃ (v : (a : 𝒜) → Z a → Z a) (hv : v ∈ T),
        transportScoreLp hP (hT v hv) ≠ 0 ∧
        r = (inner ℝ (stratumGradLp hψ) (velocityStratumLp hP (hT v hv))) ^ 2 /
          ‖transportScoreLp hP (hT v hv)‖ ^ 2} =
      (fun u ↦ (L u) ^ 2 / ‖Φ u‖ ^ 2) '' {u ∈ (Set.univ : Set {v // v ∈ T}) | Φ u ≠ 0} := by
    ext r
    simp only [Φ, L, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨v, hv, hne, hr⟩ ↦ ⟨v, hv, hne, hr.symm⟩,
      fun ⟨v, hv, hne, hr⟩ ↦ ⟨v, hv, hne, hr.symm⟩⟩
  have h1 : sSup ((fun u ↦ (L u) ^ 2 / ‖Φ u‖ ^ 2) ''
      {u ∈ (Set.univ : Set {v // v ∈ T}) | Φ u ≠ 0}) =
      ‖M.starProjection (hψ.memLp.toLp ψ)‖ ^ 2 :=
    efficiencyRayleigh_eq_norm_starProjection_sq Set.univ Φ L (hψ.memLp.toLp ψ)
      (fun u _ ↦ inner_stratumGradLp_eq_inner_transportScoreLp hP hψ (hT u.1 u.2))
      M hM_closed (hM_eq.trans (congrArg closure himg.symm))
  have h2 := scoreRayleigh_eq_norm_starProjection_sq M hM_closed (hψ.memLp.toLp ψ)
  refine ⟨?_, h2, norm_starProjection_sq_le M hM_closed (hψ.memLp.toLp ψ)⟩
  rw [hray_set, h1, h2]

/-- **Submodule specialization of the semiparametric efficiency Rayleigh bound**: for any linear
subspace $T_0$ of `regularVelocitySubmodule U`, the closed score subspace
$M = \overline{\Phi(T_0)} \le L^2(P_0)$ is canonically constructed as
`(T₀.map (transportScoreLinearMap hP)).topologicalClosure` with no external closure hypotheses. -/
theorem efficiencyRayleigh_velocitySubmodule
    {ψ : ((a : 𝒜) × Z a) → ℝ}
    (hP : IsStratifiedC1Density U p P₀) (hψ : IsRegularEIF U P₀ ψ)
    (T₀ : Submodule ℝ (regularVelocitySubmodule U)) :
    let M : Submodule ℝ (Lp ℝ 2 P₀) :=
      (T₀.map (transportScoreLinearMap hP)).topologicalClosure
    have : IsProbabilityMeasure P₀ := hP.isProbabilityMeasure
    have : CompleteSpace M :=
      (T₀.map (transportScoreLinearMap hP)).isClosed_topologicalClosure.completeSpace_coe
    sSup ((fun u : regularVelocitySubmodule U ↦
        (inner ℝ (stratumGradLp hψ) (velocityStratumLp hP u.2)) ^ 2 /
          ‖transportScoreLinearMap hP u‖ ^ 2) ''
        {u ∈ (T₀ : Set (regularVelocitySubmodule U)) |
          transportScoreLinearMap hP u ≠ 0}) =
      sSup ((fun g : Lp ℝ 2 P₀ ↦ (inner ℝ (hψ.memLp.toLp ψ) g) ^ 2 / ‖g‖ ^ 2) ''
        {g ∈ (M : Set (Lp ℝ 2 P₀)) | g ≠ 0}) ∧
    sSup ((fun g : Lp ℝ 2 P₀ ↦ (inner ℝ (hψ.memLp.toLp ψ) g) ^ 2 / ‖g‖ ^ 2) ''
        {g ∈ (M : Set (Lp ℝ 2 P₀)) | g ≠ 0}) =
      ‖M.starProjection (hψ.memLp.toLp ψ)‖ ^ 2 ∧
    ‖M.starProjection (hψ.memLp.toLp ψ)‖ ^ 2 ≤ ‖hψ.memLp.toLp ψ‖ ^ 2 := by
  let M : Submodule ℝ (Lp ℝ 2 P₀) :=
    (T₀.map (transportScoreLinearMap hP)).topologicalClosure
  have hM_closed : IsClosed (M : Set (Lp ℝ 2 P₀)) :=
    (T₀.map (transportScoreLinearMap hP)).isClosed_topologicalClosure
  have hM_eq : (M : Set (Lp ℝ 2 P₀)) =
      closure (transportScoreLinearMap hP '' (T₀ : Set (regularVelocitySubmodule U))) := by
    rw [Submodule.topologicalClosure_coe]
    exact congrArg closure (by ext x; simp)
  have h1 := efficiencyRayleigh_eq_norm_starProjection_sq
    (T₀ : Set (regularVelocitySubmodule U)) (transportScoreLinearMap hP)
    (fun u ↦ inner ℝ (stratumGradLp hψ) (velocityStratumLp hP u.2))
    (hψ.memLp.toLp ψ)
    (fun u _ ↦ inner_stratumGradLp_eq_inner_transportScoreLp hP hψ u.2)
    M hM_closed hM_eq
  have h2 := scoreRayleigh_eq_norm_starProjection_sq M hM_closed (hψ.memLp.toLp ψ)
  exact ⟨h1.trans h2.symm, h2, norm_starProjection_sq_le M hM_closed (hψ.memLp.toLp ψ)⟩

end StratifiedEfficiency

/-- **Oscillatory variance-versus-sensitivity separation**: on $U = (0, 1) \subseteq \mathbb{R}$
with uniform baseline density $p = \mathbf{1}_{(0, 1)}$, there exists a zero-mean $C^1$ EIF
$\psi$ with unit variance $\int \psi^2\,dP_0 = 1$ (so semiparametric efficiency variance
equals $1$) while the unrestricted gradient energy $\int \psi'^2\,dP_0$ exceeds any prescribed
bound $M$. -/
theorem exists_unit_variance_arbitrary_gradient_energy (M : ℝ) :
    ∃ (U : Unit → Set ℝ) (p : Unit → ℝ → ℝ) (P₀ : Measure ((_ : Unit) × ℝ))
      (ψ : ((_ : Unit) × ℝ) → ℝ),
      IsStratifiedC1Density U p P₀ ∧
      IsRegularEIF U P₀ ψ ∧
      ∫ o, ψ o ^ 2 ∂P₀ = 1 ∧
      M < ∑ a : Unit, ∫ z, ‖stratumGrad ψ a z‖ ^ 2 ∂(stratumMeasure P₀ a) := by
  let U : Unit → Set ℝ := fun _ ↦ Ioo (0 : ℝ) 1
  let p : Unit → ℝ → ℝ := fun _ ↦ (Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1)
  let μ₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let mk : ℝ → (_ : Unit) × ℝ := fun z ↦ ⟨(), z⟩
  have hmk_inj : Function.Injective mk := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  have hσ_meas : Measurable mk := fun s hs ↦ (MeasurableSpace.measurableSet_iInf.mp hs) ()
  let σ₀ : MeasurableEmbedding mk :=
    { injective := hmk_inj
      measurable := hσ_meas
      measurableSet_image' := fun {s} hs ↦ by
        refine MeasurableSpace.measurableSet_iInf.mpr fun ⟨⟩ ↦ ?_
        change MeasurableSet (mk ⁻¹' (mk '' s))
        rwa [Set.preimage_image_eq s hmk_inj] }
  let P₀ : Measure ((_ : Unit) × ℝ) := ∑ a : Unit, μ₀.map (Sigma.mk a)
  have hwd_eq : (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun z ↦ ENNReal.ofReal (p () z)) =
      μ₀ := by
    ext s hs
    rw [withDensity_apply _ hs, Measure.restrict_restrict hs, Set.inter_comm s (Ioo (0 : ℝ) 1)]
    have h1 : ∀ z ∈ Ioo (0 : ℝ) 1 ∩ s, ENNReal.ofReal (p () z) = 1 := fun z hz ↦ by
      simp [p, hz.1]
    rw [setLIntegral_congr_fun (measurableSet_Ioo.inter hs) h1, setLIntegral_one,
      Measure.restrict_apply hs, Set.inter_comm]
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num
  have hP₀_prob : IsProbabilityMeasure P₀ := by
    refine ⟨?_⟩
    simp only [P₀, Fintype.univ_punit, Finset.sum_singleton]
    rw [Measure.map_apply σ₀.measurable MeasurableSet.univ, preimage_univ, measure_univ]
  have hP : IsStratifiedC1Density U p P₀ := by
    refine ⟨fun _ ↦ isOpen_Ioo, fun _ z hz ↦ ?_, fun _ z hz ↦ ?_, fun _ ↦ ?_, ?_, hP₀_prob⟩
    · have hz' : z ∈ Ioo (0 : ℝ) 1 := hz
      simp [p, hz']
    · have hz' : z ∉ Ioo (0 : ℝ) 1 := hz
      simp [p, hz']
    · refine (contDiffOn_const (c := (1 : ℝ))).congr fun z hz ↦ ?_
      have hz' : z ∈ Ioo (0 : ℝ) 1 := hz
      change (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) z = 1
      rw [Set.indicator_of_mem hz']
    · simp only [P₀, Fintype.univ_punit, Finset.sum_singleton]
      have heq0 : (volume.restrict (U ())).withDensity (fun z ↦ ENNReal.ofReal (p () z)) = μ₀ :=
        hwd_eq
      rw [heq0]
  obtain ⟨k, hk0, hk_gt⟩ : ∃ k : ℕ, k ≠ 0 ∧ M < 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (max M 0)
    refine ⟨n + 1, Nat.succ_ne_zero n, ?_⟩
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hk_ge : (1 : ℝ) ≤ (n + 1 : ℕ) := by norm_cast; omega
    have hn_ge : M < (n + 1 : ℕ) := by
      have h1 : M ≤ max M 0 := le_max_left M 0
      have h2 : (n : ℝ) < (n + 1 : ℕ) := by norm_cast; omega
      linarith
    have h12 : (4 * Real.pi ^ 2 : ℝ) ≥ 36 := by nlinarith
    nlinarith [sq_nonneg ((n + 1 : ℕ) : ℝ)]
  let ω : ℝ := 2 * Real.pi * (k : ℝ)
  let ψ : ((_ : Unit) × ℝ) → ℝ := fun o ↦ √2 * Real.sin (ω * o.2)
  have hω_ne : ω ≠ 0 := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    positivity
  have hint_eq_iv (f : ℝ → ℝ) : ∫ z, f z ∂μ₀ = ∫ z in (0 : ℝ)..1, f z := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hint_sin : ∫ z, Real.sin (ω * z) ∂μ₀ = 0 := by
    rw [hint_eq_iv]
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -Real.cos (ω * t) / ω) (Real.sin (ω * x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ ω * t) ω x := by
        simpa using (hasDerivAt_id x).const_mul ω
      have h2 := ((Real.hasDerivAt_cos (ω * x)).comp x h1).neg.div_const ω
      refine h2.congr_deriv ?_
      field_simp [hω_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    have hcos : Real.cos ω = 1 := by
      simpa [ω, mul_comm, mul_assoc] using Real.cos_nat_mul_two_pi k
    simp only [mul_one, mul_zero, Real.cos_zero]
    rw [hcos]
    ring
  have hint_cos_sq : ∫ z, Real.cos (ω * z) ^ 2 ∂μ₀ = 1 / 2 := by
    rw [hint_eq_iv]
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t / 2 + Real.sin (2 * ω * t) / (4 * ω))
          (Real.cos (ω * x) ^ 2) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) x := by
        simpa using (hasDerivAt_id x).div_const 2
      have h2 : HasDerivAt (fun t : ℝ ↦ 2 * ω * t) (2 * ω) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * ω)
      have h3 := ((Real.hasDerivAt_sin (2 * ω * x)).comp x h2).div_const (4 * ω)
      refine (h1.add h3).congr_deriv ?_
      have hcos2 : Real.cos (2 * ω * x) = 2 * Real.cos (ω * x) ^ 2 - 1 := by
        rw [show 2 * ω * x = 2 * (ω * x) by ring, Real.cos_two_mul]
      rw [hcos2]
      field_simp [hω_ne]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable
        0 1)]
    have hsin : Real.sin (2 * ω) = 0 := by
      have heq : 2 * ω = 0 + ((2 * k : ℕ) : ℝ) * (2 * Real.pi) := by
        push_cast [ω]; ring
      rw [heq, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    simp only [mul_one, mul_zero, Real.sin_zero]
    rw [hsin]
    ring
  have hint_sin_sq : ∫ z, Real.sin (ω * z) ^ 2 ∂μ₀ = 1 / 2 := by
    have htrig : (fun z : ℝ ↦ Real.sin (ω * z) ^ 2) = fun z ↦ 1 - Real.cos (ω * z) ^ 2 := by
      ext z
      linarith [Real.sin_sq_add_cos_sq (ω * z)]
    have hcos_int : Integrable (fun z : ℝ ↦ Real.cos (ω * z) ^ 2) μ₀ := by
      refine IntegrableOn.mono_set ?_ Ioo_subset_Icc_self
      exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow
        2).continuousOn.integrableOn_Icc
    rw [htrig, integral_sub (integrable_const 1) hcos_int,
      integral_const, probReal_univ, one_smul, hint_cos_sq]
    norm_num
  have hstratum_eq : stratumMeasure P₀ () = μ₀ := by
    rw [hP.stratumMeasure_eq (), hwd_eq]
  have hψ_meas : Measurable ψ := by
    refine Measurable.const_mul (Real.continuous_sin.measurable.comp
      (measurable_const.mul ?_)) _
    intro s hs
    exact MeasurableSpace.measurableSet_iInf.mpr fun ⟨⟩ ↦ hs
  have hψ_lp : MemLp ψ 2 P₀ := by
    refine MemLp.of_bound hψ_meas.aestronglyMeasurable √2 (Eventually.of_forall fun ⟨⟨⟩, z⟩ ↦ ?_)
    rw [Real.norm_eq_abs]
    change |√2 * Real.sin (ω * z)| ≤ √2
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)
  have hψ_mean : ∫ o, ψ o ∂P₀ = 0 := by
    rw [hP.integral_eq_sum_stratum (hψ_lp.integrable one_le_two),
      Fintype.univ_punit, Finset.sum_singleton, hstratum_eq]
    change ∫ z, √2 * Real.sin (ω * z) ∂μ₀ = 0
    rw [integral_const_mul, hint_sin, mul_zero]
  have hgrad_ψ (z : ℝ) : stratumGrad ψ () z = √2 * ω * Real.cos (ω * z) := by
    rw [stratumGrad_apply]
    have hd : HasDerivAt (fun w : ℝ ↦ √2 * Real.sin (ω * w)) (√2 * ω * Real.cos (ω * z)) z := by
      have h1 : HasDerivAt (fun w : ℝ ↦ ω * w) ω z := by
        simpa using (hasDerivAt_id z).const_mul ω
      have h2 := ((Real.hasDerivAt_sin (ω * z)).comp z h1).const_mul √2
      have hval : √2 * (Real.cos (ω * z) * ω) = √2 * ω * Real.cos (ω * z) := by ring
      rwa [hval] at h2
    rw [gradient_eq_deriv', hd.deriv]
  have hψ_reg : IsRegularEIF U P₀ ψ := by
    refine ⟨hψ_lp, hψ_mean, fun ⟨⟩ ↦ ?_, fun ⟨⟩ ↦ ?_⟩
    · exact ((contDiff_const (c := √2)).mul
        (Real.contDiff_sin.comp ((contDiff_const (c := ω)).mul contDiff_id))).contDiffOn
    · rw [hstratum_eq]
      have hmeas : Measurable (stratumGrad ψ ()) := by
        rw [show stratumGrad ψ () = fun z ↦ √2 * ω * Real.cos (ω * z) from funext hgrad_ψ]
        exact (measurable_const.mul (Real.continuous_cos.measurable.comp
          (measurable_const.mul measurable_id)))
      refine MemLp.of_bound hmeas.aestronglyMeasurable (√2 * |ω|) (Eventually.of_forall fun z ↦ ?_)
      rw [hgrad_ψ z, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg 2) (abs_nonneg ω))
        (Real.abs_cos_le_one _)
  have hvar_one : ∫ o, ψ o ^ 2 ∂P₀ = 1 := by
    have hsq_int : Integrable (fun o : (_ : Unit) × ℝ ↦ ψ o ^ 2) P₀ :=
      (memLp_two_iff_integrable_sq hψ_lp.aestronglyMeasurable).mp hψ_lp
    rw [hP.integral_eq_sum_stratum hsq_int, Fintype.univ_punit, Finset.sum_singleton, hstratum_eq]
    have heq : (fun z : ℝ ↦ ψ ⟨(), z⟩ ^ 2) = fun z ↦ 2 * Real.sin (ω * z) ^ 2 := by
      ext z
      dsimp [ψ]
      rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [heq, integral_const_mul, hint_sin_sq]
    norm_num
  have hgrad_energy : (∑ a : Unit, ∫ z, ‖stratumGrad ψ a z‖ ^ 2 ∂(stratumMeasure P₀ a)) =
      4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by
    rw [Fintype.univ_punit, Finset.sum_singleton, hstratum_eq]
    have heq : (fun z : ℝ ↦ ‖stratumGrad ψ () z‖ ^ 2) =
        fun z ↦ 2 * ω ^ 2 * Real.cos (ω * z) ^ 2 := by
      ext z
      rw [hgrad_ψ z, Real.norm_eq_abs, sq_abs]
      calc (√2 * ω * Real.cos (ω * z)) ^ 2 = (√2) ^ 2 * ω ^ 2 * Real.cos (ω * z) ^ 2 := by ring
        _ = 2 * ω ^ 2 * Real.cos (ω * z) ^ 2 := by rw [Real.sq_sqrt zero_le_two]
    rw [heq, integral_const_mul, hint_cos_sq]
    dsimp [ω]
    ring
  refine ⟨U, p, P₀, ψ, hP, hψ_reg, hvar_one, ?_⟩
  rwa [hgrad_energy]

end EfficiencyRayleigh

end Papers.arxiv_2606_04276
