module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "Smoothness of the
   survival probability in models with a random environment: the annuity and mixed cases",
   arXiv:2608.06565, https://arxiv.org/abs/2608.06565. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.AffineResolvent.KilledDiffusion
public import Papers.arxiv_2608_06565.Renewal

/-!
# Resolvent Representation and First-Order Smoothness of Survival Probability

This module connects the exponentially killed integral representation of `survivalProb` from
`Papers.arxiv_2608_06565.Renewal` with the killed-diffusion resolvent identity from
`PaperLib.Probability.Diffusion.AffineResolvent.KilledDiffusion`, establishing under standard
Lean axioms:

1. **Regime resolvent regularity and ODE inversion**: specializations of the $C^1$, $C^2$,
   differential-operator inversion, derivative, jump, and zero-boundary lemmas for
   `affineResolventOp` at the regime parameters `(env.a i, env.c i, env.sigma i,
   totalEventRate env i)`.
2. **Coupling bounds and jump integrability**: uniform bounds on
   `couplingOperator m.env m.survivalProb i` and integrability of the jump and Green integrands.
3. **Exact integral representation and $C^1(0, \infty)$ smoothness**:
   `survivalProb_eq_affineResolventOp`, `contDiffOn_one_survivalProb`, `continuousOn_survivalProb`,
   `continuousAt_survivalProb`, `hasDerivAt_survivalProb`, and conditional $C^2$/IDE/jump bridges
   for arbitrary drift signs and jump distributions.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_06565

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### 1. Regime Resolvent Regularity and ODE Inversion -/

section RegimeResolvent

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The regime resolvent operator maps bounded a.e.-strongly-measurable functions on `(0, ∞)`
into `C^1(0, ∞)`. -/
theorem contDiffOn_one_resolvent (env : RegimeEnv E) (i : E) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M) :
    ContDiffOn ℝ 1
      (affineResolventOp (env.a i) (env.c i) (env.sigma i) (totalEventRate env i) f)
      (Ioi 0) :=
  contDiffOn_one_affineResolventOp (env.a i) (env.c i) (env.sigma i) (totalEventRate env i)
    (env.sigma_pos i) (totalEventRate_pos env i) hf_meas hf_bdd

/-- The regime resolvent operator maps bounded continuous functions on `(0, ∞)` into
`C^2(0, ∞)`. -/
theorem contDiffOn_two_resolvent (env : RegimeEnv E) (i : E) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioi 0))
    (hf_bdd : ∃ M : ℝ, ∀ v ∈ Ioi (0 : ℝ), |f v| ≤ M) :
    ContDiffOn ℝ 2
      (affineResolventOp (env.a i) (env.c i) (env.sigma i) (totalEventRate env i) f)
      (Ioi 0) :=
  contDiffOn_two_affineResolventOp (env.a i) (env.c i) (env.sigma i) (totalEventRate env i)
    (env.sigma_pos i) (totalEventRate_pos env i) hf_cont hf_bdd

/-- Exact ODE inversion `(L_i^0 - λ̃_i) K_i[f](u) = -f(u)` on `(0, ∞)` for bounded continuous
`f` on `(0, ∞)`. -/
theorem affineDiffOp_resolvent_eq (env : RegimeEnv E) (i : E) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioi 0))
    (hf_bdd : ∃ M : ℝ, ∀ v ∈ Ioi (0 : ℝ), |f v| ≤ M) {u : ℝ} (hu : 0 < u) :
    affineDiffOp (env.a i) (env.c i) (env.sigma i)
        (affineResolventOp (env.a i) (env.c i) (env.sigma i) (totalEventRate env i) f) u -
      totalEventRate env i *
        affineResolventOp (env.a i) (env.c i) (env.sigma i) (totalEventRate env i) f u =
      -f u :=
  affineDiffOp_affineResolventOp (env.a i) (env.c i) (env.sigma i) (totalEventRate env i)
    (env.sigma_pos i) (totalEventRate_pos env i) hf_cont hf_bdd hu

/-- Pointwise ODE inversion `(L_i^0 - λ̃_i) K_i[f](u) = -f(u)` at any `u > 0` where bounded
a.e.-strongly-measurable `f` is continuous. -/
theorem affineDiffOp_resolvent_at (env : RegimeEnv E) (i : E) {u : ℝ} (hu : 0 < u)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M)
    (hf_cont : ContinuousAt f u) :
    affineDiffOp (env.a i) (env.c i) (env.sigma i)
        (affineResolventOp (env.a i) (env.c i) (env.sigma i) (totalEventRate env i) f) u -
      totalEventRate env i *
        affineResolventOp (env.a i) (env.c i) (env.sigma i) (totalEventRate env i) f u =
      -f u :=
  affineDiffOp_affineResolventOp_at (env.a i) (env.c i) (env.sigma i) (totalEventRate env i)
    (env.sigma_pos i) (totalEventRate_pos env i) hu hf_meas hf_bdd hf_cont

/-- Pointwise differentiability and explicit derivative formula for the regime resolvent at `u > 0`
for any bounded a.e.-strongly-measurable `f` on `(0, ∞)`. -/
theorem hasDerivAt_resolvent (env : RegimeEnv E) (i : E) {u : ℝ} (hu : 0 < u) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M) :
    HasDerivAt
      (affineResolventOp (env.a i) (env.c i) (env.sigma i) (totalEventRate env i) f)
      (deriv (affineEigenDown (env.a i) (env.c i) (env.sigma i) (totalEventRate env i)) u *
          (∫ v in Ioo (0 : ℝ) u,
            affineEigenUp (env.a i) (env.c i) (env.sigma i) (totalEventRate env i) v *
              f v * affineSpeedWeight (env.a i) (env.c i) (env.sigma i)
              (totalEventRate env i) v) +
        deriv (affineEigenUp (env.a i) (env.c i) (env.sigma i) (totalEventRate env i)) u *
          (∫ v in Ioi u,
            affineEigenDown (env.a i) (env.c i) (env.sigma i) (totalEventRate env i) v *
              f v * affineSpeedWeight (env.a i) (env.c i) (env.sigma i)
              (totalEventRate env i) v)) u :=
  hasDerivAt_affineResolventOp (env.a i) (env.c i) (env.sigma i) (totalEventRate env i)
    (env.sigma_pos i) (totalEventRate_pos env i) hu hf_meas hf_bdd

end RegimeResolvent

/-! ### 2. Coupling Bounds and Jump Integrability -/

section CouplingAndJumpIntegrability

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [MeasurableSpace Ω]

/-- Integrability of the jump-convolution integrand for `m.survivalProb i` against
`m.env.jumpDist i`. -/
theorem integrable_jumpIntegrand_survivalProb (m : RandomEnvModel E Ω) (i : E) (u : ℝ) :
    Integrable
      (fun z ↦ Set.indicator {z : ℝ | 0 < u + z} (fun z ↦ m.survivalProb i (u + z)) z)
      (m.env.jumpDist i) := by
  have : IsProbabilityMeasure (m.env.jumpDist i) := m.env.isProb_jumpDist i
  refine Integrable.of_bound (((m.measurable_survivalProb i).comp
    (measurable_const.add measurable_id)).indicator (measurableSet_lt measurable_const
      (measurable_const.add measurable_id))).aestronglyMeasurable
    1 (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : 0 < u + z
  · rw [Set.indicator_of_mem hz, Real.norm_eq_abs,
      abs_of_nonneg (m.bounds_survivalProb i (u + z)).1]
    exact (m.bounds_survivalProb i (u + z)).2
  · rw [Set.indicator_of_notMem hz, norm_zero]; exact zero_le_one

/-- Integrability of `m.survivalProb i` with respect to `m.env.jumpDist i`. -/
theorem integrable_survivalProb_jumpDist (m : RandomEnvModel E Ω) (i : E) :
    Integrable (m.survivalProb i) (m.env.jumpDist i) := by
  have : IsProbabilityMeasure (m.env.jumpDist i) := m.env.isProb_jumpDist i
  refine Integrable.of_bound (m.measurable_survivalProb i).aestronglyMeasurable 1
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (m.bounds_survivalProb i z).1]
  exact (m.bounds_survivalProb i z).2

/-- Integrability of `m.survivalProb i` on `(0, ∞)` with respect to `m.env.jumpDist i`. -/
theorem integrableOn_survivalProb_jumpDist (m : RandomEnvModel E Ω) (i : E) :
    IntegrableOn (m.survivalProb i) (Ioi 0) (m.env.jumpDist i) :=
  (integrable_survivalProb_jumpDist m i).integrableOn

/-- Global two-sided bounds `0 ≤ H_i(Φ)(u) ≤ λ̃_i` on `ℝ` for the coupling operator applied to
`m.survivalProb`. -/
theorem bounds_couplingOperator_survivalProb (m : RandomEnvModel E Ω) (i : E) (u : ℝ) :
    0 ≤ couplingOperator m.env m.survivalProb i u ∧
      couplingOperator m.env m.survivalProb i u ≤ totalEventRate m.env i := by
  have : IsProbabilityMeasure (m.env.jumpDist i) := m.env.isProb_jumpDist i
  rw [couplingOperator_apply, totalEventRate_eq_sum]
  refine ⟨add_nonneg (Finset.sum_nonneg fun j hj ↦ mul_nonneg
      (m.env.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hj).symm)
      (m.bounds_survivalProb j u).1) (mul_nonneg (m.env.alpha_pos i).le
      (jumpConvolutionTerm_nonneg (fun x _ ↦ (m.bounds_survivalProb i x).1)
        (m.env.jumpDist i) u)),
    add_le_add (Finset.sum_le_sum fun j hj ↦ by
      have hq := m.env.isMarkovGenerator.offDiag (Finset.ne_of_mem_erase hj).symm
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (m.bounds_survivalProb j u).2 hq) ?_⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (jumpConvolutionTerm_le_one (fun x _ ↦ (m.bounds_survivalProb i x).2) (m.env.jumpDist i) u)
    (m.env.alpha_pos i).le

/-- Explicit absolute bound `|H_i(Φ)(u)| ≤ λ̃_i` for every `u : ℝ`. -/
theorem abs_couplingOperator_survivalProb_le (m : RandomEnvModel E Ω) (i : E) (u : ℝ) :
    |couplingOperator m.env m.survivalProb i u| ≤ totalEventRate m.env i := by
  have hb := bounds_couplingOperator_survivalProb m i u
  rw [abs_of_nonneg hb.1]
  exact hb.2

/-- Uniform boundedness of `couplingOperator m.env m.survivalProb i` on `(0, ∞)`. -/
theorem bounded_couplingOperator_survivalProb (m : RandomEnvModel E Ω) (i : E) :
    ∃ M : ℝ, ∀ v ∈ Ioi (0 : ℝ), |couplingOperator m.env m.survivalProb i v| ≤ M :=
  ⟨totalEventRate m.env i, fun v _ ↦ abs_couplingOperator_survivalProb_le m i v⟩

/-- A.e.-boundedness of `couplingOperator m.env m.survivalProb i` on `(0, ∞)`. -/
theorem ae_abs_couplingOperator_survivalProb_le (m : RandomEnvModel E Ω) (i : E) :
    ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |couplingOperator m.env m.survivalProb i v| ≤ M :=
  ⟨totalEventRate m.env i, Eventually.of_forall (abs_couplingOperator_survivalProb_le m i)⟩

/-- A.e. strong measurability of `couplingOperator m.env m.survivalProb i` on `(0, ∞)`. -/
theorem aestronglyMeasurable_couplingOperator_survivalProb (m : RandomEnvModel E Ω) (i : E) :
    AEStronglyMeasurable (couplingOperator m.env m.survivalProb i) (volume.restrict (Ioi 0)) :=
  (measurable_couplingOperator m i).aestronglyMeasurable.restrict

/-- Integrability on `(0, ∞)` of the regime Green kernel multiplied by `H_i(Φ)`. -/
theorem integrableOn_greenKernel_couplingOperator (m : RandomEnvModel E Ω) (i : E) {u : ℝ}
    (hu : 0 < u) :
    IntegrableOn (fun v ↦
      affineGreenKernel (m.env.a i) (m.env.c i) (m.env.sigma i) (totalEventRate m.env i) u v *
        couplingOperator m.env m.survivalProb i v) (Ioi 0) :=
  integrableOn_affineGreenKernel_mul (m.env.a i) (m.env.c i) (m.env.sigma i)
    (totalEventRate m.env i) (m.env.sigma_pos i) (totalEventRate_pos m.env i) hu
    (aestronglyMeasurable_couplingOperator_survivalProb m i)
    (ae_abs_couplingOperator_survivalProb_le m i)

end CouplingAndJumpIntegrability

/-! ### 3. Resolvent Representation and First-Order Smoothness of Survival Probability -/

section SurvivalRepresentation

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [MeasurableSpace Ω]

/-- Exact integral representation `Φ_i(u) = K_i[H_i(Φ)](u)` for all `u > 0`, arbitrary drift
`c_i : ℝ`, and arbitrary jump distribution `F_i`. -/
theorem survivalProb_eq_affineResolventOp (m : RandomEnvModel E Ω) (i : E) {u : ℝ} (hu : 0 < u) :
    m.survivalProb i u =
      affineResolventOp (m.env.a i) (m.env.c i) (m.env.sigma i) (totalEventRate m.env i)
        (couplingOperator m.env m.survivalProb i) u := by
  have : IsProbabilityMeasure m.P := m.isProb
  rw [survivalProb_eq_integral_killed_coupling m i hu]
  exact integral_killed_affineDiffusionPath_eq_affineResolventOp m.hW m.W_cont m.W_zero
    (m.env.sigma_pos i) (totalEventRate_pos m.env i) hu (measurable_couplingOperator m i)
    (bounded_couplingOperator_survivalProb m i)

/-- Local equality of `m.survivalProb i` and `K_i[H_i(Φ)]` on a neighborhood of any `u > 0`. -/
theorem eventuallyEq_survivalProb_resolvent (m : RandomEnvModel E Ω) (i : E) {u : ℝ}
    (hu : 0 < u) :
    m.survivalProb i =ᶠ[𝓝 u]
      affineResolventOp (m.env.a i) (m.env.c i) (m.env.sigma i) (totalEventRate m.env i)
        (couplingOperator m.env m.survivalProb i) :=
  Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun _ hx ↦
    survivalProb_eq_affineResolventOp m i hx

/-- First-order smoothness `Φ_i ∈ C^1(0, ∞)` for every regime `i` under arbitrary drift `c_i` and
arbitrary jump distribution `F_i`. -/
theorem contDiffOn_one_survivalProb (m : RandomEnvModel E Ω) (i : E) :
    ContDiffOn ℝ 1 (m.survivalProb i) (Ioi 0) :=
  (contDiffOn_one_resolvent m.env i (aestronglyMeasurable_couplingOperator_survivalProb m i)
    (ae_abs_couplingOperator_survivalProb_le m i)).congr fun _ hu ↦
    survivalProb_eq_affineResolventOp m i hu

/-- Continuity of `m.survivalProb i` on `(0, ∞)`. -/
theorem continuousOn_survivalProb (m : RandomEnvModel E Ω) (i : E) :
    ContinuousOn (m.survivalProb i) (Ioi 0) :=
  (contDiffOn_one_survivalProb m i).continuousOn

/-- Pointwise continuity of `m.survivalProb i` at every `u > 0`. -/
theorem continuousAt_survivalProb (m : RandomEnvModel E Ω) (i : E) {u : ℝ} (hu : 0 < u) :
    ContinuousAt (m.survivalProb i) u :=
  (continuousOn_survivalProb m i).continuousAt (isOpen_Ioi.mem_nhds hu)

/-- Pointwise differentiability and explicit derivative formula for `m.survivalProb i` at `u > 0`.
-/
theorem hasDerivAt_survivalProb (m : RandomEnvModel E Ω) (i : E) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (m.survivalProb i)
      (deriv (affineEigenDown (m.env.a i) (m.env.c i) (m.env.sigma i)
          (totalEventRate m.env i)) u *
          (∫ v in Ioo (0 : ℝ) u,
            affineEigenUp (m.env.a i) (m.env.c i) (m.env.sigma i) (totalEventRate m.env i) v *
              couplingOperator m.env m.survivalProb i v *
              affineSpeedWeight (m.env.a i) (m.env.c i) (m.env.sigma i)
                (totalEventRate m.env i) v) +
        deriv (affineEigenUp (m.env.a i) (m.env.c i) (m.env.sigma i)
            (totalEventRate m.env i)) u *
          (∫ v in Ioi u,
            affineEigenDown (m.env.a i) (m.env.c i) (m.env.sigma i) (totalEventRate m.env i) v *
              couplingOperator m.env m.survivalProb i v *
              affineSpeedWeight (m.env.a i) (m.env.c i) (m.env.sigma i)
                (totalEventRate m.env i) v)) u :=
  (hasDerivAt_resolvent m.env i hu (aestronglyMeasurable_couplingOperator_survivalProb m i)
    (ae_abs_couplingOperator_survivalProb_le m i)).congr_of_eventuallyEq
    (eventuallyEq_survivalProb_resolvent m i hu)

/-- Pointwise differentiability of `m.survivalProb i` at every `u > 0`. -/
theorem differentiableAt_survivalProb (m : RandomEnvModel E Ω) (i : E) {u : ℝ} (hu : 0 < u) :
    DifferentiableAt ℝ (m.survivalProb i) u :=
  (hasDerivAt_survivalProb m i hu).differentiableAt

/-- Identification of the first derivative of `m.survivalProb i` with the resolvent derivative at
every `u > 0`. -/
theorem deriv_survivalProb_eq_resolvent (m : RandomEnvModel E Ω) (i : E) {u : ℝ} (hu : 0 < u) :
    deriv (m.survivalProb i) u =
      deriv (affineResolventOp (m.env.a i) (m.env.c i) (m.env.sigma i) (totalEventRate m.env i)
        (couplingOperator m.env m.survivalProb i)) u :=
  (eventuallyEq_survivalProb_resolvent m i hu).deriv_eq

/-- Identification of the second derivative of `m.survivalProb i` with the resolvent second
derivative at every `u > 0`. -/
theorem secondDeriv_survivalProb_eq_resolvent (m : RandomEnvModel E Ω) (i : E) {u : ℝ}
    (hu : 0 < u) :
    deriv (deriv (m.survivalProb i)) u =
      deriv (deriv (affineResolventOp (m.env.a i) (m.env.c i) (m.env.sigma i)
        (totalEventRate m.env i) (couplingOperator m.env m.survivalProb i))) u :=
  (eventuallyEq_survivalProb_resolvent m i hu).deriv.deriv_eq

/-- Conditional `C^2(0, ∞)` regularity of `m.survivalProb i` whenever `H_i(Φ)` is continuous on
`(0, ∞)`. -/
theorem contDiffOn_two_survivalProb_of_continuousOn (m : RandomEnvModel E Ω) (i : E)
    (hH_cont : ContinuousOn (couplingOperator m.env m.survivalProb i) (Ioi 0)) :
    ContDiffOn ℝ 2 (m.survivalProb i) (Ioi 0) :=
  (contDiffOn_two_resolvent m.env i hH_cont
    (bounded_couplingOperator_survivalProb m i)).congr fun _ hu ↦
    survivalProb_eq_affineResolventOp m i hu

/-- Pointwise integro-differential equation `(L_i^0 - λ̃_i) Φ_i(u) = -H_i(Φ)(u)` at any `u > 0`
where `H_i(Φ)` is continuous. -/
theorem affineDiffOp_survivalProb_eq_of_continuousAt (m : RandomEnvModel E Ω) (i : E) {u : ℝ}
    (hu : 0 < u) (hH_cont : ContinuousAt (couplingOperator m.env m.survivalProb i) u) :
    affineDiffOp (m.env.a i) (m.env.c i) (m.env.sigma i) (m.survivalProb i) u -
      totalEventRate m.env i * m.survivalProb i u =
      -couplingOperator m.env m.survivalProb i u := by
  rw [affineDiffOp_apply, secondDeriv_survivalProb_eq_resolvent m i hu,
    deriv_survivalProb_eq_resolvent m i hu, survivalProb_eq_affineResolventOp m i hu]
  have hode := affineDiffOp_resolvent_at m.env i hu
    (aestronglyMeasurable_couplingOperator_survivalProb m i)
    (ae_abs_couplingOperator_survivalProb_le m i) hH_cont
  rwa [affineDiffOp_apply] at hode

/-- Global integro-differential equation `(L_i^0 - λ̃_i) Φ_i(u) = -H_i(Φ)(u)` on `(0, ∞)` whenever
`H_i(Φ)` is continuous on `(0, ∞)`. -/
theorem affineDiffOp_survivalProb_eq_of_continuousOn (m : RandomEnvModel E Ω) (i : E)
    (hH_cont : ContinuousOn (couplingOperator m.env m.survivalProb i) (Ioi 0)) {u : ℝ}
    (hu : 0 < u) :
    affineDiffOp (m.env.a i) (m.env.c i) (m.env.sigma i) (m.survivalProb i) u -
      totalEventRate m.env i * m.survivalProb i u =
      -couplingOperator m.env m.survivalProb i u :=
  affineDiffOp_survivalProb_eq_of_continuousAt m i hu
    (hH_cont.continuousAt (isOpen_Ioi.mem_nhds hu))

/-- Existence of one-sided second-derivative limits and jump formula for `m.survivalProb i` at
an isolated discontinuity `b > 0` of `H_i(Φ)`. -/
theorem tendsto_secondDeriv_survivalProb_jump (m : RandomEnvModel E Ω) (i : E)
    {b f_left f_right : ℝ} (hb : 0 < b)
    (hH_cont : ∀ᶠ u in 𝓝[≠] b, ContinuousAt (couplingOperator m.env m.survivalProb i) u)
    (hH_left : Tendsto (couplingOperator m.env m.survivalProb i) (𝓝[<] b) (𝓝 f_left))
    (hH_right : Tendsto (couplingOperator m.env m.survivalProb i) (𝓝[>] b) (𝓝 f_right)) :
    ∃ L_left L_right : ℝ,
      Tendsto (deriv (deriv (m.survivalProb i))) (𝓝[<] b) (𝓝 L_left) ∧
      Tendsto (deriv (deriv (m.survivalProb i))) (𝓝[>] b) (𝓝 L_right) ∧
      L_right - L_left = -2 * (f_right - f_left) / (m.env.sigma i ^ 2 * b ^ 2) ∧
      Tendsto (fun h : ℝ ↦
          deriv (deriv (m.survivalProb i)) (b + h) -
            deriv (deriv (m.survivalProb i)) (b - h))
        (𝓝[>] 0) (𝓝 (-2 * (f_right - f_left) / (m.env.sigma i ^ 2 * b ^ 2))) := by
  obtain ⟨hleft, hright, hjmp⟩ := tendsto_secondDeriv_affineResolventOp_jump
    (m.env.a i) (m.env.c i) (m.env.sigma i) (totalEventRate m.env i)
    (m.env.sigma_pos i) (totalEventRate_pos m.env i) hb
    (aestronglyMeasurable_couplingOperator_survivalProb m i)
    (ae_abs_couplingOperator_survivalProb_le m i) hH_cont hH_left hH_right
  refine ⟨_, _,
    hleft.congr' (Filter.eventually_of_mem
      (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show b ∈ Ioi (0 : ℝ) from hb)))
      fun _ hx ↦ (secondDeriv_survivalProb_eq_resolvent m i hx).symm),
    hright.congr' (Filter.eventually_of_mem
      (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show b ∈ Ioi (0 : ℝ) from hb)))
      fun _ hx ↦ (secondDeriv_survivalProb_eq_resolvent m i hx).symm),
    by ring,
    hjmp.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hb) fun h hh ↦ ?_)⟩
  dsimp only
  rw [secondDeriv_survivalProb_eq_resolvent m i (add_pos hb hh.1),
    secondDeriv_survivalProb_eq_resolvent m i (sub_pos.mpr hh.2)]

end SurvivalRepresentation

end Papers.arxiv_2608_06565
