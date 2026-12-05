module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, Luc Brogat-Motte, Silvia
   Villa, Lorenzo Rosasco, "Markov Chain Convergence in Kernel-Induced Geometry",
   arXiv:2610.13916 (v1), https://arxiv.org/abs/2610.13916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.SpectralGapBernstein.MarkovL2
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Papers.arxiv_2610_13916.IntegralProbabilityMetric
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Eigenvector
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Centered Feature Operators, Integral Trace, and Hilbert-Scale Power and Dual Spaces

This module formalizes the operator-theoretic foundations of Section 3.3 (`hilbert_scale.tex`) of
Kachaiev, Brogat-Motte, Villa, and Rosasco (`arXiv:2610.13916v1`): centered feature operators
$\overline{S}_\phi$ and $\overline{L}_\phi = \overline{S}_\phi \overline{S}_\phi^\ast$,
Hilbert--Schmidt and trace identities, Gram congruence invariance, spectral decomposition on
$\mathcal{G} = \ker(\overline{L}_\phi)^\perp = \overline{\mathrm{Ran}(\overline{L}_\phi)}$, the
positive power spaces $\mathcal{E}_\alpha$ (`CenteredPowerSpace`) with polar range lift
`featureInPowerSpace`, and the negative-order completions $\mathcal{E}_{-\alpha}$
(`CenteredDualScale`) with conjugated contraction and $\alpha \downarrow 0$ spectral-gap recovery.

## Main declarations

- `centeredFeature`, `mmd_centeredFeature`, `centeredFeatureOp`, `coeFn_centeredFeatureOp`,
  `adjoint_centeredFeatureOp_apply`.
- `centeredIntegralOp`, `isHilbertSchmidt_centeredFeatureOp`,
  `sq_hilbertSchmidtNorm_centeredFeatureOp`, `nuclearENorm_centeredIntegralOp_lt_top`,
  `operatorTrace_centeredIntegralOp`, `centeredIntegralOp_eq_of_inner_eq`.
- `centeredEffectiveSubspace`, `centeredEffectiveSubspace_eq_topologicalClosure_range`,
  `centeredEffectiveOp`, `exists_eigenbasis_centeredEffectiveSubspace`.
- `centeredEffectiveScaleOp`, `CenteredPowerSpace`, `scaleIsoPos`, `powerSpaceZeroIso`,
  `powerSpaceCongrOfInnerEq`, `centeredPolarIsometry`, `featureInPowerSpace`.
- `CenteredDualScale`, `dualScaleIso`, `exists_conjugatedAdjoint_extension_iff`,
  `tendsto_norm_centeredDualScale_nhdsGT_zero`, `norm_eigenvector_centeredDualScale`,
  `markovSpectralRadius_le_of_dualScale_seq`.

## Source correspondence

- `hilbert_scale.tex:5-103, 298-332`: `\label{eq:centered-feature-operator}`,
  `\label{eq:centered-feature-operator-trace}`, `\label{eq:centered-effective-space}`,
  `\label{eq:centered-feature-spectral-decomposition}`, `\label{eq:centered-hilbert-scale}`,
  `\label{eq:centered-hilbert-scale-norm}`, `\label{eq:centered-dual-scale-norm}`,
  `\label{eq:conjugated-hilbert-scale-gap}`.

-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2610_13916

open MeasureTheory

scoped instance instCompleteSpaceCenteredL2 {X : Type*} [MeasurableSpace X] (π : Measure X)
    [IsFiniteMeasure π] : CompleteSpace (centeredL2 π) := by
  rw [centeredL2_def]; infer_instance

private lemma lp_norm_sq_eq_integral {X : Type*} [MeasurableSpace X] {π : Measure X}
    (g : Lp ℝ 2 π) : ‖g‖ ^ 2 = ∫ x, ‖(g : X → ℝ) x‖ ^ 2 ∂π := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [sq])

private lemma integrable_lp_smul_of_memLp {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {π : Measure X} {ψ : X → H}
    (hψ : MemLp ψ 2 π) (f : Lp ℝ 2 π) : Integrable (fun x ↦ (f : X → ℝ) x • ψ x) π := by
  refine Integrable.mono' (((Lp.memLp f).integrable_norm_pow two_ne_zero |>.add
    (hψ.integrable_norm_pow two_ne_zero)).const_mul (1 / 2 : ℝ))
    ((Lp.aestronglyMeasurable f).smul hψ.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, norm_smul]
  nlinarith [sq_nonneg (‖(f : X → ℝ) x‖ - ‖ψ x‖)]

/-! ### 1. Centered feature map and centered feature operator -/

section CenteredFeature

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Centered feature map $\overline{\phi}(x) := \phi(x) - m_\phi(\pi)$. -/
@[expose]
def centeredFeature (π : Measure X) (ϕ : X → H) (x : X) : H := ϕ x - meanEmbedding ϕ π

theorem centeredFeature_def (π : Measure X) (ϕ : X → H) :
    centeredFeature π ϕ = fun x ↦ ϕ x - meanEmbedding ϕ π := rfl

@[simp, grind =]
theorem centeredFeature_apply (π : Measure X) (ϕ : X → H) (x : X) :
    centeredFeature π ϕ x = ϕ x - meanEmbedding ϕ π := rfl

theorem mmd_centeredFeature [CompleteSpace H] (π : Measure X) {ϕ : X → H}
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable ϕ μ) (hν : Integrable ϕ ν) :
    mmd (centeredFeature π ϕ) μ ν = mmd ϕ μ ν :=
  mmd_sub_const (meanEmbedding ϕ π) hμ hν

theorem memLp_centeredFeature {π : Measure X} [IsProbabilityMeasure π] {ϕ : X → H}
    (hϕ : MemLp ϕ 2 π) : MemLp (centeredFeature π ϕ) 2 π :=
  hϕ.sub (memLp_const (meanEmbedding ϕ π))

theorem integrable_centeredFeature {π : Measure X} [IsProbabilityMeasure π] {ϕ : X → H}
    (hϕ : MemLp ϕ 2 π) : Integrable (centeredFeature π ϕ) π :=
  (memLp_centeredFeature hϕ).integrable one_le_two

@[grind =]
theorem integral_centeredFeature [CompleteSpace H] {π : Measure X} [IsProbabilityMeasure π]
    {ϕ : X → H} (hϕ : MemLp ϕ 2 π) : ∫ x, centeredFeature π ϕ x ∂π = 0 := by
  have hint : Integrable ϕ π := hϕ.integrable one_le_two
  simp [integral_sub hint (integrable_const _), meanEmbedding_def]

theorem integral_norm_centeredFeature_sq [CompleteSpace H] {π : Measure X}
    [IsProbabilityMeasure π] {ϕ : X → H} (hϕ : MemLp ϕ 2 π) :
    ∫ x, ‖centeredFeature π ϕ x‖ ^ 2 ∂π = ∫ x, ‖ϕ x‖ ^ 2 ∂π - ‖meanEmbedding ϕ π‖ ^ 2 := by
  set m : H := meanEmbedding ϕ π
  have hint : Integrable ϕ π := hϕ.integrable one_le_two
  have hsq : Integrable (fun x ↦ ‖ϕ x‖ ^ 2) π := hϕ.integrable_norm_pow two_ne_zero
  have hinn : Integrable (fun x ↦ 2 * ⟪ϕ x, m⟫_ℝ) π := by
    have hcomm : (fun x ↦ 2 * ⟪ϕ x, m⟫_ℝ) = fun x ↦ 2 * (innerSL ℝ m (ϕ x)) := by
      ext x; simp [real_inner_comm]
    rw [hcomm]; exact ((innerSL ℝ m).integrable_comp hint).const_mul 2
  have hdiff : Integrable (fun x ↦ ‖ϕ x‖ ^ 2 - 2 * ⟪ϕ x, m⟫_ℝ) π := hsq.sub hinn
  have hexp : (fun x ↦ ‖centeredFeature π ϕ x‖ ^ 2) =
      fun x ↦ (‖ϕ x‖ ^ 2 - 2 * ⟪ϕ x, m⟫_ℝ) + ‖m‖ ^ 2 := by
    ext x; simpa only [centeredFeature_apply, add_assoc] using norm_sub_sq_real (ϕ x) m
  rw [hexp, integral_add hdiff (integrable_const _), integral_sub hsq hinn,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  have hm : ∫ x, ⟪ϕ x, m⟫_ℝ ∂π = ‖m‖ ^ 2 := by
    have hinner : (fun x ↦ ⟪ϕ x, m⟫_ℝ) = fun x ↦ ⟪m, ϕ x⟫_ℝ := funext fun x ↦ real_inner_comm _ _
    rw [hinner, integral_inner (𝕜 := ℝ) hint m]; exact real_inner_self_eq_norm_sq m
  rw [hm]; ring

theorem integral_norm_centeredFeature_sq_le [CompleteSpace H] {π : Measure X}
    [IsProbabilityMeasure π] {ϕ : X → H} (hϕ : MemLp ϕ 2 π) :
    ∫ x, ‖centeredFeature π ϕ x‖ ^ 2 ∂π ≤ ∫ x, ‖ϕ x‖ ^ 2 ∂π := by
  rw [integral_norm_centeredFeature_sq hϕ]; exact sub_le_self _ (sq_nonneg _)

private lemma memLp_inner_centeredFeature {π : Measure X} [IsProbabilityMeasure π] {ϕ : X → H}
    (hϕ : MemLp ϕ 2 π) (h : H) : MemLp (fun x ↦ ⟪h, centeredFeature π ϕ x⟫_ℝ) 2 π :=
  (innerSL ℝ h).comp_memLp' (memLp_centeredFeature hϕ)

private lemma toLp_inner_mem_centeredL2 [CompleteSpace H] {π : Measure X}
    [IsProbabilityMeasure π] {ϕ : X → H} (hϕ : MemLp ϕ 2 π) (h : H) :
    (memLp_inner_centeredFeature hϕ h).toLp (fun x ↦ ⟪h, centeredFeature π ϕ x⟫_ℝ) ∈
      centeredL2 π := by
  rw [mem_centeredL2_iff, integral_congr_ae (MemLp.coeFn_toLp _),
    integral_inner (𝕜 := ℝ) (integrable_centeredFeature hϕ) h, integral_centeredFeature hϕ,
    inner_zero_right]

/-- Centered feature operator $\overline{S}_\phi : \mathcal{H} \to L_0^2(\pi)$. -/
def centeredFeatureOp [CompleteSpace H] {π : Measure X} [IsProbabilityMeasure π] {ϕ : X → H}
    (hϕ : MemLp ϕ 2 π) : H →L[ℝ] centeredL2 π :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ⟨(memLp_inner_centeredFeature hϕ h).toLp _,
        toLp_inner_mem_centeredL2 hϕ h⟩
      map_add' := fun h₁ h₂ ↦ Subtype.ext <| Lp.ext_iff.mpr <| by
        change (((memLp_inner_centeredFeature hϕ (h₁ + h₂)).toLp _ : Lp ℝ 2 π) : X → ℝ) =ᵐ[π]
          ((((memLp_inner_centeredFeature hϕ h₁).toLp _ +
            (memLp_inner_centeredFeature hϕ h₂).toLp _) : Lp ℝ 2 π) : X → ℝ)
        filter_upwards [MemLp.coeFn_toLp (memLp_inner_centeredFeature hϕ (h₁ + h₂)),
          Lp.coeFn_add ((memLp_inner_centeredFeature hϕ h₁).toLp _)
            ((memLp_inner_centeredFeature hϕ h₂).toLp _),
          MemLp.coeFn_toLp (memLp_inner_centeredFeature hϕ h₁),
          MemLp.coeFn_toLp (memLp_inner_centeredFeature hϕ h₂)] with x hx had hx₁ hx₂
        rw [hx, had, Pi.add_apply, hx₁, hx₂, inner_add_left]
      map_smul' := fun c h ↦ Subtype.ext <| Lp.ext_iff.mpr <| by
        change (((memLp_inner_centeredFeature hϕ (c • h)).toLp _ : Lp ℝ 2 π) : X → ℝ) =ᵐ[π]
          (((c • (memLp_inner_centeredFeature hϕ h).toLp _) : Lp ℝ 2 π) : X → ℝ)
        filter_upwards [MemLp.coeFn_toLp (memLp_inner_centeredFeature hϕ (c • h)),
          Lp.coeFn_smul c ((memLp_inner_centeredFeature hϕ h).toLp _),
          MemLp.coeFn_toLp (memLp_inner_centeredFeature hϕ h)] with x hcx hsm hx
        rw [hcx, hsm, Pi.smul_apply, hx, real_inner_smul_left, smul_eq_mul] }
    (Real.sqrt (∫ x, ‖centeredFeature π ϕ x‖ ^ 2 ∂π))
    fun h ↦ by
      set g : Lp ℝ 2 π := (memLp_inner_centeredFeature hϕ h).toLp _
      have hsq_ψ := (memLp_centeredFeature hϕ).integrable_norm_pow two_ne_zero
      have hsq_g : ‖g‖ ^ 2 ≤ (Real.sqrt (∫ x, ‖centeredFeature π ϕ x‖ ^ 2 ∂π) * ‖h‖) ^ 2 := by
        rw [lp_norm_sq_eq_integral, mul_pow,
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), ← integral_mul_const]
        have hae : (fun x ↦ ‖(g : X → ℝ) x‖ ^ 2) =ᵐ[π]
            fun x ↦ ‖⟪h, centeredFeature π ϕ x⟫_ℝ‖ ^ 2 := by
          filter_upwards [MemLp.coeFn_toLp (memLp_inner_centeredFeature hϕ h)] with x hx; rw [hx]
        rw [integral_congr_ae hae]
        refine integral_mono ((memLp_inner_centeredFeature hϕ h).integrable_norm_pow two_ne_zero)
          (hsq_ψ.mul_const (‖h‖ ^ 2)) fun x ↦ ?_
        have hcs : ‖⟪h, centeredFeature π ϕ x⟫_ℝ‖ ≤ ‖h‖ * ‖centeredFeature π ϕ x‖ := by
          rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm h _
        exact (pow_le_pow_left₀ (norm_nonneg _) hcs 2).trans_eq (by ring)
      exact (sq_le_sq₀ (norm_nonneg g) (by positivity)).mp hsq_g

theorem coeFn_centeredFeatureOp [CompleteSpace H] {π : Measure X} [IsProbabilityMeasure π]
    {ϕ : X → H} (hϕ : MemLp ϕ 2 π) (h : H) :
    (((centeredFeatureOp hϕ h : centeredL2 π) : Lp ℝ 2 π) : X → ℝ) =ᵐ[π]
      fun x ↦ ⟪h, centeredFeature π ϕ x⟫_ℝ := by
  have hcoe : ((centeredFeatureOp hϕ h : centeredL2 π) : Lp ℝ 2 π) =
      (memLp_inner_centeredFeature hϕ h).toLp (fun x ↦ ⟪h, centeredFeature π ϕ x⟫_ℝ) := rfl
  rw [hcoe]
  exact MemLp.coeFn_toLp (memLp_inner_centeredFeature hϕ h)

theorem adjoint_centeredFeatureOp_apply [CompleteSpace H] {π : Measure X}
    [IsProbabilityMeasure π] {ϕ : X → H} (hϕ : MemLp ϕ 2 π) (f : centeredL2 π) :
    (centeredFeatureOp hϕ).adjoint f =
      ∫ x, ((f : Lp ℝ 2 π) : X → ℝ) x • centeredFeature π ϕ x ∂π := by
  apply ext_inner_left ℝ; intro h; rw [adjoint_inner_right]
  change ⟪(centeredFeatureOp hϕ h : Lp ℝ 2 π), (f : Lp ℝ 2 π)⟫_ℝ = _
  rw [L2.inner_def,
    ← integral_inner (𝕜 := ℝ) (integrable_lp_smul_of_memLp (memLp_centeredFeature hϕ) f.1) h]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_centeredFeatureOp hϕ h] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, real_inner_smul_right, mul_comm]

theorem adjoint_centeredFeatureOp_eq_integral_smul [CompleteSpace H] {π : Measure X}
    [IsProbabilityMeasure π] {ϕ : X → H} (hϕ : MemLp ϕ 2 π) (f : centeredL2 π) :
    (centeredFeatureOp hϕ).adjoint f = ∫ x, ((f : Lp ℝ 2 π) : X → ℝ) x • ϕ x ∂π := by
  rw [adjoint_centeredFeatureOp_apply hϕ f]
  have hf_int : Integrable (f.1 : X → ℝ) π := (Lp.memLp f.1).integrable one_le_two
  have hsub : (fun x ↦ (f.1 : X → ℝ) x • centeredFeature π ϕ x) =
      fun x ↦ (f.1 : X → ℝ) x • ϕ x - (f.1 : X → ℝ) x • meanEmbedding ϕ π := by
    ext x; simp [centeredFeature_apply, smul_sub]
  rw [hsub, integral_sub (integrable_lp_smul_of_memLp hϕ f.1) (hf_int.smul_const _),
    integral_smul_const, mem_centeredL2_iff.mp f.2, zero_smul, sub_zero]

end CenteredFeature

/-! ### 2. Centered integral operator, trace formula, Gram congruence, and spectral expansion -/

section CenteredIntegralOp

universe u
variable {X : Type u} {H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {π : Measure X} [IsProbabilityMeasure π] {ϕ : X → H}

/-- Centered integral operator $\overline{L}_\phi := \overline{S}_\phi \overline{S}_\phi^\ast$. -/
@[expose]
def centeredIntegralOp (hϕ : MemLp ϕ 2 π) : centeredL2 π →L[ℝ] centeredL2 π :=
  (centeredFeatureOp hϕ).comp (centeredFeatureOp hϕ).adjoint

theorem centeredIntegralOp_def (hϕ : MemLp ϕ 2 π) :
    centeredIntegralOp hϕ = (centeredFeatureOp hϕ).comp (centeredFeatureOp hϕ).adjoint := rfl

@[simp, grind =]
theorem centeredIntegralOp_apply (hϕ : MemLp ϕ 2 π) (f : centeredL2 π) :
    centeredIntegralOp hϕ f = centeredFeatureOp hϕ ((centeredFeatureOp hϕ).adjoint f) := rfl

theorem inner_centeredIntegralOp_apply (hϕ : MemLp ϕ 2 π) (f g : centeredL2 π) :
    ⟪centeredIntegralOp hϕ f, g⟫_ℝ =
      ⟪(centeredFeatureOp hϕ).adjoint f, (centeredFeatureOp hϕ).adjoint g⟫_ℝ := by
  rw [centeredIntegralOp_apply, ← adjoint_inner_right]

theorem inner_centeredIntegralOp_self (hϕ : MemLp ϕ 2 π) (f : centeredL2 π) :
    ⟪centeredIntegralOp hϕ f, f⟫_ℝ = ‖(centeredFeatureOp hϕ).adjoint f‖ ^ 2 := by
  rw [inner_centeredIntegralOp_apply, real_inner_self_eq_norm_sq]

theorem isSelfAdjoint_centeredIntegralOp (hϕ : MemLp ϕ 2 π) :
    IsSelfAdjoint (centeredIntegralOp hϕ) := by
  rw [isSelfAdjoint_iff', centeredIntegralOp_def, adjoint_comp, adjoint_adjoint]

theorem isPositive_centeredIntegralOp (hϕ : MemLp ϕ 2 π) :
    (centeredIntegralOp hϕ).IsPositive := by
  refine ⟨isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_centeredIntegralOp hϕ), fun f ↦ ?_⟩
  rw [reApplyInnerSelf_apply, RCLike.re_to_real, inner_centeredIntegralOp_self]; exact sq_nonneg _

private lemma countable_of_orthonormal_separable {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] {v : ι → E}
    (hv : Orthonormal ℝ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (1 / 2))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩)
  have hsq : dist (v i) (v j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]; norm_num
  exact ((sq_lt_sq₀ (by norm_num) dist_nonneg).mp (by rw [hsq]; norm_num)).le

private lemma hilbertSchmidtEnergy_centeredFeatureOp (hϕ : MemLp ϕ 2 π) :
    (centeredFeatureOp hϕ).hilbertSchmidtEnergy (exists_hilbertBasis ℝ H).choose_spec.choose =
      ENNReal.ofReal (∫ x, ‖centeredFeature π ϕ x‖ ^ 2 ∂π) := by
  set ψ := centeredFeature π ϕ
  have hψ : MemLp ψ 2 π := memLp_centeredFeature hϕ
  set ψ₀ : X → H := hψ.aestronglyMeasurable.mk ψ
  have hψ₀_sm : StronglyMeasurable ψ₀ := hψ.aestronglyMeasurable.stronglyMeasurable_mk
  have hψ₀_ae : ψ =ᵐ[π] ψ₀ := hψ.aestronglyMeasurable.ae_eq_mk
  let S₀ : Submodule ℝ H := Submodule.span ℝ (Set.range ψ₀)
  let K : Submodule ℝ H := S₀.topologicalClosure
  let _ : CompleteSpace K := (Submodule.isClosed_topologicalClosure S₀).completeSpace_coe
  have _ : TopologicalSpace.SeparableSpace K :=
    ((TopologicalSpace.IsSeparable.span hψ₀_sm.isSeparable_range).closure).separableSpace
  let bK := (exists_hilbertBasis ℝ K).choose_spec.choose
  have _ : Countable (exists_hilbertBasis ℝ K).choose :=
    countable_of_orthonormal_separable bK.orthonormal
  have hψ₀_mem (x : X) : ψ₀ x ∈ K :=
    Submodule.le_topologicalClosure S₀ (Submodule.subset_span ⟨x, rfl⟩)
  set T_K : K →L[ℝ] centeredL2 π := (centeredFeatureOp hϕ).comp K.subtypeL
  have hfac : centeredFeatureOp hϕ = T_K.comp K.orthogonalProjectionOnto := by
    ext1 h; apply Subtype.ext; rw [Lp.ext_iff]
    filter_upwards [coeFn_centeredFeatureOp hϕ h,
      coeFn_centeredFeatureOp hϕ (K.orthogonalProjectionOnto h : H), hψ₀_ae] with x hx₁ hx₂ hxψ
    change (((centeredFeatureOp hϕ h : centeredL2 π) : Lp ℝ 2 π) : X → ℝ) x =
      (((centeredFeatureOp hϕ (K.orthogonalProjectionOnto h : H) : centeredL2 π) :
        Lp ℝ 2 π) : X → ℝ) x
    rw [hx₁, hx₂]; change ⟪h, ψ x⟫_ℝ = ⟪(K.starProjection h : H), ψ x⟫_ℝ; rw [hxψ]
    have hz : ⟪h - K.starProjection h, ψ₀ x⟫_ℝ = 0 := Submodule.inner_left_of_mem_orthogonal
      (hψ₀_mem x) (Submodule.sub_starProjection_mem_orthogonal h)
    linarith [inner_sub_left (𝕜 := ℝ) h (K.starProjection h) (ψ₀ x)]
  have hTK_energy : T_K.hilbertSchmidtEnergy bK = ENNReal.ofReal (∫ x, ‖ψ x‖ ^ 2 ∂π) := by
    rw [hilbertSchmidtEnergy_def]
    have hterm (k : (exists_hilbertBasis ℝ K).choose) : ‖T_K (bK k)‖ₑ ^ 2 =
        ∫⁻ x, ENNReal.ofReal (‖⟪(bK k : K), ⟨ψ₀ x, hψ₀_mem x⟩⟫_ℝ‖ ^ 2) ∂π := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← Submodule.norm_coe (T_K (bK k)),
        lp_norm_sq_eq_integral _,
        ofReal_integral_eq_lintegral_ofReal
          ((Lp.memLp (T_K (bK k)).1).integrable_norm_pow two_ne_zero)
          (.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr_ae ?_
      filter_upwards [coeFn_centeredFeatureOp hϕ (bK k : H), hψ₀_ae] with x hx hxψ
      change ENNReal.ofReal (‖(((centeredFeatureOp hϕ (bK k : H) : centeredL2 π) :
        Lp ℝ 2 π) : X → ℝ) x‖ ^ 2) = _
      rw [hx]; change ENNReal.ofReal (‖⟪(bK k : H), ψ x⟫_ℝ‖ ^ 2) = _; rw [hxψ]; rfl
    simp_rw [hterm]
    have hmeas (k : (exists_hilbertBasis ℝ K).choose) :
        AEMeasurable (fun x ↦ ENNReal.ofReal (‖⟪(bK k : K), ⟨ψ₀ x, hψ₀_mem x⟩⟫_ℝ‖ ^ 2)) π :=
      ((ENNReal.continuous_ofReal.comp
        (((innerSL ℝ (bK k : H)).continuous.norm).pow 2)).comp_stronglyMeasurable
        hψ₀_sm).measurable.aemeasurable
    rw [← lintegral_tsum hmeas]
    have hparseval (x : X) : (∑' k, ENNReal.ofReal (‖⟪(bK k : K), ⟨ψ₀ x, hψ₀_mem x⟩⟫_ℝ‖ ^ 2)) =
        ENNReal.ofReal (‖ψ₀ x‖ ^ 2) := by
      simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [bK.tsum_enorm_sq_inner ⟨ψ₀ x, hψ₀_mem x⟩]; rfl
    simp_rw [hparseval]
    have hcongr : (fun x ↦ ENNReal.ofReal (‖ψ₀ x‖ ^ 2)) =ᵐ[π]
        fun x ↦ ENNReal.ofReal (‖ψ x‖ ^ 2) := by filter_upwards [hψ₀_ae] with x hx; rw [hx]
    rw [lintegral_congr_ae hcongr,
      ← ofReal_integral_eq_lintegral_ofReal (hψ.integrable_norm_pow two_ne_zero)
        (.of_forall fun _ ↦ sq_nonneg _)]
  let bH := (exists_hilbertBasis ℝ H).choose_spec.choose
  let bL := (exists_hilbertBasis ℝ (centeredL2 π)).choose_spec.choose
  rw [← hilbertSchmidtEnergy_adjoint (centeredFeatureOp hϕ) bH bL,
    ← hilbertSchmidtEnergy_adjoint T_K bK bL] at *
  rw [← hTK_energy]
  have hadj : (centeredFeatureOp hϕ).adjoint = K.subtypeL.comp T_K.adjoint := by
    ext1 f; apply ext_inner_left ℝ; intro h
    rw [adjoint_inner_right, hfac, comp_apply, comp_apply]
    change _ = ⟪h, (T_K.adjoint f : H)⟫_ℝ
    have hz : ⟪h - K.starProjection h, (T_K.adjoint f : H)⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (T_K.adjoint f).2
        (Submodule.sub_starProjection_mem_orthogonal h)
    have heq :
        ⟪h, (T_K.adjoint f : H)⟫_ℝ = ⟪(K.orthogonalProjectionOnto h : K), T_K.adjoint f⟫_ℝ := by
      change ⟪h, (T_K.adjoint f : H)⟫_ℝ = ⟪(K.starProjection h : H), (T_K.adjoint f : H)⟫_ℝ
      linarith [inner_sub_left (𝕜 := ℝ) h (K.starProjection h) (T_K.adjoint f : H)]
    rw [heq, adjoint_inner_right]; rfl
  rw [hadj, hilbertSchmidtEnergy_def, hilbertSchmidtEnergy_def]
  exact tsum_congr fun _ ↦ rfl

theorem isHilbertSchmidt_centeredFeatureOp (hϕ : MemLp ϕ 2 π) :
    (centeredFeatureOp hϕ).IsHilbertSchmidt := by
  rw [isHilbertSchmidt_iff, hilbertSchmidtEnergy_centeredFeatureOp hϕ]; exact ENNReal.ofReal_ne_top

theorem sq_hilbertSchmidtNorm_centeredFeatureOp (hϕ : MemLp ϕ 2 π) :
    (centeredFeatureOp hϕ).hilbertSchmidtNorm ^ 2 = ∫ x, ‖centeredFeature π ϕ x‖ ^ 2 ∂π := by
  let bH := (exists_hilbertBasis ℝ H).choose_spec.choose
  rw [(centeredFeatureOp hϕ).sq_hilbertSchmidtNorm bH, hilbertSchmidtEnergy_centeredFeatureOp hϕ,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

theorem nuclearENorm_centeredIntegralOp_lt_top (hϕ : MemLp ϕ 2 π) :
    (centeredIntegralOp hϕ).nuclearENorm < ∞ := by
  have hS := (isHilbertSchmidt_centeredFeatureOp hϕ).adjoint
  simpa only [centeredIntegralOp_def, adjoint_adjoint] using hS.nuclearENorm_adjoint_comp_lt_top hS

theorem operatorTrace_centeredIntegralOp_eq_sq_hilbertSchmidtNorm (hϕ : MemLp ϕ 2 π) :
    (centeredIntegralOp hϕ).operatorTrace = (centeredFeatureOp hϕ).hilbertSchmidtNorm ^ 2 := by
  let bH := (exists_hilbertBasis ℝ H).choose_spec.choose
  let bL := (exists_hilbertBasis ℝ (centeredL2 π)).choose_spec.choose
  have hS := (isHilbertSchmidt_centeredFeatureOp hϕ).adjoint
  have hsum : (centeredIntegralOp hϕ).operatorTrace =
      ∑' i, ‖(centeredFeatureOp hϕ).adjoint (bL i)‖ ^ 2 := by
    rw [operatorTrace_def]; exact tsum_congr fun i ↦ by
      rw [real_inner_comm, inner_centeredIntegralOp_self]
  rw [hsum, hS.tsum_norm_sq_apply bL, (centeredFeatureOp hϕ).adjoint.sq_hilbertSchmidtNorm bL,
    (centeredFeatureOp hϕ).sq_hilbertSchmidtNorm bH,
    hilbertSchmidtEnergy_adjoint (centeredFeatureOp hϕ) bH bL]

theorem operatorTrace_centeredIntegralOp (hϕ : MemLp ϕ 2 π) :
    (centeredIntegralOp hϕ).operatorTrace = ∫ x, ‖centeredFeature π ϕ x‖ ^ 2 ∂π := by
  rw [operatorTrace_centeredIntegralOp_eq_sq_hilbertSchmidtNorm,
    sq_hilbertSchmidtNorm_centeredFeatureOp]

theorem norm_centeredIntegralOp_le (hϕ : MemLp ϕ 2 π) :
    ‖centeredIntegralOp hϕ‖ ≤ ∫ x, ‖centeredFeature π ϕ x‖ ^ 2 ∂π := by
  have hS := (isHilbertSchmidt_centeredFeatureOp hϕ).adjoint
  have hen : ENNReal.ofReal ‖centeredIntegralOp hϕ‖ ≤
      ENNReal.ofReal ((centeredFeatureOp hϕ).adjoint.hilbertSchmidtNorm ^ 2) := by
    rw [ofReal_norm, sq]
    calc ‖centeredIntegralOp hϕ‖ₑ
        ≤ (centeredIntegralOp hϕ).nuclearENorm := enorm_le_nuclearENorm _
      _ ≤ _ := by simpa only [centeredIntegralOp_def, adjoint_adjoint] using
          hS.nuclearENorm_adjoint_comp_le_ofReal hS
  have hle := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hen
  let bH := (exists_hilbertBasis ℝ H).choose_spec.choose
  let bL := (exists_hilbertBasis ℝ (centeredL2 π)).choose_spec.choose
  rwa [(centeredFeatureOp hϕ).adjoint.sq_hilbertSchmidtNorm bL,
    hilbertSchmidtEnergy_adjoint (centeredFeatureOp hϕ) bH bL,
    ← (centeredFeatureOp hϕ).sq_hilbertSchmidtNorm bH,
    sq_hilbertSchmidtNorm_centeredFeatureOp] at hle

theorem norm_centeredIntegralOp_le_sq_of_norm_le (hϕ : MemLp ϕ 2 π) {κ : ℝ}
    (hbdd : ∀ x, ‖ϕ x‖ ≤ κ) : ‖centeredIntegralOp hϕ‖ ≤ κ ^ 2 := by
  refine (norm_centeredIntegralOp_le hϕ).trans ((integral_norm_centeredFeature_sq_le hϕ).trans ?_)
  refine (integral_mono (hϕ.integrable_norm_pow two_ne_zero) (integrable_const (κ ^ 2))
    fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (hbdd x) 2).trans_eq ?_
  simp [probReal_univ]

theorem centeredIntegralOp_eq_of_inner_eq {H₂ : Type*} [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {ϕ₁ : X → H} {ϕ₂ : X → H₂}
    (hϕ₁ : MemLp ϕ₁ 2 π) (hϕ₂ : MemLp ϕ₂ 2 π)
    (hgram : ∀ x y : X, ⟪ϕ₁ x, ϕ₁ y⟫_ℝ = ⟪ϕ₂ x, ϕ₂ y⟫_ℝ) :
    centeredIntegralOp hϕ₁ = centeredIntegralOp hϕ₂ := by
  ext1 f; apply ext_inner_right ℝ; intro g
  rw [inner_centeredIntegralOp_apply, inner_centeredIntegralOp_apply,
    adjoint_centeredFeatureOp_eq_integral_smul hϕ₁ f,
    adjoint_centeredFeatureOp_eq_integral_smul hϕ₁ g,
    adjoint_centeredFeatureOp_eq_integral_smul hϕ₂ f,
    adjoint_centeredFeatureOp_eq_integral_smul hϕ₂ g,
    ← integral_inner (𝕜 := ℝ) (integrable_lp_smul_of_memLp hϕ₁ g.1)
      (∫ x, (f.1 : X → ℝ) x • ϕ₁ x ∂π),
    ← integral_inner (𝕜 := ℝ) (integrable_lp_smul_of_memLp hϕ₂ g.1)
      (∫ x, (f.1 : X → ℝ) x • ϕ₂ x ∂π)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (ϕ₁ y) (∫ x, (f.1 : X → ℝ) x • ϕ₁ x ∂π),
    ← integral_inner (𝕜 := ℝ) (integrable_lp_smul_of_memLp hϕ₁ f.1) (ϕ₁ y),
    real_inner_comm (ϕ₂ y) (∫ x, (f.1 : X → ℝ) x • ϕ₂ x ∂π),
    ← integral_inner (𝕜 := ℝ) (integrable_lp_smul_of_memLp hϕ₂ f.1) (ϕ₂ y)]
  congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_smul_right, real_inner_smul_right, hgram y x]

/-- Effective centered subspace $\mathcal{G} := \ker(\overline{L}_\phi)^\perp$ in
$L_0^2(\pi)$. -/
@[expose]
def centeredEffectiveSubspace (hϕ : MemLp ϕ 2 π) : Submodule ℝ (centeredL2 π) :=
  (LinearMap.ker (centeredIntegralOp hϕ).toLinearMap)ᗮ

theorem centeredEffectiveSubspace_def (hϕ : MemLp ϕ 2 π) :
    centeredEffectiveSubspace hϕ = (LinearMap.ker (centeredIntegralOp hϕ).toLinearMap)ᗮ := rfl

instance instCompleteSpaceCenteredEffectiveSubspace (hϕ : MemLp ϕ 2 π) :
    CompleteSpace (centeredEffectiveSubspace hϕ) := by
  rw [centeredEffectiveSubspace_def]; infer_instance

theorem ker_centeredIntegralOp_eq_ker_adjoint (hϕ : MemLp ϕ 2 π) :
    LinearMap.ker (centeredIntegralOp hϕ).toLinearMap =
      LinearMap.ker (centeredFeatureOp hϕ).adjoint.toLinearMap := by
  ext f; simp only [LinearMap.mem_ker, coe_coe]
  refine ⟨fun hf ↦ ?_, fun hf ↦ by rw [centeredIntegralOp_apply, hf, map_zero]⟩
  have h0 : ‖(centeredFeatureOp hϕ).adjoint f‖ ^ 2 = 0 := by
    rw [← inner_centeredIntegralOp_self, hf, inner_zero_left]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

theorem centeredEffectiveSubspace_eq_topologicalClosure_range (hϕ : MemLp ϕ 2 π) :
    centeredEffectiveSubspace hϕ =
      (LinearMap.range (centeredIntegralOp hϕ).toLinearMap).topologicalClosure := by
  have horth : (LinearMap.range (centeredIntegralOp hϕ).toLinearMap)ᗮ =
      LinearMap.ker (centeredIntegralOp hϕ).toLinearMap := by
    simpa only [(isSelfAdjoint_iff'.mp (isSelfAdjoint_centeredIntegralOp hϕ))] using
      (centeredIntegralOp hϕ).orthogonal_range
  rw [centeredEffectiveSubspace_def, ← horth, Submodule.orthogonal_orthogonal_eq_closure]

theorem centeredFeatureOp_mem_centeredEffectiveSubspace (hϕ : MemLp ϕ 2 π) (h : H) :
    centeredFeatureOp hϕ h ∈ centeredEffectiveSubspace hϕ := by
  rw [centeredEffectiveSubspace_def, ker_centeredIntegralOp_eq_ker_adjoint,
    Submodule.mem_orthogonal]
  intro f hf; rw [LinearMap.mem_ker, coe_coe] at hf
  rw [real_inner_comm, ← adjoint_inner_right, hf, inner_zero_right]

theorem centeredIntegralOp_mem_centeredEffectiveSubspace (hϕ : MemLp ϕ 2 π)
    (f : centeredL2 π) : centeredIntegralOp hϕ f ∈ centeredEffectiveSubspace hϕ :=
  centeredFeatureOp_mem_centeredEffectiveSubspace hϕ _

/-- Restriction of $\overline{L}_\phi$ to its effective subspace $\mathcal{G}$. -/
@[expose]
def centeredEffectiveOp (hϕ : MemLp ϕ 2 π) :
    centeredEffectiveSubspace hϕ →L[ℝ] centeredEffectiveSubspace hϕ :=
  ((centeredIntegralOp hϕ).comp (centeredEffectiveSubspace hϕ).subtypeL).codRestrict
    (centeredEffectiveSubspace hϕ) fun f ↦ centeredIntegralOp_mem_centeredEffectiveSubspace hϕ f.1

@[simp, grind =]
theorem coe_centeredEffectiveOp_apply (hϕ : MemLp ϕ 2 π) (f : centeredEffectiveSubspace hϕ) :
    (centeredEffectiveOp hϕ f : centeredL2 π) = centeredIntegralOp hϕ f.1 := rfl

theorem isSelfAdjoint_centeredEffectiveOp (hϕ : MemLp ϕ 2 π) :
    IsSelfAdjoint (centeredEffectiveOp hϕ) := by
  rw [isSelfAdjoint_iff_isSymmetric]; intro f g
  exact isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_centeredIntegralOp hϕ) f.1 g.1

theorem isPositive_centeredEffectiveOp (hϕ : MemLp ϕ 2 π) :
    (centeredEffectiveOp hϕ).IsPositive := by
  refine ⟨isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_centeredEffectiveOp hϕ), fun f ↦ ?_⟩
  rw [reApplyInnerSelf_apply, RCLike.re_to_real]
  change 0 ≤ ⟪centeredIntegralOp hϕ f.1, f.1⟫_ℝ
  rw [inner_centeredIntegralOp_self]; exact sq_nonneg _

theorem ker_centeredEffectiveOp (hϕ : MemLp ϕ 2 π) :
    LinearMap.ker (centeredEffectiveOp hϕ).toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  exact Subtype.ext (inner_self_eq_zero.mp
    (Submodule.inner_right_of_mem_orthogonal (congrArg Subtype.val hf) f.2))

theorem norm_centeredEffectiveOp_le (hϕ : MemLp ϕ 2 π) :
    ‖centeredEffectiveOp hϕ‖ ≤ ‖centeredIntegralOp hϕ‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun f ↦ (centeredIntegralOp hϕ).le_opNorm f.1

theorem isCompactOperator_centeredIntegralOp (hϕ : MemLp ϕ 2 π) :
    IsCompactOperator (centeredIntegralOp hϕ) :=
  isCompactOperator_of_nuclearENorm_ne_top (nuclearENorm_centeredIntegralOp_lt_top hϕ).ne

theorem isCompactOperator_centeredEffectiveOp (hϕ : MemLp ϕ 2 π) :
    IsCompactOperator (centeredEffectiveOp hϕ) := by
  have heq : centeredEffectiveOp hϕ = (centeredEffectiveSubspace hϕ).orthogonalProjectionOnto.comp
      ((centeredIntegralOp hϕ).comp (centeredEffectiveSubspace hϕ).subtypeL) := by
    ext1 f; apply Subtype.ext
    exact (Submodule.starProjection_eq_self_iff.mpr
      (centeredIntegralOp_mem_centeredEffectiveSubspace hϕ f.1)).symm
  rw [heq]
  exact ((isCompactOperator_centeredIntegralOp hϕ).comp_clm
    (centeredEffectiveSubspace hϕ).subtypeL).clm_comp
    (centeredEffectiveSubspace hϕ).orthogonalProjectionOnto

theorem exists_eigenbasis_centeredEffectiveSubspace (hϕ : MemLp ϕ 2 π) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ (centeredEffectiveSubspace hϕ)) (lam : ι → ℝ),
      Countable ι ∧ (∀ i, 0 < lam i) ∧
        (∀ i, centeredIntegralOp hϕ (b i).1 = lam i • (b i).1) ∧
        ∀ f : centeredL2 π,
          HasSum (fun i ↦ lam i • ⟪f, (b i).1⟫_ℝ • (b i).1) (centeredIntegralOp hϕ f) := by
  have hsymm := isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_centeredEffectiveOp hϕ)
  obtain ⟨s, b, lam, hb_coe, hlam_ne, heig⟩ :=
    (centeredEffectiveOp hϕ).exists_hilbertBasis_forall_hasEigenvector_ne_zero
      (isCompactOperator_centeredEffectiveOp hϕ) hsymm (ker_centeredEffectiveOp hϕ)
  have heig_eq (i : s) : centeredEffectiveOp hϕ (b i) = lam i • b i := by
    simpa only [hb_coe, coe_coe] using (heig i).apply_eq_smul
  have hlam_pos (i : s) : 0 < lam i := by
    have hnn := (isPositive_centeredEffectiveOp hϕ).2 (b i)
    rw [reApplyInnerSelf_apply, RCLike.re_to_real, heig_eq i, real_inner_smul_left,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one] at hnn
    exact lt_of_le_of_ne hnn (hlam_ne i).symm
  have hcount : Countable s := by
    have huniv : (Set.univ : Set s) =
        ⋃ n : ℕ, {i : s | 1 / ((n : ℝ) + 1) ≤ ‖centeredEffectiveOp hϕ (b i)‖} := by
      ext i; simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
      rw [heig_eq i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_of_nonneg (hlam_pos i).le]
      exact Exists.imp (fun _ ↦ le_of_lt) (exists_nat_one_div_lt (hlam_pos i))
    rw [← countable_univ_iff, huniv]
    exact countable_iUnion fun n ↦
      (b.orthonormal.finite_setOf_le_norm_apply (isCompactOperator_centeredEffectiveOp hϕ)
        (by positivity)).countable
  refine ⟨s, b, lam, hcount, hlam_pos, fun i ↦ congrArg Subtype.val (heig_eq i), fun f ↦ ?_⟩
  let P_G := (centeredEffectiveSubspace hϕ).orthogonalProjectionOnto
  have hf_eq : centeredIntegralOp hϕ f = (centeredEffectiveOp hϕ (P_G f)).1 := by
    set u : centeredL2 π := f - (P_G f : centeredL2 π)
    have horth : u ∈ (centeredEffectiveSubspace hϕ)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal f
    rw [centeredEffectiveSubspace_def, Submodule.orthogonal_orthogonal, LinearMap.mem_ker,
      coe_coe] at horth
    have hsub := congrArg (centeredIntegralOp hϕ)
      (sub_add_cancel f (P_G f : centeredL2 π))
    change centeredIntegralOp hϕ (u + (P_G f : centeredL2 π)) = _ at hsub
    rw [map_add, horth, zero_add] at hsub; exact hsub.symm
  have hsum_L2 := ((centeredEffectiveOp hϕ).hasSum_smul_repr_of_apply_eq_smul b lam heig_eq
    (P_G f)).map (centeredEffectiveSubspace hϕ).subtypeL.toAddMonoidHom
    (centeredEffectiveSubspace hϕ).subtypeL.continuous
  rw [hf_eq]; refine hsum_L2.congr_fun fun i ↦ ?_
  have hinn : (b.repr (P_G f) i : ℝ) = ⟪f, (b i).1⟫_ℝ := by
    rw [b.repr_apply_apply, real_inner_comm]
    change ⟪(P_G f : centeredL2 π), (b i).1⟫_ℝ = ⟪f, (b i).1⟫_ℝ
    have hz : ⟪f - (P_G f : centeredL2 π), (b i).1⟫_ℝ = 0 := Submodule.inner_left_of_mem_orthogonal
      (b i).2 (Submodule.sub_starProjection_mem_orthogonal f)
    linarith [inner_sub_left (𝕜 := ℝ) f (P_G f : centeredL2 π) (b i).1]
  change lam i • ⟪f, (b i).1⟫_ℝ • (b i).1 =
    (((centeredEffectiveSubspace hϕ).subtypeL (lam i • (b.repr (P_G f) i : ℝ) • b i)) :
      centeredL2 π)
  rw [hinn]; rfl

end CenteredIntegralOp

/-! ### 3. Power spaces $\mathcal{E}_\alpha$ and dual spaces $\mathcal{E}_{-\alpha}$ -/

section HilbertScale

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {π : Measure X} [IsProbabilityMeasure π] {ϕ : X → H}

private lemma cfc_rpow_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : T.IsPositive) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (cfc (fun t : ℝ ↦ t ^ p) T).comp (cfc (fun t : ℝ ↦ t ^ q) T) =
      cfc (fun t : ℝ ↦ t ^ (p + q)) T := by
  have hsa := hT.isSelfAdjoint
  have hnn := nonneg_iff_isPositive.mpr hT
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [Real.rpow_zero, zero_add]
    change (cfc (1 : ℝ → ℝ) T).comp (cfc (fun t : ℝ ↦ t ^ q) T) = _
    rw [cfc_one ℝ T hsa]; rfl
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simp only [Real.rpow_zero, add_zero]
    change (cfc (fun t : ℝ ↦ t ^ p) T).comp (cfc (1 : ℝ → ℝ) T) = _
    rw [cfc_one ℝ T hsa]; rfl
  change cfc (fun t : ℝ ↦ t ^ p) T * cfc (fun t : ℝ ↦ t ^ q) T = _
  rw [← cfc_mul (fun t : ℝ ↦ t ^ p) (fun t : ℝ ↦ t ^ q) T
    (Real.continuous_rpow_const hp).continuousOn (Real.continuous_rpow_const hq).continuousOn]
  refine cfc_congr fun t ht ↦ ?_
  rcases eq_or_lt_of_le (spectrum_nonneg_of_nonneg hnn ht) with rfl | ht_pos
  · rw [Real.zero_rpow hp_pos.ne', Real.zero_rpow (add_pos hp_pos hq_pos).ne', zero_mul]
  · exact (Real.rpow_add ht_pos p q).symm

private lemma cfc_rpow_natCast {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : T.IsPositive) (n : ℕ) :
    cfc (fun t : ℝ ↦ t ^ (n : ℝ)) T = T ^ n := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, Real.rpow_zero, pow_zero]
    exact cfc_one ℝ T hT.isSelfAdjoint
  | succ n ih =>
    rw [Nat.cast_succ, ← cfc_rpow_comp hT (Nat.cast_nonneg n) zero_le_one]
    have h1 : cfc (fun t : ℝ ↦ t ^ (1 : ℝ)) T = T := by
      simpa only [Real.rpow_one] using cfc_id' ℝ T hT.isSelfAdjoint
    rw [ih, h1, pow_succ]; rfl

/-- Positive fractional power $\overline{L}_\phi^{\max(\alpha, 0)/2}$ acting on $\mathcal{G}$. -/
@[expose]
def centeredEffectiveScaleOp (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    centeredEffectiveSubspace hϕ →L[ℝ] centeredEffectiveSubspace hϕ :=
  cfc (fun t : ℝ ↦ t ^ (max α 0 / 2)) (centeredEffectiveOp hϕ)

theorem centeredEffectiveScaleOp_def (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    centeredEffectiveScaleOp hϕ α =
      cfc (fun t : ℝ ↦ t ^ (max α 0 / 2)) (centeredEffectiveOp hϕ) := rfl

theorem centeredEffectiveScaleOp_of_nonpos (hϕ : MemLp ϕ 2 π) {α : ℝ} (hα : α ≤ 0) :
    centeredEffectiveScaleOp hϕ α = ContinuousLinearMap.id ℝ (centeredEffectiveSubspace hϕ) := by
  rw [centeredEffectiveScaleOp_def, max_eq_right hα, zero_div]
  simp only [Real.rpow_zero]
  exact cfc_one ℝ (centeredEffectiveOp hϕ) (isSelfAdjoint_centeredEffectiveOp hϕ)

@[simp, grind =]
theorem centeredEffectiveScaleOp_zero (hϕ : MemLp ϕ 2 π) :
    centeredEffectiveScaleOp hϕ 0 = ContinuousLinearMap.id ℝ (centeredEffectiveSubspace hϕ) :=
  centeredEffectiveScaleOp_of_nonpos hϕ le_rfl

theorem centeredEffectiveScaleOp_two (hϕ : MemLp ϕ 2 π) :
    centeredEffectiveScaleOp hϕ 2 = centeredEffectiveOp hϕ := by
  rw [centeredEffectiveScaleOp_def, max_eq_left (by norm_num : (0 : ℝ) ≤ 2), div_self two_ne_zero]
  simpa only [Real.rpow_one] using cfc_id' ℝ (centeredEffectiveOp hϕ)
    (isSelfAdjoint_centeredEffectiveOp hϕ)

theorem centeredEffectiveScaleOp_comp (hϕ : MemLp ϕ 2 π) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (centeredEffectiveScaleOp hϕ α).comp (centeredEffectiveScaleOp hϕ β) =
      centeredEffectiveScaleOp hϕ (α + β) := by
  rw [centeredEffectiveScaleOp_def, centeredEffectiveScaleOp_def, centeredEffectiveScaleOp_def,
    max_eq_left hα, max_eq_left hβ, max_eq_left (add_nonneg hα hβ), add_div]
  exact cfc_rpow_comp (isPositive_centeredEffectiveOp hϕ) (by positivity) (by positivity)

theorem isPositive_centeredEffectiveScaleOp (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    (centeredEffectiveScaleOp hϕ α).IsPositive := by
  rw [← nonneg_iff_isPositive, centeredEffectiveScaleOp_def]
  have hnn := nonneg_iff_isPositive.mpr (isPositive_centeredEffectiveOp hϕ)
  exact cfc_nonneg fun t ht ↦ Real.rpow_nonneg (spectrum_nonneg_of_nonneg hnn ht) _

theorem isSelfAdjoint_centeredEffectiveScaleOp (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    IsSelfAdjoint (centeredEffectiveScaleOp hϕ α) :=
  (isPositive_centeredEffectiveScaleOp hϕ α).isSelfAdjoint

theorem injective_centeredEffectiveScaleOp (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    Function.Injective (centeredEffectiveScaleOp hϕ α) := by
  by_cases hα : α ≤ 0
  · rw [centeredEffectiveScaleOp_of_nonpos hϕ hα]; exact Function.injective_id
  · push Not at hα
    set p : ℝ := max α 0 / 2
    have hp : 0 < p := by positivity
    let N : ℕ := ⌈p⌉₊
    have hfac : (centeredEffectiveOp hϕ) ^ N =
        (cfc (fun t : ℝ ↦ t ^ ((N : ℝ) - p)) (centeredEffectiveOp hϕ)).comp
          (centeredEffectiveScaleOp hϕ α) := by
      rw [← cfc_rpow_natCast (isPositive_centeredEffectiveOp hϕ) N, centeredEffectiveScaleOp_def,
        cfc_rpow_comp (isPositive_centeredEffectiveOp hϕ) (sub_nonneg.mpr (Nat.le_ceil p)) hp.le,
        sub_add_cancel]
    have hinj_L := LinearMap.ker_eq_bot.mp (ker_centeredEffectiveOp hϕ)
    have hinj_pow : ∀ k : ℕ, Function.Injective ((centeredEffectiveOp hϕ) ^ k) := fun k ↦ by
      induction k with
      | zero => exact Function.injective_id
      | succ k ih => intro u v huv; rw [pow_succ'] at huv; exact ih (hinj_L huv)
    intro u v huv; apply hinj_pow N; rw [hfac, comp_apply, comp_apply, huv]

theorem denseRange_centeredEffectiveScaleOp (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    DenseRange (centeredEffectiveScaleOp hϕ α) := by
  let K : Submodule ℝ (centeredEffectiveSubspace hϕ) :=
    LinearMap.range (centeredEffectiveScaleOp hϕ α).toLinearMap
  have horth : Kᗮ = ⊥ := by
    rw [(centeredEffectiveScaleOp hϕ α).orthogonal_range,
      isSelfAdjoint_iff'.mp (isSelfAdjoint_centeredEffectiveScaleOp hϕ α),
      LinearMap.ker_eq_bot.mpr (injective_centeredEffectiveScaleOp hϕ α)]
  have htop : K.topologicalClosure = ⊤ := Submodule.topologicalClosure_eq_top_iff.mpr horth
  intro x
  have hx : x ∈ (K.topologicalClosure : Set (centeredEffectiveSubspace hϕ)) := htop.symm ▸ trivial
  exact (Submodule.topologicalClosure_coe K) ▸ hx

/-- Centered Hilbert-scale power space $\mathcal{E}_\alpha$. -/
@[ext]
structure CenteredPowerSpace (hϕ : MemLp ϕ 2 π) (α : ℝ) where
  /-- Effective-subspace preimage $\overline{L}_\phi^{-\max(\alpha, 0)/2} f \in \mathcal{G}$. -/
  preimage : centeredEffectiveSubspace hϕ

instance instZeroCenteredPowerSpace (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    Zero (CenteredPowerSpace hϕ α) := ⟨⟨0⟩⟩
instance instAddCenteredPowerSpace (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    Add (CenteredPowerSpace hϕ α) := ⟨fun x y ↦ ⟨x.1 + y.1⟩⟩
instance instNegCenteredPowerSpace (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    Neg (CenteredPowerSpace hϕ α) := ⟨fun x ↦ ⟨-x.1⟩⟩
instance instSubCenteredPowerSpace (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    Sub (CenteredPowerSpace hϕ α) := ⟨fun x y ↦ ⟨x.1 - y.1⟩⟩
instance instSMulNatCenteredPowerSpace (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    SMul ℕ (CenteredPowerSpace hϕ α) := ⟨fun n x ↦ ⟨n • x.1⟩⟩
instance instSMulIntCenteredPowerSpace (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    SMul ℤ (CenteredPowerSpace hϕ α) := ⟨fun n x ↦ ⟨n • x.1⟩⟩
instance instSMulRealCenteredPowerSpace (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    SMul ℝ (CenteredPowerSpace hϕ α) := ⟨fun c x ↦ ⟨c • x.1⟩⟩

instance instAddCommGroupCenteredPowerSpace (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    AddCommGroup (CenteredPowerSpace hϕ α) :=
  Function.Injective.addCommGroup CenteredPowerSpace.preimage (fun _ _ ↦ CenteredPowerSpace.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleCenteredPowerSpace (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    Module ℝ (CenteredPowerSpace hϕ α) :=
  Function.Injective.module ℝ ⟨⟨CenteredPowerSpace.preimage, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ CenteredPowerSpace.ext) (fun _ _ ↦ rfl)

instance instNormedAddCommGroupCenteredPowerSpace (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    NormedAddCommGroup (CenteredPowerSpace hϕ α) :=
  NormedAddCommGroup.induced (CenteredPowerSpace hϕ α) (centeredEffectiveSubspace hϕ)
    (AddMonoidHom.mk' CenteredPowerSpace.preimage fun _ _ ↦ rfl)
    (fun _ _ ↦ CenteredPowerSpace.ext)

instance instNormedSpaceCenteredPowerSpace (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    NormedSpace ℝ (CenteredPowerSpace hϕ α) :=
  NormedSpace.mk fun c x ↦ norm_smul_le c x.preimage

instance instInnerCenteredPowerSpace (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    Inner ℝ (CenteredPowerSpace hϕ α) := ⟨fun x y ↦ ⟪x.preimage, y.preimage⟫_ℝ⟩

instance instInnerProductSpaceCenteredPowerSpace (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    InnerProductSpace ℝ (CenteredPowerSpace hϕ α) :=
  InnerProductSpace.mk (fun x ↦ norm_sq_eq_re_inner x.preimage)
    (fun x y ↦ conj_inner_symm x.preimage y.preimage)
    (fun x y z ↦ inner_add_left x.preimage y.preimage z.preimage)
    (fun x y r ↦ inner_smul_left x.preimage y.preimage r)

@[simp, grind =]
theorem CenteredPowerSpace.preimage_zero (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    (0 : CenteredPowerSpace hϕ α).preimage = 0 := rfl

@[simp, grind =]
theorem CenteredPowerSpace.preimage_add {hϕ : MemLp ϕ 2 π} {α : ℝ}
    (f g : CenteredPowerSpace hϕ α) : (f + g).preimage = f.preimage + g.preimage := rfl

@[simp, grind =]
theorem CenteredPowerSpace.preimage_sub {hϕ : MemLp ϕ 2 π} {α : ℝ}
    (f g : CenteredPowerSpace hϕ α) : (f - g).preimage = f.preimage - g.preimage := rfl

@[simp, grind =]
theorem CenteredPowerSpace.preimage_neg {hϕ : MemLp ϕ 2 π} {α : ℝ}
    (f : CenteredPowerSpace hϕ α) : (-f).preimage = -f.preimage := rfl

@[simp, grind =]
theorem CenteredPowerSpace.preimage_smul {hϕ : MemLp ϕ 2 π} {α : ℝ} (c : ℝ)
    (f : CenteredPowerSpace hϕ α) : (c • f).preimage = c • f.preimage := rfl

theorem CenteredPowerSpace.norm_def {hϕ : MemLp ϕ 2 π} {α : ℝ} (f : CenteredPowerSpace hϕ α) :
    ‖f‖ = ‖f.preimage‖ := rfl
theorem CenteredPowerSpace.inner_def {hϕ : MemLp ϕ 2 π} {α : ℝ}
    (f g : CenteredPowerSpace hϕ α) : ⟪f, g⟫_ℝ = ⟪f.preimage, g.preimage⟫_ℝ := rfl

/-- Isometric parameterization
$\overline{L}_\phi^{\max(\alpha, 0)/2} : \mathcal{G} \simeq_{\ell_i} \mathcal{E}_\alpha$. -/
@[expose]
def scaleIsoPos (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    centeredEffectiveSubspace hϕ ≃ₗᵢ[ℝ] CenteredPowerSpace hϕ α where
  toFun g := ⟨g⟩
  invFun f := f.preimage
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

@[simp, grind =]
theorem preimage_scaleIsoPos (hϕ : MemLp ϕ 2 π) (α : ℝ) (g : centeredEffectiveSubspace hϕ) :
    (scaleIsoPos hϕ α g).preimage = g := rfl

@[simp, grind =]
theorem scaleIsoPos_symm_apply (hϕ : MemLp ϕ 2 π) (α : ℝ) (f : CenteredPowerSpace hϕ α) :
    (scaleIsoPos hϕ α).symm f = f.preimage := rfl

instance instCompleteSpaceCenteredPowerSpace (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    CompleteSpace (CenteredPowerSpace hϕ α) :=
  ((scaleIsoPos hϕ α).isometry.isUniformInducing.completeSpace_congr
    (scaleIsoPos hϕ α).surjective).mp inferInstance

/-- Continuous linear inclusion $\mathcal{E}_\alpha \toL[\mathbb{R}] \mathcal{G}$. -/
@[expose]
def CenteredPowerSpace.toEffectiveSubspaceCLM (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    CenteredPowerSpace hϕ α →L[ℝ] centeredEffectiveSubspace hϕ :=
  (centeredEffectiveScaleOp hϕ α).comp
    (scaleIsoPos hϕ α).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Image $\overline{L}_\phi^{\max(\alpha, 0)/2} f_{\mathrm{pre}} \in \mathcal{G}$ of
$f \in \mathcal{E}_\alpha$. -/
@[expose]
def CenteredPowerSpace.toEffectiveSubspace {hϕ : MemLp ϕ 2 π} {α : ℝ}
    (f : CenteredPowerSpace hϕ α) : centeredEffectiveSubspace hϕ :=
  centeredEffectiveScaleOp hϕ α f.preimage

/-- Underlying centered $L_0^2(\pi)$ class of $f \in \mathcal{E}_\alpha$. -/
@[expose]
def CenteredPowerSpace.toCenteredL2 {hϕ : MemLp ϕ 2 π} {α : ℝ}
    (f : CenteredPowerSpace hϕ α) : centeredL2 π :=
  (f.toEffectiveSubspace : centeredL2 π)

theorem CenteredPowerSpace.toEffectiveSubspace_def {hϕ : MemLp ϕ 2 π} {α : ℝ}
    (f : CenteredPowerSpace hϕ α) :
    f.toEffectiveSubspace = centeredEffectiveScaleOp hϕ α f.preimage := rfl

theorem CenteredPowerSpace.toCenteredL2_def {hϕ : MemLp ϕ 2 π} {α : ℝ}
    (f : CenteredPowerSpace hϕ α) :
    f.toCenteredL2 = (f.toEffectiveSubspace : centeredL2 π) := rfl

@[simp, grind =]
theorem CenteredPowerSpace.toEffectiveSubspaceCLM_apply (hϕ : MemLp ϕ 2 π) (α : ℝ)
    (f : CenteredPowerSpace hϕ α) :
    CenteredPowerSpace.toEffectiveSubspaceCLM hϕ α f = f.toEffectiveSubspace := rfl

@[simp, grind =]
theorem CenteredPowerSpace.coe_toEffectiveSubspace {hϕ : MemLp ϕ 2 π} {α : ℝ}
    (f : CenteredPowerSpace hϕ α) : (f.toEffectiveSubspace : centeredL2 π) = f.toCenteredL2 := rfl

@[simp, grind =]
theorem CenteredPowerSpace.toEffectiveSubspace_zero (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    (0 : CenteredPowerSpace hϕ α).toEffectiveSubspace = 0 := map_zero _

@[simp, grind =]
theorem CenteredPowerSpace.toEffectiveSubspace_add {hϕ : MemLp ϕ 2 π} {α : ℝ}
    (f g : CenteredPowerSpace hϕ α) :
    (f + g).toEffectiveSubspace = f.toEffectiveSubspace + g.toEffectiveSubspace :=
  map_add (centeredEffectiveScaleOp hϕ α) f.preimage g.preimage

@[simp, grind =]
theorem CenteredPowerSpace.toEffectiveSubspace_smul {hϕ : MemLp ϕ 2 π} {α : ℝ}
    (c : ℝ) (f : CenteredPowerSpace hϕ α) :
    (c • f).toEffectiveSubspace = c • f.toEffectiveSubspace :=
  map_smul (centeredEffectiveScaleOp hϕ α) c f.preimage

@[simp, grind =]
theorem CenteredPowerSpace.toCenteredL2_zero (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    (0 : CenteredPowerSpace hϕ α).toCenteredL2 = 0 := by
  rw [CenteredPowerSpace.toCenteredL2_def, CenteredPowerSpace.toEffectiveSubspace_zero]; rfl

@[simp, grind =]
theorem CenteredPowerSpace.toCenteredL2_add {hϕ : MemLp ϕ 2 π} {α : ℝ}
    (f g : CenteredPowerSpace hϕ α) :
    (f + g).toCenteredL2 = f.toCenteredL2 + g.toCenteredL2 := by
  rw [CenteredPowerSpace.toCenteredL2_def, CenteredPowerSpace.toEffectiveSubspace_add]; rfl

@[simp, grind =]
theorem CenteredPowerSpace.toCenteredL2_smul {hϕ : MemLp ϕ 2 π} {α : ℝ}
    (c : ℝ) (f : CenteredPowerSpace hϕ α) :
    (c • f).toCenteredL2 = c • f.toCenteredL2 := by
  rw [CenteredPowerSpace.toCenteredL2_def, CenteredPowerSpace.toEffectiveSubspace_smul]; rfl

theorem CenteredPowerSpace.injective_toCenteredL2 {hϕ : MemLp ϕ 2 π} {α : ℝ} :
    Function.Injective (CenteredPowerSpace.toCenteredL2 (hϕ := hϕ) (α := α)) := fun _ _ h ↦
  CenteredPowerSpace.ext <| injective_centeredEffectiveScaleOp hϕ α (Subtype.ext h)

@[simp, grind =]
theorem toCenteredL2_scaleIsoPos (hϕ : MemLp ϕ 2 π) (α : ℝ)
    (g : centeredEffectiveSubspace hϕ) :
    (scaleIsoPos hϕ α g).toCenteredL2 = (centeredEffectiveScaleOp hϕ α g : centeredL2 π) := rfl

@[simp, grind =]
theorem toEffectiveSubspace_scaleIsoPos (hϕ : MemLp ϕ 2 π) (α : ℝ)
    (g : centeredEffectiveSubspace hϕ) :
    (scaleIsoPos hϕ α g).toEffectiveSubspace = centeredEffectiveScaleOp hϕ α g := rfl

theorem norm_scaleIsoPos (hϕ : MemLp ϕ 2 π) (α : ℝ) (g : centeredEffectiveSubspace hϕ) :
    ‖scaleIsoPos hϕ α g‖ = ‖g‖ := rfl

/-- Level-$0$ isometric identification $\mathcal{E}_0 \simeq_{\ell_i} \mathcal{G}$. -/
def powerSpaceZeroIso (hϕ : MemLp ϕ 2 π) :
    CenteredPowerSpace hϕ 0 ≃ₗᵢ[ℝ] centeredEffectiveSubspace hϕ := (scaleIsoPos hϕ 0).symm

@[simp, grind =]
theorem coe_powerSpaceZeroIso_apply (hϕ : MemLp ϕ 2 π) (f : CenteredPowerSpace hϕ 0) :
    (powerSpaceZeroIso hϕ f : centeredL2 π) = f.toCenteredL2 := by
  change (f.preimage : centeredL2 π) = (centeredEffectiveScaleOp hϕ 0 f.preimage : centeredL2 π)
  rw [centeredEffectiveScaleOp_zero, id_apply]

/-- Gram congruence $\mathcal{E}_\alpha(\phi_1) \simeq_{\ell_i} \mathcal{E}_\alpha(\phi_2)$. -/
def powerSpaceCongrOfInnerEq {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {ϕ₁ : X → H} {ϕ₂ : X → H₂} (hϕ₁ : MemLp ϕ₁ 2 π) (hϕ₂ : MemLp ϕ₂ 2 π)
    (hgram : ∀ x y : X, ⟪ϕ₁ x, ϕ₁ y⟫_ℝ = ⟪ϕ₂ x, ϕ₂ y⟫_ℝ) (α : ℝ) :
    CenteredPowerSpace hϕ₁ α ≃ₗᵢ[ℝ] CenteredPowerSpace hϕ₂ α :=
  have hsub : centeredEffectiveSubspace hϕ₁ = centeredEffectiveSubspace hϕ₂ := by
    rw [centeredEffectiveSubspace_def, centeredEffectiveSubspace_def,
      centeredIntegralOp_eq_of_inner_eq hϕ₁ hϕ₂ hgram]
  (scaleIsoPos hϕ₁ α).symm.trans
    (({ toLinearEquiv := LinearEquiv.ofEq _ _ hsub, norm_map' := fun _ ↦ rfl } :
        centeredEffectiveSubspace hϕ₁ ≃ₗᵢ[ℝ] centeredEffectiveSubspace hϕ₂).trans
      (scaleIsoPos hϕ₂ α))

private lemma cfc_conjStarAlgEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] [CompleteSpace E₂] (e : E₁ ≃ₗᵢ[ℝ] E₂) (f : ℝ → ℝ)
    (T : E₁ →L[ℝ] E₁) (hf : ContinuousOn f (spectrum ℝ T)) (hT : IsSelfAdjoint T) :
    LinearIsometryEquiv.conjStarAlgEquiv e (cfc f T) =
      cfc f (LinearIsometryEquiv.conjStarAlgEquiv e T) :=
  StarAlgHom.map_cfc (R := ℝ) (S := ℝ) (LinearIsometryEquiv.conjStarAlgEquiv e).toStarAlgHom
    f T hf e.continuous_conjStarAlgEquiv hT
    (hT.map (LinearIsometryEquiv.conjStarAlgEquiv e).toStarAlgHom)

@[simp, grind =]
theorem toCenteredL2_powerSpaceCongrOfInnerEq {H₂ : Type*} [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {ϕ₁ : X → H} {ϕ₂ : X → H₂}
    {hϕ₁ : MemLp ϕ₁ 2 π} {hϕ₂ : MemLp ϕ₂ 2 π}
    (hgram : ∀ x y : X, ⟪ϕ₁ x, ϕ₁ y⟫_ℝ = ⟪ϕ₂ x, ϕ₂ y⟫_ℝ) (α : ℝ)
    (f : CenteredPowerSpace hϕ₁ α) :
    (powerSpaceCongrOfInnerEq hϕ₁ hϕ₂ hgram α f).toCenteredL2 = f.toCenteredL2 := by
  have hsub : centeredEffectiveSubspace hϕ₁ = centeredEffectiveSubspace hϕ₂ := by
    rw [centeredEffectiveSubspace_def, centeredEffectiveSubspace_def,
      centeredIntegralOp_eq_of_inner_eq hϕ₁ hϕ₂ hgram]
  let eG : centeredEffectiveSubspace hϕ₁ ≃ₗᵢ[ℝ] centeredEffectiveSubspace hϕ₂ :=
    { toLinearEquiv := LinearEquiv.ofEq _ _ hsub, norm_map' := fun _ ↦ rfl }
  change (centeredEffectiveScaleOp hϕ₂ α (eG f.preimage) : centeredL2 π) =
    (centeredEffectiveScaleOp hϕ₁ α f.preimage : centeredL2 π)
  by_cases hα : α ≤ 0
  · rw [centeredEffectiveScaleOp_of_nonpos hϕ₂ hα, centeredEffectiveScaleOp_of_nonpos hϕ₁ hα]; rfl
  · push Not at hα
    have hconj : LinearIsometryEquiv.conjStarAlgEquiv eG (centeredEffectiveOp hϕ₁) =
        centeredEffectiveOp hϕ₂ := by
      ext1 u; apply Subtype.ext
      exact congrArg (fun L ↦ L u.1) (centeredIntegralOp_eq_of_inner_eq hϕ₁ hϕ₂ hgram)
    have hcfc := cfc_conjStarAlgEquiv eG (fun t ↦ t ^ (max α 0 / 2))
      (centeredEffectiveOp hϕ₁) (Real.continuous_rpow_const (by positivity)).continuousOn
      (isSelfAdjoint_centeredEffectiveOp hϕ₁)
    rw [hconj] at hcfc
    have hpt := congrArg (fun L ↦ (L (eG f.preimage) : centeredL2 π)) hcfc.symm
    change (centeredEffectiveScaleOp hϕ₂ α (eG f.preimage) : centeredL2 π) =
      (eG (centeredEffectiveScaleOp hϕ₁ α f.preimage) : centeredL2 π) at hpt
    exact hpt

theorem norm_adjoint_centeredFeatureOp_eq_scaleOp_one (hϕ : MemLp ϕ 2 π)
    (f : centeredEffectiveSubspace hϕ) :
    ‖(centeredFeatureOp hϕ).adjoint f.1‖ = ‖centeredEffectiveScaleOp hϕ 1 f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← inner_centeredIntegralOp_self, ← real_inner_self_eq_norm_sq,
    ← adjoint_inner_left, isSelfAdjoint_iff'.mp (isSelfAdjoint_centeredEffectiveScaleOp hϕ 1)]
  change ⟪centeredIntegralOp hϕ f.1, f.1⟫_ℝ =
    ⟪((centeredEffectiveScaleOp hϕ 1).comp (centeredEffectiveScaleOp hϕ 1)) f, f⟫_ℝ
  rw [centeredEffectiveScaleOp_comp hϕ zero_le_one zero_le_one,
    show (1 : ℝ) + 1 = 2 by norm_num, centeredEffectiveScaleOp_two]; rfl

/-- Polar partial isometry $W : \mathcal{G} \to_{\ell_i} \mathcal{H}$. -/
def centeredPolarIsometry (hϕ : MemLp ϕ 2 π) : centeredEffectiveSubspace hϕ →ₗᵢ[ℝ] H :=
  LinearMap.extendOfIsometry
    (f := ((centeredFeatureOp hϕ).adjoint.comp (centeredEffectiveSubspace hϕ).subtypeL).toLinearMap)
    (e := centeredEffectiveScaleOp hϕ 1)
    (denseRange_centeredEffectiveScaleOp hϕ 1) (norm_adjoint_centeredFeatureOp_eq_scaleOp_one hϕ)

@[simp, grind =]
theorem centeredPolarIsometry_scaleOp_one (hϕ : MemLp ϕ 2 π)
    (f : centeredEffectiveSubspace hϕ) :
    centeredPolarIsometry hϕ (centeredEffectiveScaleOp hϕ 1 f) =
      (centeredFeatureOp hϕ).adjoint f.1 :=
  LinearMap.extendOfIsometry_eq
    ((centeredFeatureOp hϕ).adjoint.comp (centeredEffectiveSubspace hϕ).subtypeL).toLinearMap
    (denseRange_centeredEffectiveScaleOp hϕ 1)
    (norm_adjoint_centeredFeatureOp_eq_scaleOp_one hϕ) f

theorem scaleOp_one_adjoint_centeredPolarIsometry (hϕ : MemLp ϕ 2 π) (h : H) :
    (centeredEffectiveScaleOp hϕ 1 ((centeredPolarIsometry hϕ).toContinuousLinearMap.adjoint h) :
      centeredL2 π) = centeredFeatureOp hϕ h := by
  have hmem := centeredFeatureOp_mem_centeredEffectiveSubspace hϕ h
  suffices centeredEffectiveScaleOp hϕ 1
      ((centeredPolarIsometry hϕ).toContinuousLinearMap.adjoint h) = ⟨centeredFeatureOp hϕ h, hmem⟩
    from congrArg Subtype.val this
  apply ext_inner_right ℝ; intro f
  rw [← adjoint_inner_right, isSelfAdjoint_iff'.mp (isSelfAdjoint_centeredEffectiveScaleOp hϕ 1),
    adjoint_inner_left]
  change ⟪h, centeredPolarIsometry hϕ (centeredEffectiveScaleOp hϕ 1 f)⟫_ℝ =
    ⟪centeredFeatureOp hϕ h, f.1⟫_ℝ
  rw [centeredPolarIsometry_scaleOp_one, adjoint_inner_right]

/-- Canonical lift of $\overline{S}_\phi$ into $\mathcal{E}_\alpha$ for $\alpha \in (0, 1]$. -/
@[expose]
def featureInPowerSpace (hϕ : MemLp ϕ 2 π) {α : ℝ} (_hα0 : 0 < α) (_hα1 : α ≤ 1) :
    H →L[ℝ] CenteredPowerSpace hϕ α :=
  (scaleIsoPos hϕ α).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((centeredEffectiveScaleOp hϕ (1 - α)).comp
      (centeredPolarIsometry hϕ).toContinuousLinearMap.adjoint)

@[simp, grind =]
theorem preimage_featureInPowerSpace (hϕ : MemLp ϕ 2 π) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (h : H) :
    (featureInPowerSpace hϕ hα0 hα1 h).preimage =
      centeredEffectiveScaleOp hϕ (1 - α)
        ((centeredPolarIsometry hϕ).toContinuousLinearMap.adjoint h) := rfl

@[simp, grind =]
theorem toCenteredL2_featureInPowerSpace (hϕ : MemLp ϕ 2 π) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (h : H) :
    (featureInPowerSpace hϕ hα0 hα1 h).toCenteredL2 = centeredFeatureOp hϕ h := by
  change (centeredEffectiveScaleOp hϕ α (centeredEffectiveScaleOp hϕ (1 - α)
    ((centeredPolarIsometry hϕ).toContinuousLinearMap.adjoint h)) : centeredL2 π) = _
  rw [← comp_apply, centeredEffectiveScaleOp_comp hϕ hα0.le (sub_nonneg.mpr hα1),
    add_sub_cancel, scaleOp_one_adjoint_centeredPolarIsometry]

theorem norm_featureInPowerSpace_apply_le (hϕ : MemLp ϕ 2 π) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (h : H) :
    ‖featureInPowerSpace hϕ hα0 hα1 h‖ ≤ ‖centeredIntegralOp hϕ‖ ^ ((1 - α) / 2) * ‖h‖ := by
  by_cases hsub : Subsingleton (centeredEffectiveSubspace hϕ)
  · have : Subsingleton (CenteredPowerSpace hϕ α) :=
      (scaleIsoPos hϕ α).symm.injective.subsingleton
    rw [Subsingleton.elim (featureInPowerSpace hϕ hα0 hα1 h) 0, norm_zero]; positivity
  · have : Nontrivial (centeredEffectiveSubspace hϕ) := not_subsingleton_iff_nontrivial.mp hsub
    have hp : 0 ≤ (1 - α) / 2 := div_nonneg (sub_nonneg.mpr hα1) zero_le_two
    have hnorm_scale : ‖centeredEffectiveScaleOp hϕ (1 - α)‖ ≤
        ‖centeredIntegralOp hϕ‖ ^ ((1 - α) / 2) := by
      rw [centeredEffectiveScaleOp_def, max_eq_left (sub_nonneg.mpr hα1)]
      have hnn := nonneg_iff_isPositive.mpr (isPositive_centeredEffectiveOp hϕ)
      refine norm_cfc_le (by positivity) fun t ht ↦ ?_
      have ht0 := spectrum_nonneg_of_nonneg hnn ht
      have ht_le : t ≤ ‖centeredIntegralOp hϕ‖ := by
        have h1 := spectrum.norm_le_norm_of_mem ht
        rw [Real.norm_of_nonneg ht0] at h1; exact h1.trans (norm_centeredEffectiveOp_le hϕ)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0 _)]; exact Real.rpow_le_rpow ht0 ht_le hp
    have hW : ‖(centeredPolarIsometry hϕ).toContinuousLinearMap.adjoint h‖ ≤ ‖h‖ := by
      refine ((centeredPolarIsometry hϕ).toContinuousLinearMap.adjoint.le_opNorm h).trans ?_
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_of_le_one_left (norm_nonneg h)
        (centeredPolarIsometry hϕ).norm_toContinuousLinearMap_le
    exact ((centeredEffectiveScaleOp hϕ (1 - α)).le_opNorm _).trans
      (mul_le_mul hnorm_scale hW (norm_nonneg _) (by positivity))

/-- Pre-Hilbert wrapper on $\mathcal{G}$ with inner product
$\langle \overline{L}_\phi^{\alpha/2} h_1, \overline{L}_\phi^{\alpha/2} h_2 \rangle_\pi$. -/
@[ext]
structure CenteredDualPreHilbert (hϕ : MemLp ϕ 2 π) (α : ℝ) where
  /-- Underlying vector in $\mathcal{G}$. -/
  val : centeredEffectiveSubspace hϕ

instance instZeroCenteredDualPreHilbert (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    Zero (CenteredDualPreHilbert hϕ α) := ⟨⟨0⟩⟩
instance instAddCenteredDualPreHilbert (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    Add (CenteredDualPreHilbert hϕ α) := ⟨fun x y ↦ ⟨x.1 + y.1⟩⟩
instance instNegCenteredDualPreHilbert (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    Neg (CenteredDualPreHilbert hϕ α) := ⟨fun x ↦ ⟨-x.1⟩⟩
instance instSubCenteredDualPreHilbert (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    Sub (CenteredDualPreHilbert hϕ α) := ⟨fun x y ↦ ⟨x.1 - y.1⟩⟩
instance instSMulNatCenteredDualPreHilbert (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    SMul ℕ (CenteredDualPreHilbert hϕ α) := ⟨fun n x ↦ ⟨n • x.1⟩⟩
instance instSMulIntCenteredDualPreHilbert (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    SMul ℤ (CenteredDualPreHilbert hϕ α) := ⟨fun n x ↦ ⟨n • x.1⟩⟩
instance instSMulRealCenteredDualPreHilbert (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    SMul ℝ (CenteredDualPreHilbert hϕ α) := ⟨fun c x ↦ ⟨c • x.1⟩⟩

instance instAddCommGroupCenteredDualPreHilbert (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    AddCommGroup (CenteredDualPreHilbert hϕ α) :=
  Function.Injective.addCommGroup CenteredDualPreHilbert.val
    (fun _ _ ↦ CenteredDualPreHilbert.ext) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleCenteredDualPreHilbert (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    Module ℝ (CenteredDualPreHilbert hϕ α) :=
  Function.Injective.module ℝ ⟨⟨CenteredDualPreHilbert.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ CenteredDualPreHilbert.ext) (fun _ _ ↦ rfl)

instance instNormedAddCommGroupCenteredDualPreHilbert (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    NormedAddCommGroup (CenteredDualPreHilbert hϕ α) :=
  NormedAddCommGroup.induced (CenteredDualPreHilbert hϕ α) (centeredEffectiveSubspace hϕ)
    (AddMonoidHom.mk' (fun x ↦ centeredEffectiveScaleOp hϕ α x.val) fun x y ↦
      map_add (centeredEffectiveScaleOp hϕ α) x.val y.val)
    fun _ _ h ↦ CenteredDualPreHilbert.ext (injective_centeredEffectiveScaleOp hϕ α h)

instance instNormedSpaceCenteredDualPreHilbert (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    NormedSpace ℝ (CenteredDualPreHilbert hϕ α) :=
  NormedSpace.mk fun c x ↦ by
    change ‖centeredEffectiveScaleOp hϕ α (c • x.val)‖ ≤ _
    rw [map_smul]
    exact norm_smul_le c _

instance instInnerCenteredDualPreHilbert (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    Inner ℝ (CenteredDualPreHilbert hϕ α) :=
  ⟨fun x y ↦ ⟪centeredEffectiveScaleOp hϕ α x.val, centeredEffectiveScaleOp hϕ α y.val⟫_ℝ⟩

instance instInnerProductSpaceCenteredDualPreHilbert (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    InnerProductSpace ℝ (CenteredDualPreHilbert hϕ α) :=
  InnerProductSpace.mk
    (fun x ↦ norm_sq_eq_re_inner (centeredEffectiveScaleOp hϕ α x.val))
    (fun x y ↦ conj_inner_symm (centeredEffectiveScaleOp hϕ α x.val) _)
    (fun x y z ↦ by
      change ⟪centeredEffectiveScaleOp hϕ α (x.val + y.val),
          centeredEffectiveScaleOp hϕ α z.val⟫_ℝ =
        ⟪centeredEffectiveScaleOp hϕ α x.val, centeredEffectiveScaleOp hϕ α z.val⟫_ℝ +
          ⟪centeredEffectiveScaleOp hϕ α y.val, centeredEffectiveScaleOp hϕ α z.val⟫_ℝ
      rw [map_add, inner_add_left])
    (fun x y r ↦ by
      change ⟪centeredEffectiveScaleOp hϕ α (r • x.val),
          centeredEffectiveScaleOp hϕ α y.val⟫_ℝ =
        starRingEnd ℝ r *
          ⟪centeredEffectiveScaleOp hϕ α x.val, centeredEffectiveScaleOp hϕ α y.val⟫_ℝ
      rw [map_smul, inner_smul_left])

/-- Negative-order Hilbert-scale completion $\mathcal{E}_{-\alpha}$. -/
abbrev CenteredDualScale (hϕ : MemLp ϕ 2 π) (α : ℝ) : Type _ :=
  UniformSpace.Completion (CenteredDualPreHilbert hϕ α)

instance instCoeEffectiveToDualScale (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    Coe (centeredEffectiveSubspace hϕ) (CenteredDualScale hϕ α) :=
  ⟨fun h ↦ ((⟨h⟩ : CenteredDualPreHilbert hϕ α) : CenteredDualScale hϕ α)⟩

@[grind =]
theorem norm_coe_centeredDualScale (hϕ : MemLp ϕ 2 π) (α : ℝ) (h : centeredEffectiveSubspace hϕ) :
    ‖(h : CenteredDualScale hϕ α)‖ = ‖centeredEffectiveScaleOp hϕ α h‖ :=
  UniformSpace.Completion.norm_coe (⟨h⟩ : CenteredDualPreHilbert hϕ α)

@[grind =]
theorem inner_coe_centeredDualScale (hϕ : MemLp ϕ 2 π) (α : ℝ)
    (h₁ h₂ : centeredEffectiveSubspace hϕ) :
    ⟪(h₁ : CenteredDualScale hϕ α), (h₂ : CenteredDualScale hϕ α)⟫_ℝ =
      ⟪centeredEffectiveScaleOp hϕ α h₁, centeredEffectiveScaleOp hϕ α h₂⟫_ℝ :=
  UniformSpace.Completion.inner_coe (𝕜 := ℝ) (⟨h₁⟩ : CenteredDualPreHilbert hϕ α) ⟨h₂⟩

/-- Isometric isomorphism $J_\alpha : \mathcal{E}_{-\alpha} \simeq_{\ell_i} \mathcal{G}$. -/
def dualScaleIso (hϕ : MemLp ϕ 2 π) (α : ℝ) :
    CenteredDualScale hϕ α ≃ₗᵢ[ℝ] centeredEffectiveSubspace hϕ :=
  LinearEquiv.extendOfIsometry
    { toFun := CenteredDualPreHilbert.val, invFun := CenteredDualPreHilbert.mk,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    (UniformSpace.Completion.toComplL :
      CenteredDualPreHilbert hϕ α →L[ℝ] CenteredDualScale hϕ α).toLinearMap
    (centeredEffectiveScaleOp hϕ α).toLinearMap
    UniformSpace.Completion.denseRange_coe
    (denseRange_centeredEffectiveScaleOp hϕ α)
    (fun x ↦ (UniformSpace.Completion.norm_coe x).symm)

@[simp, grind =]
theorem dualScaleIso_coe (hϕ : MemLp ϕ 2 π) (α : ℝ) (h : centeredEffectiveSubspace hϕ) :
    dualScaleIso hϕ α (h : CenteredDualScale hϕ α) = centeredEffectiveScaleOp hϕ α h := by
  have hcoe : (h : CenteredDualScale hϕ α) =
      (UniformSpace.Completion.toComplL :
        CenteredDualPreHilbert hϕ α →L[ℝ] CenteredDualScale hϕ α).toLinearMap
        (⟨h⟩ : CenteredDualPreHilbert hϕ α) := rfl
  rw [hcoe]
  exact LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ (⟨h⟩ : CenteredDualPreHilbert hϕ α)

private lemma clm_comp_selfAdjoint_of_adjoint_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S P_G M : E →L[ℝ] E} (hS : IsSelfAdjoint S)
    (hadj : M.comp S = S.comp P_G.adjoint) : S.comp M.adjoint = P_G.comp S := by
  have hcomm := congrArg ContinuousLinearMap.adjoint hadj
  rwa [adjoint_comp, adjoint_comp, adjoint_adjoint, isSelfAdjoint_iff'.mp hS] at hcomm

/-- **Conjugated contraction equivalence (`eq:conjugated-hilbert-scale-gap`)**. -/
theorem exists_conjugatedAdjoint_extension_iff (hϕ : MemLp ϕ 2 π) (α : ℝ)
    (P_G : centeredEffectiveSubspace hϕ →L[ℝ] centeredEffectiveSubspace hϕ)
    {ρ_α : ℝ} (hρ : 0 ≤ ρ_α) :
    (∃ M : centeredEffectiveSubspace hϕ →L[ℝ] centeredEffectiveSubspace hϕ,
        ‖M‖ ≤ ρ_α ∧ ∀ h, M (centeredEffectiveScaleOp hϕ α h) =
          centeredEffectiveScaleOp hϕ α (P_G.adjoint h)) ↔
      (∀ h : centeredEffectiveSubspace hϕ,
        ‖(P_G.adjoint h : CenteredDualScale hϕ α)‖ ≤
          ρ_α * ‖(h : CenteredDualScale hϕ α)‖) ∧
      (∃ P_α : CenteredPowerSpace hϕ α →L[ℝ] CenteredPowerSpace hϕ α,
        ‖P_α‖ ≤ ρ_α ∧ ∀ f, (P_α f).toEffectiveSubspace = P_G f.toEffectiveSubspace) := by
  constructor
  · rintro ⟨M, hM_norm, hM_eq⟩
    refine ⟨fun h ↦ ?_, ?_⟩
    · rw [norm_coe_centeredDualScale, norm_coe_centeredDualScale, ← hM_eq h]
      exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_right hM_norm (norm_nonneg _))
    · let iso := (scaleIsoPos hϕ α).toContinuousLinearEquiv.toContinuousLinearMap
      let isosym := (scaleIsoPos hϕ α).symm.toContinuousLinearEquiv.toContinuousLinearMap
      refine ⟨iso.comp (M.adjoint.comp isosym), ?_, fun f ↦ ?_⟩
      · have hiso : ‖iso‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun g ↦ by
          rw [one_mul]; change ‖scaleIsoPos hϕ α g‖ ≤ ‖g‖; rw [norm_scaleIsoPos]
        have hisosym : ‖isosym‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun f ↦ by
          rw [one_mul]; change ‖f.preimage‖ ≤ ‖f‖; rfl
        have hcomp1 := opNorm_comp_le iso (M.adjoint.comp isosym)
        have hcomp2 := opNorm_comp_le M.adjoint isosym
        have hadj : ‖M.adjoint‖ ≤ ρ_α := by rwa [ContinuousLinearMap.adjoint.norm_map]
        have hM2 : ‖M.adjoint.comp isosym‖ ≤ ρ_α * 1 :=
          hcomp2.trans (mul_le_mul hadj hisosym (norm_nonneg _) hρ)
        exact hcomp1.trans ((mul_le_mul hiso hM2 (norm_nonneg _) zero_le_one).trans_eq (by ring))
      · have hcomm := clm_comp_selfAdjoint_of_adjoint_comp
          (isSelfAdjoint_centeredEffectiveScaleOp hϕ α) (by ext1 h; exact hM_eq h)
        have happ := congrArg (fun L ↦ L f.preimage) hcomm
        change centeredEffectiveScaleOp hϕ α (M.adjoint f.preimage) =
          P_G (centeredEffectiveScaleOp hϕ α f.preimage) at happ
        exact happ
  · rintro ⟨hdual, _⟩
    have h_norm (h : centeredEffectiveSubspace hϕ) :
        ‖((centeredEffectiveScaleOp hϕ α).comp P_G.adjoint).toLinearMap h‖ ≤
          ρ_α * ‖centeredEffectiveScaleOp hϕ α h‖ :=
      (norm_coe_centeredDualScale hϕ α (P_G.adjoint h)).symm.trans_le
        ((hdual h).trans_eq (congrArg (ρ_α * ·) (norm_coe_centeredDualScale hϕ α h)))
    exact ⟨LinearMap.extendOfNorm
      ((centeredEffectiveScaleOp hϕ α).comp P_G.adjoint).toLinearMap
      (centeredEffectiveScaleOp hϕ α),
      LinearMap.opNorm_extendOfNorm_le (denseRange_centeredEffectiveScaleOp hϕ α) hρ h_norm,
      fun h ↦ LinearMap.extendOfNorm_eq (denseRange_centeredEffectiveScaleOp hϕ α)
        ⟨ρ_α, h_norm⟩ h⟩

private lemma abs_rpow_mul_self_sub_le {s p : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hp : 0 ≤ p) :
    |s ^ p * s - s| ≤ p := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simp [hp]
  · have hsp_le1 : s ^ p ≤ 1 := Real.rpow_le_one hs0 hs1 hp
    have hexp : 1 + Real.log s * p ≤ s ^ p := by
      rw [Real.rpow_def_of_pos hs_pos]; linarith [Real.add_one_le_exp (Real.log s * p)]
    have hlog : -s * Real.log s ≤ 1 := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hs_pos)
      rw [Real.log_inv] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hs0
      rw [mul_sub, mul_inv_cancel₀ hs_pos.ne', mul_one] at h2
      linarith
    rw [show s ^ p * s - s = -(s * (1 - s ^ p)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hsp_le1))]
    nlinarith

private lemma tendsto_cfc_rpow_nhdsGT_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : E →L[ℝ] E} (hL : L.IsPositive)
    (hL_dense : DenseRange L) (h : E) :
    Tendsto (fun α : ℝ ↦ cfc (fun t : ℝ ↦ t ^ (α / 2)) L h) (𝓝[>] 0) (𝓝 h) := by
  by_cases hsub : Subsingleton E
  · have hconst : (fun α : ℝ ↦ cfc (fun t : ℝ ↦ t ^ (α / 2)) L h) = fun _ ↦ h :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [hconst]; exact tendsto_const_nhds
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    have hsa := hL.isSelfAdjoint
    have hnn := nonneg_iff_isPositive.mpr hL
    set R : ℝ := max ‖L‖ 1
    have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨u, hu⟩ := Metric.mem_closure_range_iff.mp (hL_dense h) (ε / (4 * (R + 1)))
      (by positivity)
    rw [dist_eq_norm] at hu
    have hbound : Tendsto (fun α : ℝ ↦ (R ^ (α / 2) * R * (α / 2) + |R ^ (α / 2) - 1| * R) * ‖u‖ +
        (R ^ (α / 2) + 1) * ‖h - L u‖) (𝓝 0) (𝓝 (2 * ‖h - L u‖)) := by
      have hRp : ContinuousAt (fun α : ℝ ↦ R ^ (α / 2)) 0 :=
        (Real.continuousAt_const_rpow hR_pos.ne').comp (continuous_id.div_const 2).continuousAt
      have hc : ContinuousAt (fun α : ℝ ↦ (R ^ (α / 2) * R * (α / 2) +
          |R ^ (α / 2) - 1| * R) * ‖u‖ + (R ^ (α / 2) + 1) * ‖h - L u‖) 0 :=
        (((hRp.mul continuousAt_const).mul (continuous_id.div_const 2).continuousAt).add
          ((hRp.sub continuousAt_const).abs.mul continuousAt_const)).mul continuousAt_const |>.add
          ((hRp.add continuousAt_const).mul continuousAt_const)
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hc.tendsto
    have hlt_lim : 2 * ‖h - L u‖ < ε := by
      have hR2 : 2 ≤ 4 * (R + 1) := by linarith
      calc 2 * ‖h - L u‖ < 2 * (ε / (4 * (R + 1))) := by gcongr
        _ ≤ (4 * (R + 1)) * (ε / (4 * (R + 1))) := by gcongr
        _ = ε := mul_div_cancel₀ ε (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hbound (ε - 2 * ‖h - L u‖)
      (sub_pos.mpr hlt_lim)
    refine ⟨δ, hδ_pos, fun {α} hα_gt hα_dist ↦ ?_⟩
    have hα_pos : 0 < α := hα_gt
    have hnorm_scale : ‖cfc (fun t : ℝ ↦ t ^ (α / 2)) L‖ ≤ R ^ (α / 2) := by
      refine norm_cfc_le (by positivity) fun t ht ↦ ?_
      have ht0 := spectrum_nonneg_of_nonneg hnn ht
      have htR : t ≤ R := by
        have h1 := spectrum.norm_le_norm_of_mem ht
        rw [Real.norm_of_nonneg ht0] at h1; exact h1.trans (le_max_left _ _)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0 _)]
      exact Real.rpow_le_rpow ht0 htR (by positivity)
    have hdiff_u : ‖cfc (fun t : ℝ ↦ t ^ (α / 2)) L (L u) - L u‖ ≤
        (R ^ (α / 2) * R * (α / 2) + |R ^ (α / 2) - 1| * R) * ‖u‖ := by
      have heq_op : (cfc (fun t : ℝ ↦ t ^ (α / 2)) L).comp L - L =
          cfc (fun t : ℝ ↦ t ^ (α / 2) * t - t) L := by
        have h1 : L = cfc (fun t : ℝ ↦ t ^ (1 : ℝ)) L := by
          simpa only [Real.rpow_one] using (cfc_id' ℝ L hsa).symm
        have hc_prod : ContinuousOn (fun t : ℝ ↦ t ^ (α / 2) * t ^ (1 : ℝ)) (spectrum ℝ L) :=
          ((Real.continuous_rpow_const (by positivity)).mul
            (Real.continuous_rpow_const zero_le_one)).continuousOn
        have hc_id : ContinuousOn (fun t : ℝ ↦ t ^ (1 : ℝ)) (spectrum ℝ L) :=
          (Real.continuous_rpow_const zero_le_one).continuousOn
        conv_lhs => rw [show (cfc (fun t : ℝ ↦ t ^ (α / 2)) L).comp L - L =
          cfc (fun t : ℝ ↦ t ^ (α / 2)) L * cfc (fun t : ℝ ↦ t ^ (1 : ℝ)) L -
            cfc (fun t : ℝ ↦ t ^ (1 : ℝ)) L by rw [← h1]; rfl]
        rw [← cfc_mul (fun t : ℝ ↦ t ^ (α / 2)) (fun t : ℝ ↦ t ^ (1 : ℝ)) L
            (Real.continuous_rpow_const (by positivity)).continuousOn hc_id,
          ← cfc_sub (fun t : ℝ ↦ t ^ (α / 2) * t ^ (1 : ℝ)) (fun t : ℝ ↦ t ^ (1 : ℝ)) L
            hc_prod hc_id]
        exact cfc_congr fun t _ ↦ by simp [Real.rpow_one]
      have hnorm_op : ‖cfc (fun t : ℝ ↦ t ^ (α / 2) * t - t) L‖ ≤
          R ^ (α / 2) * R * (α / 2) + |R ^ (α / 2) - 1| * R := by
        refine norm_cfc_le (by positivity) fun t ht ↦ ?_
        have ht0 := spectrum_nonneg_of_nonneg hnn ht
        have htR : t ≤ R := by
          have h1 := spectrum.norm_le_norm_of_mem ht
          rw [Real.norm_of_nonneg ht0] at h1; exact h1.trans (le_max_left _ _)
        set s : ℝ := t / R
        have hs0 : 0 ≤ s := div_nonneg ht0 hR_pos.le
        have hs1 : s ≤ 1 := div_le_one_of_le₀ htR hR_pos.le
        have ht_eq : t = R * s := (mul_div_cancel₀ t hR_pos.ne').symm
        have hp_mul : t ^ (α / 2) = R ^ (α / 2) * s ^ (α / 2) := by
          rw [ht_eq]; exact Real.mul_rpow hR_pos.le hs0
        have hsplit_t : t ^ (α / 2) * t - t =
            R ^ (α / 2) * R * (s ^ (α / 2) * s - s) + (R ^ (α / 2) - 1) * t := by
          rw [hp_mul, ht_eq]; ring
        rw [Real.norm_eq_abs, hsplit_t]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hR_pos _) hR_pos)]
          exact mul_le_mul_of_nonneg_left (abs_rpow_mul_self_sub_le hs0 hs1 (div_nonneg hα_pos.le
            zero_le_two)) (mul_nonneg (Real.rpow_nonneg hR_pos.le _) hR_pos.le)
        · rw [abs_mul, abs_of_nonneg ht0]
          exact mul_le_mul_of_nonneg_left htR (abs_nonneg _)
      calc ‖cfc (fun t : ℝ ↦ t ^ (α / 2)) L (L u) - L u‖
          = ‖cfc (fun t : ℝ ↦ t ^ (α / 2) * t - t) L u‖ := by rw [← heq_op]; rfl
        _ ≤ ‖cfc (fun t : ℝ ↦ t ^ (α / 2) * t - t) L‖ * ‖u‖ := le_opNorm _ u
        _ ≤ (R ^ (α / 2) * R * (α / 2) + |R ^ (α / 2) - 1| * R) * ‖u‖ :=
            mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg u)
    rw [dist_eq_norm]
    have hsplit : cfc (fun t : ℝ ↦ t ^ (α / 2)) L h - h =
        cfc (fun t : ℝ ↦ t ^ (α / 2)) L (h - L u) +
          (cfc (fun t : ℝ ↦ t ^ (α / 2)) L (L u) - L u) - (h - L u) := by
      rw [map_sub]; abel
    rw [hsplit]
    have h1 : ‖cfc (fun t : ℝ ↦ t ^ (α / 2)) L (h - L u)‖ ≤ R ^ (α / 2) * ‖h - L u‖ :=
      ((cfc (fun t : ℝ ↦ t ^ (α / 2)) L).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hnorm_scale (norm_nonneg _))
    have htri : ‖cfc (fun t : ℝ ↦ t ^ (α / 2)) L (h - L u) +
          (cfc (fun t : ℝ ↦ t ^ (α / 2)) L (L u) - L u) - (h - L u)‖ ≤
        ‖cfc (fun t : ℝ ↦ t ^ (α / 2)) L (h - L u)‖ +
          ‖cfc (fun t : ℝ ↦ t ^ (α / 2)) L (L u) - L u‖ + ‖h - L u‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hcomb : ‖cfc (fun t : ℝ ↦ t ^ (α / 2)) L (h - L u)‖ +
          ‖cfc (fun t : ℝ ↦ t ^ (α / 2)) L (L u) - L u‖ + ‖h - L u‖ ≤
        (R ^ (α / 2) * R * (α / 2) + |R ^ (α / 2) - 1| * R) * ‖u‖ +
          (R ^ (α / 2) + 1) * ‖h - L u‖ := by
      calc ‖cfc (fun t : ℝ ↦ t ^ (α / 2)) L (h - L u)‖ +
            ‖cfc (fun t : ℝ ↦ t ^ (α / 2)) L (L u) - L u‖ + ‖h - L u‖
          ≤ R ^ (α / 2) * ‖h - L u‖ +
              (R ^ (α / 2) * R * (α / 2) + |R ^ (α / 2) - 1| * R) * ‖u‖ + ‖h - L u‖ :=
            add_le_add (add_le_add h1 hdiff_u) le_rfl
        _ = (R ^ (α / 2) * R * (α / 2) + |R ^ (α / 2) - 1| * R) * ‖u‖ +
              (R ^ (α / 2) + 1) * ‖h - L u‖ := by ring
    have hclose := hδ hα_dist
    rw [Real.dist_eq] at hclose
    set S : ℝ := (R ^ (α / 2) * R * (α / 2) + |R ^ (α / 2) - 1| * R) * ‖u‖ +
      (R ^ (α / 2) + 1) * ‖h - L u‖
    have hlim_lt : S < ε := by linarith [(abs_lt.mp hclose).2]
    exact htri.trans_lt (hcomb.trans_lt hlim_lt)

/-- Pointwise convergence $\|h\|_{-\alpha} \to \|h\|_\pi$ as $\alpha \downarrow 0$. -/
theorem tendsto_norm_centeredDualScale_nhdsGT_zero (hϕ : MemLp ϕ 2 π)
    (h : centeredEffectiveSubspace hϕ) :
    Tendsto (fun α : ℝ ↦ ‖(h : CenteredDualScale hϕ α)‖) (𝓝[>] 0) (𝓝 ‖h‖) := by
  have hdense : DenseRange (centeredEffectiveOp hϕ) := by
    rw [← centeredEffectiveScaleOp_two hϕ]
    exact denseRange_centeredEffectiveScaleOp hϕ 2
  have hvec : Tendsto (fun α : ℝ ↦ centeredEffectiveScaleOp hϕ α h) (𝓝[>] 0) (𝓝 h) := by
    refine (tendsto_cfc_rpow_nhdsGT_zero (isPositive_centeredEffectiveOp hϕ) hdense h).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [centeredEffectiveScaleOp_def, max_eq_left hα.le]
  simpa only [norm_coe_centeredDualScale] using hvec.norm

private lemma cfc_rpow_eigenvector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : E →L[ℝ] E} (hL : IsSelfAdjoint L) {p lam : ℝ} (hp : 0 ≤ p)
    (hlam : 0 < lam) {e : E} (he : L e = lam • e) :
    cfc (fun t : ℝ ↦ t ^ p) L e = (lam ^ p) • e := by
  set d : ℝ := p * lam ^ (p - 1)
  set g : ℝ → ℝ := fun t ↦ t ^ p - d * (t - lam)
  have hg_cont : Continuous g :=
    (Real.continuous_rpow_const hp).sub (continuous_const.mul (continuous_id.sub continuous_const))
  have hg_deriv : HasDerivAt g 0 lam := by
    have hr : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * lam ^ (p - 1)) lam :=
      Real.hasDerivAt_rpow_const (p := p) (Or.inl hlam.ne')
    have hl : HasDerivAt (fun t : ℝ ↦ d * (t - lam)) (d * 1) lam :=
      ((hasDerivAt_id lam).sub_const lam).const_mul d
    have hsub : HasDerivAt (fun t : ℝ ↦ t ^ p - d * (t - lam)) (p * lam ^ (p - 1) - d * 1) lam :=
      hr.sub hl
    have h0 : p * lam ^ (p - 1) - d * 1 = 0 := by dsimp [d]; ring
    rw [h0] at hsub
    exact hsub
  have hq_cont : Continuous fun t : ℝ ↦ (g t - g lam) / (t - lam) := by
    rw [continuous_iff_continuousAt]; intro t
    by_cases ht : t = lam
    · subst ht
      have hupd : Function.update (fun x : ℝ ↦ (g x - g t) / (x - t)) t 0 =
          fun x ↦ (g x - g t) / (x - t) := by ext x; by_cases hx : x = t <;> simp [hx]
      simpa only [hupd] using hg_deriv.continuousAt_div
    · exact (hg_cont.continuousAt.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr ht)
  have hcfc_g : cfc g L e = (lam ^ p) • e := by
    have hm : L • e = algebraMap ℝ (E →L[ℝ] E) lam • e :=
      he.trans (by rw [Algebra.algebraMap_eq_smul_one]; rfl)
    have hres := TauCeti.cfc_smul_of_smul_eq_algebraMap_smul (R := ℝ) g hm hq_cont.continuousOn hL
    have hglam : g lam = lam ^ p := by simp [g]
    rwa [hglam] at hres
  have hf_eq : (fun t : ℝ ↦ t ^ p) = g + fun t ↦ d * (t + -lam) := by ext t; dsimp [g]; ring
  have hc_lin : Continuous fun t : ℝ ↦ d * (t + -lam) :=
    continuous_const.mul (continuous_id.add continuous_const)
  have hcfc_lin : cfc (fun t : ℝ ↦ d * (t + -lam)) L = d • (L + (-lam) • 1) := by
    rw [cfc_const_mul d (fun t : ℝ ↦ t + -lam) L (continuousOn_id.add continuousOn_const),
      cfc_add_const (-lam) (fun t : ℝ ↦ t) L continuousOn_id hL,
      cfc_id' ℝ L hL, Algebra.algebraMap_eq_smul_one]
  have hadd := cfc_add (f := g) (g := fun t : ℝ ↦ d * (t + -lam)) (a := L)
    hg_cont.continuousOn hc_lin.continuousOn
  change (cfc (fun t : ℝ ↦ t ^ p) L) e = _
  rw [hf_eq]
  change (cfc (fun x ↦ g x + d * (x + -lam)) L) e = _
  rw [hadd, hcfc_lin, add_apply, smul_apply, add_apply, smul_apply, one_def, id_apply,
    hcfc_g, he, neg_smul, add_neg_cancel, smul_zero, add_zero]

theorem centeredEffectiveScaleOp_eigenvector (hϕ : MemLp ϕ 2 π) {α lam : ℝ} (hα : 0 ≤ α)
    (hlam : 0 < lam) {e : centeredEffectiveSubspace hϕ}
    (he : centeredEffectiveOp hϕ e = lam • e) :
    centeredEffectiveScaleOp hϕ α e = (lam ^ (α / 2)) • e := by
  rw [centeredEffectiveScaleOp_def, max_eq_left hα]
  exact cfc_rpow_eigenvector (isSelfAdjoint_centeredEffectiveOp hϕ) (by positivity) hlam he

theorem norm_eigenvector_centeredDualScale (hϕ : MemLp ϕ 2 π) {α lam : ℝ} (hα : 0 ≤ α)
    (hlam : 0 < lam) {e : centeredEffectiveSubspace hϕ}
    (he : centeredEffectiveOp hϕ e = lam • e) (he1 : ‖e‖ = 1) :
    ‖(e : CenteredDualScale hϕ α)‖ = lam ^ (α / 2) := by
  rw [norm_coe_centeredDualScale, centeredEffectiveScaleOp_eigenvector hϕ hα hlam he, norm_smul,
    he1, mul_one, Real.norm_of_nonneg (Real.rpow_nonneg hlam.le _)]

theorem markovSpectralRadius_le_of_dualScale_seq {P : Kernel X X} [IsMarkovKernel P]
    (hπ : P.Invariant π) (hϕ : MemLp ϕ 2 π)
    (hker : LinearMap.ker (centeredIntegralOp hϕ).toLinearMap = ⊥)
    {αseq ρseq : ℕ → ℝ} {ρ_star : ℝ} (hρ_nn : 0 ≤ ρ_star)
    (hα_pos : ∀ n, 0 < αseq n) (hα_lim : Tendsto αseq atTop (𝓝 0))
    (hρ_le : ∀ n, ρseq n ≤ ρ_star)
    (hcontr : ∀ (n : ℕ) (f : centeredL2 π),
      let htop : centeredEffectiveSubspace hϕ = ⊤ := by
        rw [centeredEffectiveSubspace_def, hker, Submodule.bot_orthogonal_eq_top]
      let hG : centeredEffectiveSubspace hϕ := ⟨f, htop ▸ trivial⟩
      let hPG : centeredEffectiveSubspace hϕ :=
        ⟨(centeredMarkovL2Op P hπ).adjoint f, htop ▸ trivial⟩
      ‖(hPG : CenteredDualScale hϕ (αseq n))‖ ≤
        ρseq n * ‖(hG : CenteredDualScale hϕ (αseq n))‖) :
    markovSpectralRadius P hπ ≤ ρ_star := by
  have htop : centeredEffectiveSubspace hϕ = ⊤ := by
    rw [centeredEffectiveSubspace_def, hker, Submodule.bot_orthogonal_eq_top]
  have hnhds : Tendsto αseq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hα_lim, .of_forall hα_pos⟩
  have hadj_le : ‖(centeredMarkovL2Op P hπ).adjoint‖ ≤ ρ_star := by
    refine opNorm_le_bound _ hρ_nn fun f ↦ ?_
    let hG : centeredEffectiveSubspace hϕ := ⟨f, htop ▸ trivial⟩
    let hPG : centeredEffectiveSubspace hϕ := ⟨(centeredMarkovL2Op P hπ).adjoint f, htop ▸ trivial⟩
    refine le_of_tendsto_of_tendsto
      ((tendsto_norm_centeredDualScale_nhdsGT_zero hϕ hPG).comp hnhds)
      (((tendsto_norm_centeredDualScale_nhdsGT_zero hϕ hG).comp hnhds).const_mul ρ_star)
      (.of_forall fun n ↦ (hcontr n f).trans
        (mul_le_mul_of_nonneg_right (hρ_le n) (norm_nonneg _)))
  rwa [ContinuousLinearMap.adjoint.norm_map, ← markovSpectralRadius_def] at hadj_le

end HilbertScale

end Papers.arxiv_2610_13916
