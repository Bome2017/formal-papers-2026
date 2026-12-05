module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Ravela, Jae Deok Kim, Kenneth Gee,
   Xingjian Yan, Samson Mercier, Lubna Albarghouty, and Anamitra Saha, "Ensemble-Conditional
   Gaussian Processes (Ens-CGP): Representation, Geometry, and Inference", arXiv:2602.13871,
   https://arxiv.org/abs/2602.13871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.PositiveDefinite.MercerExpansion
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.Probability.Distributions.HilbertGaussian
public import PaperLib.Probability.StochasticProcess.GaussianConditioning
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

import PaperLib.Analysis.IntegralEquation.Compact
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Classical Infinite-Dimensional Foundations and Discretization (`arXiv:2602.13871`)

This module formalizes the continuous-domain probability, functional-analytic, spectral, and
reproducing-kernel foundations developed in Sections 3, 4, 5, 6, and 8 of
*"Ensemble-Conditional Gaussian Processes (Ens-CGP): Representation, Geometry, and Inference"*
(`arXiv:2602.13871`):

1. **Section 3 — Classical Gaussian Processes and
   Kolmogorov Extension**:
   - Finite-dimensional multivariate normal marginals `gp_finite_marginal_hasLaw`, marginalization
     consistency `gaussian_marginals_consistent`, Kolmogorov's extension theorem
     `kolmogorov_extension_theorem`, and canonical Gaussian process realization
     `exists_gaussianProcess_of_covarianceKernel`.
2. **Section 4 and Section 8 —
   Linear Functionals, Riesz Representation, Covariance Operator, and Discretization**:
   - Riesz representation `riesz_representation`, rank-one outer product
     `rankOneOuter`, Hilbert-space covariance operator `hilbertCovOperator` with strong Bochner
     outer-product expectation, bilinear expectation identity, and functional covariance identity
     `cov_linearFunctional_eq_inner_hilbertCovOperator`, plus point-evaluation and
     bounded-linear-functional discretizations to finite-dimensional multivariate Gaussian vectors.
3. **Section 5 — Integral Operator, Mercer Expansion, and Karhunen–Loève
   Representation**:
   - Compactness, self-adjointness, and positivity of the integral operator `kernelIntegralOp`,
     Mercer's spectral expansion `mercer_expansion_theorem` with absolute and uniform convergence on
     `X × X`, and both pointwise `L²(Ω)` (`karhunen_loeve_pointwise_L2`) and Hilbert-space
     `L²(Ω; L²(X, μ))` (`karhunen_loeve_hilbert_L2`) Karhunen–Loève representations.
4. **Section 6 — Positive Definite Kernels and
   Moore–Aronszajn Theorem**:
   - Finite quadratic-form characterization `posDefKernel_iff_posSemidef`, canonical reproducing
     kernel Hilbert space `MooreAronszajnSpace` with reproducing property and feature Gram matrix
     identities, and set-and-inner-product uniqueness (`moore_aronszajn_theorem`).
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Topology WithLp
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2602_13871

/-! ### Multivariate Gaussian Law Identification on `EuclideanSpace ℝ ι` -/

section MultivariateGaussianIdentification

/-- Any `EuclideanSpace ℝ ι`-valued Gaussian random vector `V` on `(Ω, P)` has law
`multivariateGaussian m_V K_V` where `m_V i = ∫ ω, V ω i ∂P` and
`K_V i j = cov[fun ω ↦ V ω i, fun ω ↦ V ω j; P]`. -/
theorem hasLaw_multivariateGaussian_of_hasGaussianLaw {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {V : Ω → EuclideanSpace ℝ ι}
    (hV_meas : Measurable V) (hV : HasGaussianLaw V P) :
    HasLaw V
      (multivariateGaussian (toLp 2 fun i ↦ ∫ ω, V ω i ∂P)
        (Matrix.of fun i j ↦ cov[fun ω ↦ V ω i, fun ω ↦ V ω j; P])) P := by
  have : IsProbabilityMeasure P := hV.isProbabilityMeasure
  have : IsGaussian (P.map V) := hV.isGaussian_map
  have hK_psd : (Matrix.of fun i j : ι ↦ cov[fun ω ↦ V ω i, fun ω ↦ V ω j; P]).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun i j ↦ by
        simpa using covariance_comm (fun ω ↦ V ω j) (fun ω ↦ V ω i) (μ := P)) fun c ↦ ?_
    have hLp : ∀ i : ι, MemLp (fun ω ↦ V ω i) 2 P := fun i ↦
      (hV.map (EuclideanSpace.proj i)).memLp_two
    have hvar : Var[∑ i : ι, c i • (fun ω ↦ V ω i); P] =
        star c ⬝ᵥ ((Matrix.of fun i j : ι ↦ cov[fun ω ↦ V ω i, fun ω ↦ V ω j; P]) *ᵥ c) := by
      rw [variance_sum (fun i ↦ (hLp i).const_smul (c i))]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [covariance_smul_left, covariance_smul_right]
        ring
    exact hvar ▸ variance_nonneg _ P
  refine ⟨hV_meas.aemeasurable, IsGaussian.ext ?_ ?_⟩
  · simp only [id_eq]
    rw [integral_map hV_meas.aemeasurable (f := fun x : EuclideanSpace ℝ ι ↦ x) (by fun_prop),
      integral_id_multivariateGaussian]
    ext i
    have hproj := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hV.integrable
    simpa [EuclideanSpace.proj] using hproj.symm
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hK_psd]
    have hcov_map := covariance_map (μ := P)
      (X := fun x : EuclideanSpace ℝ ι ↦ ⟪(EuclideanSpace.basisFun ι ℝ).toBasis i, x⟫_ℝ)
      (Y := fun x : EuclideanSpace ℝ ι ↦ ⟪(EuclideanSpace.basisFun ι ℝ).toBasis j, x⟫_ℝ)
      (Measurable.aestronglyMeasurable (by fun_prop))
      (Measurable.aestronglyMeasurable (by fun_prop)) hV_meas.aemeasurable
    rw [hcov_map]
    have hproj (a : ι) :
        (fun x : EuclideanSpace ℝ ι ↦ ⟪(EuclideanSpace.basisFun ι ℝ).toBasis a, x⟫_ℝ) ∘ V =
          fun ω ↦ (V ω).ofLp a := by
      ext ω
      simp [PiLp.inner_apply]
    have hdot (a b : ι) :
        ((EuclideanSpace.basisFun ι ℝ).toBasis a).ofLp ⬝ᵥ
          (Matrix.of fun i j ↦ cov[fun ω ↦ (V ω).ofLp i, fun ω ↦ (V ω).ofLp j; P]) *ᵥ
            ((EuclideanSpace.basisFun ι ℝ).toBasis b).ofLp =
          cov[fun ω ↦ (V ω).ofLp a, fun ω ↦ (V ω).ofLp b; P] := by
      simp
    rw [hproj i, hproj j, hdot i j]

end MultivariateGaussianIdentification

/-! ### Section 3: Classical Gaussian Processes and Kolmogorov Extension -/

section ClassicalGaussianProcesses

variable {X : Type*}

/-- **Section 3.1 and Section 8 — Finite-dimensional
Gaussian marginals and point-evaluation discretization**: for any measurable Gaussian process
`f : X → Ω → ℝ` on `(Ω, P)` and any finite node family `x : ι → X`, the sampled vector
`ω ↦ (f (x i) ω)_{i : ι}` in `EuclideanSpace ℝ ι` is multivariate normal with mean
`(𝔼[f (x i)])_i` and covariance matrix `(Cov(f (x i), f (x j)))_{i,j}`. -/
theorem gp_finite_marginal_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {f : X → Ω → ℝ} (hf_meas : ∀ z, Measurable (f z))
    (hf : IsGaussianProcess f P) (x : ι → X) :
    HasLaw (fun ω ↦ toLp 2 fun i ↦ f (x i) ω)
      (multivariateGaussian (toLp 2 fun i ↦ ∫ ω, f (x i) ω ∂P)
        (Matrix.of fun i j ↦ cov[f (x i), f (x j); P])) P := by
  classical
  let I : Finset X := Finset.univ.image x
  let L : (I → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.proj (R := ℝ)
          (⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩ : I))
  have hV_eq : (fun ω ↦ toLp 2 fun i ↦ f (x i) ω) = fun ω ↦ L (I.restrict (f · ω)) := by
    ext ω i
    rfl
  have hV_gauss : HasGaussianLaw (fun ω ↦ toLp 2 fun i ↦ f (x i) ω) P := by
    rw [hV_eq]
    exact (hf.hasGaussianLaw I).map L
  have hV_meas : Measurable (fun ω ↦ toLp 2 fun i ↦ f (x i) ω) :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ hf_meas (x i))
  exact hasLaw_multivariateGaussian_of_hasGaussianLaw hV_meas hV_gauss

/-- **Section 3.2 — Consistency of Gaussian finite-dimensional laws**:
for any mean function `m : X → ℝ` and positive-semidefinite covariance kernel `k : X → X → ℝ`, the
family `{𝒩(m_I, K_{II})}_{I ⊂ X, |I| < ∞}` (`gaussianProjectiveFamily m k`) is consistent under
coordinate marginalization (`IsProjectiveMeasureFamily`). -/
theorem gaussian_marginals_consistent (m : X → ℝ) {k : X → X → ℝ}
    (hk : IsCovarianceKernel k) :
    IsProjectiveMeasureFamily (α := fun _ : X ↦ ℝ) (gaussianProjectiveFamily m k) :=
  isProjectiveMeasureFamily_gaussianProjectiveFamily m hk

/-- **Section 3.2 Theorem — Kolmogorov Extension Theorem**: let
`{P_I}_{I ⊂ X, |I| < ∞}` be a family of probability measures on `ℝ^I` that is consistent under
marginalization (`IsProjectiveMeasureFamily`). Then there exists a probability space
`(Ω, mΩ, P_lim)` and a measurable stochastic process `f : X → Ω → ℝ` such that for every finite
`I : Finset X`, the joint law of `(f x)_{x ∈ I}` under `P_lim` equals `P I`. -/
theorem kolmogorov_extension_theorem {Y : Type*} (P : ∀ I : Finset Y, Measure (I → ℝ))
    [∀ I, IsProbabilityMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : Y ↦ ℝ) P) :
    ∃ (P_lim : Measure (Y → ℝ)) (_ : IsProbabilityMeasure P_lim)
      (f : Y → (Y → ℝ) → ℝ),
      (∀ x, Measurable (f x)) ∧
      ∀ I : Finset Y, P_lim.map (fun ω (i : I) ↦ f i.1 ω) = P I := by
  refine ⟨MeasureTheory.projectiveLimitExtension (α := fun _ : Y ↦ ℝ) P hP, inferInstance,
    fun x ω ↦ ω x, fun x ↦ measurable_pi_apply x, fun I ↦ ?_⟩
  exact MeasureTheory.map_restrict_projectiveLimit (α := fun _ : Y ↦ ℝ) P hP I

/-- **Section 3.2 — Existence of Gaussian Process from Mean and Covariance Kernel**: for any mean
`m : X → ℝ` and covariance kernel `k : X → X → ℝ`, Kolmogorov extension yields a canonical Gaussian
process on `(X → ℝ, gaussianProcessLaw m k hk)` with exact mean `m`, exact covariance `k`, and
finite-dimensional marginals `gaussianProjectiveFamily m k`. -/
theorem exists_gaussianProcess_of_covarianceKernel (m : X → ℝ) {k : X → X → ℝ}
    (hk : IsCovarianceKernel k) :
    let P_gp := gaussianProcessLaw m k hk
    let f : X → (X → ℝ) → ℝ := fun x ω ↦ ω x
    IsProbabilityMeasure P_gp ∧
      IsGaussianProcess f P_gp ∧
      (∀ x, ∫ ω, f x ω ∂P_gp = m x) ∧
      (∀ x x', cov[f x, f x'; P_gp] = k x x') ∧
      (∀ I : Finset X, P_gp.map (fun ω (i : I) ↦ f i.1 ω) = gaussianProjectiveFamily m k I) :=
  ⟨inferInstance,
    isGaussianProcess_eval_gaussianProcessLaw m k hk,
    integral_eval_gaussianProcessLaw m k hk,
    covariance_eval_gaussianProcessLaw m k hk,
    map_restrict_gaussianProcessLaw m k hk⟩

end ClassicalGaussianProcesses

/-! ### Section 4 & Section 8: Riesz Representation, Covariance Operator, and Discretization -/

section RieszAndCovarianceOperator

section RieszRepresentation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Canonical Riesz representer `h_ℓ ∈ H` of a bounded linear functional `ℓ : H →L[ℝ] ℝ`. -/
def rieszRepresenter (ℓ : H →L[ℝ] ℝ) : H :=
  (InnerProductSpace.toDual ℝ H).symm ℓ

/-- Evaluating `ℓ g` equals the inner product `⟪g, rieszRepresenter ℓ⟫_ℝ`. -/
@[simp]
theorem inner_rieszRepresenter (ℓ : H →L[ℝ] ℝ) (g : H) :
    ⟪g, rieszRepresenter ℓ⟫_ℝ = ℓ g := by
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

/-- Dual norm isometry `‖rieszRepresenter ℓ‖ = ‖ℓ‖`. -/
@[simp]
theorem norm_rieszRepresenter (ℓ : H →L[ℝ] ℝ) :
    ‖rieszRepresenter ℓ‖ = ‖ℓ‖ :=
  (InnerProductSpace.toDual ℝ H).symm.norm_map ℓ

/-- **Theorem — Riesz Representation Theorem**: for every bounded linear
functional `ℓ : H →L[ℝ] ℝ` on a real Hilbert space `H`, there exists a unique `h_ℓ ∈ H` such that
`ℓ g = ⟪g, h_ℓ⟫_ℝ` for all `g ∈ H`. -/
theorem riesz_representation (ℓ : H →L[ℝ] ℝ) :
    ∃! h : H, ∀ g : H, ℓ g = ⟪g, h⟫_ℝ := by
  refine ⟨rieszRepresenter ℓ, fun g ↦ (inner_rieszRepresenter ℓ g).symm, fun h hh ↦ ?_⟩
  refine ext_inner_left ℝ fun g ↦ ?_
  rw [← hh g, inner_rieszRepresenter]

end RieszRepresentation

section RankOneOuter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Section 4.2 — Rank-one outer-product operator** `(u ⊗ v) g := ⟪v, g⟫_ℝ • u`. -/
def rankOneOuter (u v : H) : H →L[ℝ] H :=
  (innerSL ℝ v).smulRight u

/-- Evaluation of `rankOneOuter u v` at `g` gives `⟪v, g⟫_ℝ • u`. -/
@[simp]
theorem rankOneOuter_apply (u v g : H) :
    rankOneOuter u v g = ⟪v, g⟫_ℝ • u := rfl

/-- Inner product identity `⟪h, rankOneOuter u v g⟫_ℝ = ⟪h, u⟫_ℝ * ⟪v, g⟫_ℝ`. -/
theorem inner_rankOneOuter (u v h g : H) :
    ⟪h, rankOneOuter u v g⟫_ℝ = ⟪h, u⟫_ℝ * ⟪v, g⟫_ℝ := by
  rw [rankOneOuter_apply, real_inner_smul_right, mul_comm]

end RankOneOuter

section RandomElementCovariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [CompleteSpace H] in
private theorem integrable_inner_mul_inner [IsFiniteMeasure P] {f : Ω → H} (hf : MemLp f 2 P)
    (h g : H) :
    Integrable (fun ω ↦ ⟪h, f ω - ∫ ω', f ω' ∂P⟫_ℝ * ⟪f ω - ∫ ω', f ω' ∂P, g⟫_ℝ) P := by
  have hsub : MemLp (fun ω ↦ f ω - ∫ ω', f ω' ∂P) 2 P := hf.sub (memLp_const _)
  have h1 : MemLp (fun ω ↦ ⟪h, f ω - ∫ ω', f ω' ∂P⟫_ℝ) 2 P :=
    (innerSL ℝ h).comp_memLp' hsub
  have h2 : MemLp (fun ω ↦ ⟪g, f ω - ∫ ω', f ω' ∂P⟫_ℝ) 2 P :=
    (innerSL ℝ g).comp_memLp' hsub
  refine (h1.integrable_mul h2).congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [real_inner_comm g]

/-- Bounded bilinear covariance form `(g, h) ↦ 𝔼[⟪h, f - m⟫_ℝ ⟪f - m, g⟫_ℝ]` of a
square-integrable random element `f : Ω → H`. -/
def hilbertCovBilin [IsFiniteMeasure P] {f : Ω → H} (hf : MemLp f 2 P) :
    H →L[ℝ] H →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun g ↦
        { toFun := fun h ↦ ∫ ω, ⟪h, f ω - ∫ ω', f ω' ∂P⟫_ℝ * ⟪f ω - ∫ ω', f ω' ∂P, g⟫_ℝ ∂P
          map_add' := fun h₁ h₂ ↦ by
            simp_rw [inner_add_left, add_mul]
            exact integral_add (integrable_inner_mul_inner hf h₁ g)
              (integrable_inner_mul_inner hf h₂ g)
          map_smul' := fun c h ↦ by
            simp_rw [real_inner_smul_left, mul_assoc, integral_const_mul, RingHom.id_apply,
              smul_eq_mul] }
      map_add' := fun g₁ g₂ ↦ by
        ext h
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        simp_rw [inner_add_right, mul_add]
        exact integral_add (integrable_inner_mul_inner hf h g₁)
          (integrable_inner_mul_inner hf h g₂)
      map_smul' := fun c g ↦ by
        ext h
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul]
        have hmul : (fun ω ↦ ⟪h, f ω - ∫ ω', f ω' ∂P⟫_ℝ * ⟪f ω - ∫ ω', f ω' ∂P, c • g⟫_ℝ) =
            fun ω ↦ c * (⟪h, f ω - ∫ ω', f ω' ∂P⟫_ℝ * ⟪f ω - ∫ ω', f ω' ∂P, g⟫_ℝ) := by
          ext ω
          rw [real_inner_smul_right]
          ring
        rw [hmul, integral_const_mul] }
    (∫ ω, ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2 ∂P)
    fun g h ↦ by
      have hsub : MemLp (fun ω ↦ f ω - ∫ ω', f ω' ∂P) 2 P := hf.sub (memLp_const _)
      have hsq : Integrable (fun ω ↦ ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2) P :=
        hsub.integrable_norm_pow (by norm_num)
      calc
        ‖∫ ω, ⟪h, f ω - ∫ ω', f ω' ∂P⟫_ℝ * ⟪f ω - ∫ ω', f ω' ∂P, g⟫_ℝ ∂P‖
            ≤ ∫ ω, ‖⟪h, f ω - ∫ ω', f ω' ∂P⟫_ℝ * ⟪f ω - ∫ ω', f ω' ∂P, g⟫_ℝ‖ ∂P :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ ω, (‖g‖ * ‖h‖) * ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2 ∂P := by
          refine integral_mono (integrable_inner_mul_inner hf h g).norm
            (hsq.const_mul _) fun ω ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          have b1 : |⟪h, f ω - ∫ ω', f ω' ∂P⟫_ℝ| ≤ ‖h‖ * ‖f ω - ∫ ω', f ω' ∂P‖ :=
            abs_real_inner_le_norm _ _
          have b2 : |⟪f ω - ∫ ω', f ω' ∂P, g⟫_ℝ| ≤ ‖f ω - ∫ ω', f ω' ∂P‖ * ‖g‖ :=
            abs_real_inner_le_norm _ _
          calc
            |⟪h, f ω - ∫ ω', f ω' ∂P⟫_ℝ| * |⟪f ω - ∫ ω', f ω' ∂P, g⟫_ℝ|
                ≤ (‖h‖ * ‖f ω - ∫ ω', f ω' ∂P‖) * (‖f ω - ∫ ω', f ω' ∂P‖ * ‖g‖) :=
              mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
            _ = (‖g‖ * ‖h‖) * ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2 := by ring
        _ = (∫ ω, ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2 ∂P) * ‖g‖ * ‖h‖ := by
          rw [integral_const_mul]
          ring

/-- **Section 4.2 — Hilbert-space covariance operator** `𝒞 : H →L[ℝ] H` of a square-integrable
random element `f : Ω → H` with Bochner mean `m = 𝔼[f]`. -/
def hilbertCovOperator [IsFiniteMeasure P] {f : Ω → H} (hf : MemLp f 2 P) : H →L[ℝ] H :=
  InnerProductSpace.continuousLinearMapOfBilin (hilbertCovBilin hf)

/-- **Section 4.2 Bilinear Expectation Identity** (MainMain.tex Eq. (303)–(306)):
`⟪h, 𝒞 g⟫_ℝ = 𝔼[⟪h, f - m⟫_ℝ ⟪f ω - m, g⟫_ℝ]` for all `h, g ∈ H`. -/
theorem inner_hilbertCovOperator_eq_expectation [IsFiniteMeasure P] {f : Ω → H}
    (hf : MemLp f 2 P) (h g : H) :
    let m := ∫ ω, f ω ∂P
    ⟪h, hilbertCovOperator hf g⟫_ℝ = ∫ ω, ⟪h, f ω - m⟫_ℝ * ⟪f ω - m, g⟫_ℝ ∂P := by
  rw [real_inner_comm]
  exact InnerProductSpace.continuousLinearMapOfBilin_apply (hilbertCovBilin hf) g h

/-- **Section 4.2 Strong Bochner Outer-Product Expectation** (MainMain.tex Eq. (299)):
`𝒞 g = 𝔼[((f - m) ⊗ (f - m)) g]` in the Bochner integral on `H`. -/
theorem hilbertCovOperator_apply_eq_bochner_outer [IsFiniteMeasure P] {f : Ω → H}
    (hf : MemLp f 2 P) (g : H) :
    let m := ∫ ω, f ω ∂P
    hilbertCovOperator hf g = ∫ ω, rankOneOuter (f ω - m) (f ω - m) g ∂P := by
  intro m
  have hsub : MemLp (fun ω ↦ f ω - m) 2 P := hf.sub (memLp_const _)
  have hint : Integrable (fun ω ↦ rankOneOuter (f ω - m) (f ω - m) g) P := by
    have hnorm : Integrable (fun ω ↦ ‖g‖ * ‖f ω - m‖ ^ 2) P :=
      (hsub.integrable_norm_pow (by norm_num)).const_mul ‖g‖
    have hsc : AEStronglyMeasurable (fun ω ↦ ⟪g, f ω - m⟫_ℝ) P :=
      ((innerSL ℝ g).comp_memLp' hsub).aestronglyMeasurable
    have hsc' : AEStronglyMeasurable (fun ω ↦ ⟪f ω - m, g⟫_ℝ) P :=
      hsc.congr (ae_of_all _ fun ω ↦ real_inner_comm _ _)
    have haesm : AEStronglyMeasurable (fun ω ↦ rankOneOuter (f ω - m) (f ω - m) g) P :=
      hsc'.smul hsub.aestronglyMeasurable
    refine hnorm.mono' haesm (ae_of_all _ fun ω ↦ ?_)
    calc
      ‖rankOneOuter (f ω - m) (f ω - m) g‖ = |⟪f ω - m, g⟫_ℝ| * ‖f ω - m‖ := by
        rw [rankOneOuter_apply, norm_smul, Real.norm_eq_abs]
      _ ≤ (‖f ω - m‖ * ‖g‖) * ‖f ω - m‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      _ = ‖g‖ * ‖f ω - m‖ ^ 2 := by ring
  refine ext_inner_left ℝ fun h ↦ ?_
  rw [inner_hilbertCovOperator_eq_expectation hf h g]
  have hcomm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ h) hint
  dsimp only [innerSL_apply_apply] at hcomm
  rw [← hcomm]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ (inner_rankOneOuter _ _ h g).symm)

/-- **Section 4.2 Functional Covariance Identity** (MainMain.tex Eq. (310)): for bounded linear
functionals `ℓ₁, ℓ₂ : H →L[ℝ] ℝ` with Riesz representers `h_{ℓ₁}, h_{ℓ₂}`,
`Cov(ℓ₁(f), ℓ₂(f)) = ⟪h_{ℓ₁}, 𝒞 h_{ℓ₂}⟫_ℝ`. -/
theorem cov_linearFunctional_eq_inner_hilbertCovOperator [IsProbabilityMeasure P] {f : Ω → H}
    (hf : MemLp f 2 P) (ℓ₁ ℓ₂ : H →L[ℝ] ℝ) :
    cov[fun ω ↦ ℓ₁ (f ω), fun ω ↦ ℓ₂ (f ω); P] =
      ⟪rieszRepresenter ℓ₁, hilbertCovOperator hf (rieszRepresenter ℓ₂)⟫_ℝ := by
  rw [ProbabilityTheory.covariance, inner_hilbertCovOperator_eq_expectation hf]
  have hm1 : (∫ ω, ℓ₁ (f ω) ∂P) = ℓ₁ (∫ ω, f ω ∂P) :=
    ℓ₁.integral_comp_comm (hf.integrable one_le_two)
  have hm2 : (∫ ω, ℓ₂ (f ω) ∂P) = ℓ₂ (∫ ω, f ω ∂P) :=
    ℓ₂.integral_comp_comm (hf.integrable one_le_two)
  rw [hm1, hm2]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [← map_sub ℓ₁, ← map_sub ℓ₂, ← inner_rieszRepresenter ℓ₁, ← inner_rieszRepresenter ℓ₂,
    real_inner_comm (f ω - ∫ ω', f ω' ∂P) (rieszRepresenter ℓ₁)]

/-- **Section 8 — General bounded-linear-functional discretization**: if
`f : Ω → H` is a Gaussian random element (`HasGaussianLaw f P`) with Bochner mean `m = 𝔼[f]` and
`ℓ : ι → (H →L[ℝ] ℝ)` is a finite family of bounded linear functionals with Riesz representers
`h_i = rieszRepresenter (ℓ i)`, then `f_ℓ := (ℓ_i(f))_{i ∈ ι}` is multivariate Gaussian with mean
`(⟪m, h_i⟫_ℝ)_i` and covariance `(⟪h_i, 𝒞 h_j⟫_ℝ)_{i,j}`. -/
theorem linearFunctional_discretization_hasLaw [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Ω → H} (hf_meas : Measurable f) (hf_gauss : HasGaussianLaw f P)
    (ℓ : ι → (H →L[ℝ] ℝ)) :
    let hf_lp : MemLp f 2 P := hf_gauss.memLp_two
    let m := ∫ ω, f ω ∂P
    HasLaw (fun ω ↦ toLp 2 fun i ↦ ℓ i (f ω))
      (multivariateGaussian (toLp 2 fun i ↦ ⟪m, rieszRepresenter (ℓ i)⟫_ℝ)
        (Matrix.of fun i j ↦
          ⟪rieszRepresenter (ℓ i), hilbertCovOperator hf_lp (rieszRepresenter (ℓ j))⟫_ℝ)) P := by
  intro hf_lp m
  let L : H →L[ℝ] EuclideanSpace ℝ ι :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ℓ)
  have hV_eq : (fun ω ↦ toLp 2 fun i ↦ ℓ i (f ω)) = fun ω ↦ L (f ω) := by
    ext ω i
    rfl
  have hV_gauss : HasGaussianLaw (fun ω ↦ toLp 2 fun i ↦ ℓ i (f ω)) P := by
    rw [hV_eq]
    exact hf_gauss.map L
  have hV_meas : Measurable (fun ω ↦ toLp 2 fun i ↦ ℓ i (f ω)) :=
    L.continuous.measurable.comp hf_meas
  have hlaw := hasLaw_multivariateGaussian_of_hasGaussianLaw hV_meas hV_gauss
  have hmean : (toLp 2 fun i ↦ ∫ ω, (toLp 2 fun j ↦ ℓ j (f ω)) i ∂P) =
      toLp 2 fun i ↦ ⟪m, rieszRepresenter (ℓ i)⟫_ℝ := by
    ext i
    change (∫ ω, ℓ i (f ω) ∂P) = ⟪m, rieszRepresenter (ℓ i)⟫_ℝ
    rw [(ℓ i).integral_comp_comm (hf_lp.integrable one_le_two), inner_rieszRepresenter]
  have hcov : (Matrix.of fun i j : ι ↦
        cov[fun ω ↦ (toLp 2 fun r ↦ ℓ r (f ω)) i,
          fun ω ↦ (toLp 2 fun r ↦ ℓ r (f ω)) j; P]) =
      Matrix.of fun i j ↦
        ⟪rieszRepresenter (ℓ i), hilbertCovOperator hf_lp (rieszRepresenter (ℓ j))⟫_ℝ := by
    ext i j
    exact cov_linearFunctional_eq_inner_hilbertCovOperator hf_lp (ℓ i) (ℓ j)
  rwa [hmean, hcov] at hlaw

end RandomElementCovariance

end RieszAndCovarianceOperator

/-! ### Section 5: Mercer Theory and Karhunen–Loève Expansion -/

section MercerAndKarhunenLoeve

/-- **Section 5.1 — Integral operator** `T_k : L²(X, μ) →L[ℝ] L²(X, μ)` associated with a
continuous kernel `k : C(X × X, ℝ)` on a compact metric space `X` with finite Borel measure `μ`. -/
def kernelIntegralOp {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (k : C(X × X, ℝ)) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  hilbertSchmidtIntegralCLM (k.toLp 2 (μ.prod μ) ℝ)

/-- Pointwise almost-everywhere integral action `(T_k g)(x) = ∫ k(x, x') g(x') dμ(x')`. -/
theorem kernelIntegralOp_ae_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (k : C(X × X, ℝ)) (g : Lp ℝ 2 μ) :
    (kernelIntegralOp μ k g : X → ℝ) =ᵐ[μ] fun x ↦ ∫ x', k (x, x') * g x' ∂μ := by
  have hae := hilbertSchmidtIntegralCLM_eq_iff.mp (rfl : kernelIntegralOp μ k g = _)
  filter_upwards [hae.symm,
    Measure.ae_ae_of_ae_prod (k.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ))] with x hx hkx
  rw [hx]
  refine integral_congr_ae (hkx.mono fun x' hx' ↦ ?_)
  dsimp only
  rw [hx']

/-- **Section 5.1 — Compactness, self-adjointness, and positivity of `T_k`**: on a compact metric
space `X` with finite Borel measure `μ`, if `k : C(X × X, ℝ)` has positive-semidefinite finite Gram
matrices, then `T_k` is compact, self-adjoint, and positive on `L²(X, μ)`. -/
theorem kernelIntegralOp_compact_selfAdjoint_positive {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {k : C(X × X, ℝ)}
    (hk_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ k (x i, x j)).PosSemidef) :
    IsCompactOperator (kernelIntegralOp μ k) ∧
      IsSelfAdjoint (kernelIntegralOp μ k) ∧
      (kernelIntegralOp μ k).IsPositive := by
  have hpos : (hilbertSchmidtIntegralCLM (k.toLp 2 (μ.prod μ) ℝ)).IsPositive :=
    isPositive_hilbertSchmidtIntegralCLM_of_posSemidef hk_psd
  exact ⟨isCompactOperator_hilbertSchmidtIntegralCLM _, hpos.isSelfAdjoint, hpos⟩

/-- **Section 5.2 — Mercer Spectral Expansion Theorem**: for a continuous
positive-semidefinite kernel `k : C(X × X, ℝ)` on a compact metric space `X` equipped with a finite
open-positive Borel measure `μ`, there exist nonnegative antitone summable eigenvalues `lam : ℕ → ℝ`
and continuous eigenfunctions `ψ : ℕ → C(X, ℝ)` orthonormal on positive modes in `L²(X, μ)` such
that `k(x, x') = ∑_{i=0}^∞ lam_i ψ_i(x) ψ_i(x')` converges both absolutely at every `(x, x')` and
uniformly on `X × X`. -/
theorem mercer_expansion_theorem {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {k : C(X × X, ℝ)}
    (hk_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ k (x i, x j)).PosSemidef) :
    ∃ (lam : ℕ → ℝ) (ψ : ℕ → C(X, ℝ)),
      (∀ i, 0 ≤ lam i) ∧
      Antitone lam ∧
      Summable lam ∧
      (∑' i, lam i = ∫ x, k (x, x) ∂μ) ∧
      (∀ i j, i ≠ j → ∫ x, ψ i x * ψ j x ∂μ = 0) ∧
      (∀ i, 0 < lam i → ∫ x, (ψ i x) ^ 2 ∂μ = 1) ∧
      (∀ i x, ∫ x', k (x, x') * ψ i x' ∂μ = lam i * ψ i x) ∧
      (∀ x x' : X, Summable fun i ↦ |lam i * ψ i x * ψ i x'|) ∧
      (∀ x x' : X, HasSum (fun i ↦ lam i * ψ i x * ψ i x') (k (x, x'))) ∧
      TendstoUniformly
        (fun N (p : X × X) ↦ ∑ i ∈ Finset.range N, lam i * ψ i p.1 * ψ i p.2) k atTop := by
  obtain ⟨lam, ψ, hnn, hanti, hsum, htr, _, horth, hnorm, heig, hpt, hunif⟩ :=
    MeasureTheory.exists_mercer_expansion (μ := μ) hk_psd
  refine ⟨lam, ψ, hnn, hanti, hsum, htr, horth, hnorm, heig, fun x x' ↦ ?_, hpt, hunif⟩
  have hxx : Summable (fun i ↦ lam i * (ψ i x) ^ 2) := by
    simpa [sq, mul_assoc] using (hpt x x).summable
  have hx'x' : Summable (fun i ↦ lam i * (ψ i x') ^ 2) := by
    simpa [sq, mul_assoc] using (hpt x' x').summable
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ ?_)
    ((hxx.add hx'x').mul_left (1 / 2 : ℝ))
  have h2ab : 2 * (|ψ i x| * |ψ i x'|) ≤ (ψ i x) ^ 2 + (ψ i x') ^ 2 := by
    have hsq : 0 ≤ (|ψ i x| - |ψ i x'|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (ψ i x), sq_abs (ψ i x')]
  rw [abs_mul, abs_mul, abs_of_nonneg (hnn i), mul_assoc]
  nlinarith [hnn i]

/-- **Section 5.3 — Pointwise `L²(Ω)` Karhunen–Loève Representation**: let
`(lam_i, ψ_i)` satisfy `lam_i ≥ 0` and `HasSum (fun i ↦ lam_i ψ_i(x) ψ_i(x')) (k x x')` for all
`x, x' ∈ X`, and let `z_i` be i.i.d. `𝒩(0, 1)` random variables on `(Ω, P)`. Then there exists a
family `f : X → Ω → ℝ` of square-integrable centered random variables such that for every `x ∈ X`,
the partial sums `∑_{i < N} √lam_i z_i ψ_i(x)` converge to `f x` in `L²(Ω, P)` and
`Cov(f(x), f(x')) = k(x, x')` for all `x, x' ∈ X`. -/
theorem karhunen_loeve_pointwise_L2 {X Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : X → X → ℝ} {lam : ℕ → ℝ} {ψ : ℕ → X → ℝ}
    (hlam : ∀ i, 0 ≤ lam i)
    (hmercer : ∀ x x' : X, HasSum (fun i ↦ lam i * ψ i x * ψ i x') (k x x'))
    {z : ℕ → Ω → ℝ} (hz_law : ∀ i, HasLaw (z i) (gaussianReal 0 1) P)
    (hz_indep : iIndepFun z P) :
    ∃ f : X → Ω → ℝ,
      (∀ x, MemLp (f x) 2 P) ∧
      (∀ x, ∫ ω, f x ω ∂P = 0) ∧
      (∀ x, Tendsto (fun N : ℕ ↦
        ∫ ω, ((∑ i ∈ Finset.range N, √(lam i) * z i ω * ψ i x) - f x ω) ^ 2 ∂P)
        atTop (𝓝 0)) ∧
      (∀ x x', cov[f x, f x'; P] = k x x') := by
  have hz_lp (i : ℕ) : MemLp (z i) 2 P := (hz_law i).hasGaussianLaw.memLp_two
  have hz_mean (i : ℕ) : ∫ ω, z i ω ∂P = 0 := by
    rw [(hz_law i).integral_eq, integral_id_gaussianReal]
  have hz_var (i : ℕ) : Var[z i; P] = 1 := by
    have hv := (hz_law i).variance_eq
    simpa [variance_id_gaussianReal] using hv
  have hz_sq (i : ℕ) : ∫ ω, z i ω ^ 2 ∂P = 1 := by
    have hv := variance_eq_integral (hz_lp i).aemeasurable
    rw [hz_mean i] at hv
    simp only [sub_zero] at hv
    linarith [hz_var i]
  have hz_cov_zero {i j : ℕ} (hij : i ≠ j) : ∫ ω, z i ω * z j ω ∂P = 0 := by
    have hcov := (hz_indep.indepFun hij).covariance_eq_zero (hz_lp i) (hz_lp j)
    rw [ProbabilityTheory.covariance, hz_mean i, hz_mean j] at hcov
    simpa only [sub_zero] using hcov
  let Z : ℕ → Lp ℝ 2 P := fun i ↦ (hz_lp i).toLp (z i)
  have hZ_inner (i j : ℕ) : ⟪Z i, Z j⟫_ℝ = if i = j then 1 else 0 := by
    rw [L2.inner_def]
    have hae : (fun ω ↦ ⟪Z i ω, Z j ω⟫_ℝ) =ᵐ[P] fun ω ↦ z i ω * z j ω := by
      filter_upwards [(hz_lp i).coeFn_toLp, (hz_lp j).coeFn_toLp] with ω hi hj
      dsimp only [Z]
      rw [RCLike.inner_apply, conj_trivial, hi, hj, mul_comm]
    rw [integral_congr_ae hae]
    split_ifs with h
    · subst h
      simpa [sq] using hz_sq i
    · exact hz_cov_zero h
  let c (x : X) (i : ℕ) : ℝ := √(lam i) * ψ i x
  have hc_summable (x : X) : Summable fun i ↦ c x i • Z i := by
    have hsq_sum : Summable fun i ↦ lam i * (ψ i x) ^ 2 := by
      simpa [sq, mul_assoc] using (hmercer x x).summable
    refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
    obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.1 hsq_sum (ε ^ 2) (by positivity)
    refine ⟨s₀, fun t hdisj ↦ ?_⟩
    have hnorm_t : ‖∑ i ∈ t, c x i • Z i‖ ^ 2 = ∑ i ∈ t, lam i * (ψ i x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i
        (fun j _ hji ↦ by
          have hij : i ≠ j := hji.symm
          simp [real_inner_smul_left, real_inner_smul_right, hZ_inner i j, hij])
        (fun hi' ↦ (hi' hi).elim)]
      simp only [real_inner_smul_left, real_inner_smul_right, hZ_inner i i, ↓reduceIte, mul_one]
      dsimp only [c]
      calc
        (√(lam i) * ψ i x) * (√(lam i) * ψ i x)
            = (√(lam i) * √(lam i)) * (ψ i x) ^ 2 := by ring
        _ = lam i * (ψ i x) ^ 2 := by rw [Real.mul_self_sqrt (hlam i)]
    have ht_lt : ∑ i ∈ t, lam i * (ψ i x) ^ 2 < ε ^ 2 := by
      simpa [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hlam i) (sq_nonneg _))] using hs₀ t hdisj
    have hlt : ‖∑ i ∈ t, c x i • Z i‖ ^ 2 < ε ^ 2 := hnorm_t ▸ ht_lt
    nlinarith [norm_nonneg (∑ i ∈ t, c x i • Z i)]
  let F (x : X) : Lp ℝ 2 P := ∑' i, c x i • Z i
  have hF_mean (x : X) : ∫ ω, (F x : Ω → ℝ) ω ∂P = 0 := by
    let oneLp : Lp ℝ 2 P := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
    have hint_eq : (∫ ω, (F x : Ω → ℝ) ω ∂P) = ⟪oneLp, F x⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with ω h1ω
      dsimp only [oneLp]
      rw [RCLike.inner_apply, conj_trivial, h1ω, mul_one]
    rw [hint_eq]
    change (innerSL ℝ oneLp) (∑' i, c x i • Z i) = 0
    rw [ContinuousLinearMap.map_tsum (innerSL ℝ oneLp) (hc_summable x)]
    have hterm (i : ℕ) : (innerSL ℝ oneLp) (c x i • Z i) = 0 := by
      dsimp only [innerSL_apply_apply]
      rw [real_inner_smul_right, L2.inner_def]
      have hae : (fun ω ↦ ⟪oneLp ω, Z i ω⟫_ℝ) =ᵐ[P] z i := by
        filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, (hz_lp i).coeFn_toLp] with ω h1ω hzω
        dsimp only [oneLp, Z]
        rw [RCLike.inner_apply, conj_trivial, h1ω, hzω, mul_one]
      rw [integral_congr_ae hae, hz_mean i, mul_zero]
    simp [hterm]
  refine ⟨fun x ↦ F x, fun x ↦ Lp.memLp (F x), hF_mean, fun x ↦ ?_, fun x x' ↦ ?_⟩
  · have hzero : ‖(∑' i, c x i • Z i) - F x‖ ^ 2 = 0 := by simp [F]
    have htend : Tendsto (fun N : ℕ ↦ ‖(∑ i ∈ Finset.range N, c x i • Z i) - F x‖ ^ 2)
        atTop (𝓝 0) := by
      rw [← hzero]
      exact (((hc_summable x).hasSum.tendsto_sum_nat.sub_const (F x)).norm.pow 2)
    refine htend.congr fun N ↦ ?_
    set D : Lp ℝ 2 P := (∑ i ∈ Finset.range N, c x i • Z i) - F x
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (∑ i ∈ Finset.range N, c x i • Z i) (F x),
      Lp.coeFn_finsetSum (Finset.range N) (fun i ↦ c x i • Z i),
      (ae_ball_iff (Finset.range N).countable_toSet).2 fun i _ ↦
        Lp.coeFn_smul (c x i) (Z i),
      (ae_ball_iff (Finset.range N).countable_toSet).2 fun i _ ↦ (hz_lp i).coeFn_toLp]
      with ω hsub hsum hsmul hzω
    have hDω : (D : Ω → ℝ) ω =
        (∑ i ∈ Finset.range N, √(lam i) * z i ω * ψ i x) - (F x : Ω → ℝ) ω := by
      dsimp only [D]
      rw [hsub, Pi.sub_apply, hsum, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hsmul i hi, Pi.smul_apply, smul_eq_mul, hzω i hi]
      dsimp only [c]
      ring
    rw [RCLike.inner_apply, conj_trivial, hDω, sq]
  · rw [ProbabilityTheory.covariance, hF_mean x, hF_mean x']
    have hinner_F : (∫ ω, ((F x : Ω → ℝ) ω - 0) * ((F x' : Ω → ℝ) ω - 0) ∂P) =
        ⟪F x, F x'⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp [mul_comm]
    rw [hinner_F]
    have hlim1 : Tendsto (fun N : ℕ ↦ ⟪∑ i ∈ Finset.range N, c x i • Z i,
          ∑ j ∈ Finset.range N, c x' j • Z j⟫_ℝ) atTop (𝓝 ⟪F x, F x'⟫_ℝ) :=
      Filter.Tendsto.inner (hc_summable x).hasSum.tendsto_sum_nat
        (hc_summable x').hasSum.tendsto_sum_nat
    have hdiag (N : ℕ) : ⟪∑ i ∈ Finset.range N, c x i • Z i,
          ∑ j ∈ Finset.range N, c x' j • Z j⟫_ℝ =
        ∑ i ∈ Finset.range N, lam i * ψ i x * ψ i x' := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i
        (fun j _ hji ↦ by
          have hij : i ≠ j := hji.symm
          simp [real_inner_smul_left, real_inner_smul_right, hZ_inner i j, hij])
        (fun hi' ↦ (hi' hi).elim)]
      simp only [real_inner_smul_left, real_inner_smul_right, hZ_inner i i, ↓reduceIte, mul_one]
      dsimp only [c]
      calc
        (√(lam i) * ψ i x') * (√(lam i) * ψ i x)
            = (√(lam i) * √(lam i)) * ψ i x * ψ i x' := by ring
        _ = lam i * ψ i x * ψ i x' := by rw [Real.mul_self_sqrt (hlam i)]
    simp_rw [hdiag] at hlim1
    exact tendsto_nhds_unique hlim1 (hmercer x x').tendsto_sum_nat

/-- **Section 5.3 — Hilbert-space `L²(Ω; L²(X, μ))` Karhunen–Loève
Convergence**: under `∑_{i=0}^∞ lam_i < ∞` (`Summable lam`), orthonormal modes `ψ : ℕ → Lp ℝ 2 μ`,
and i.i.d. `𝒩(0, 1)` random variables `z_i`, the series `∑_{i=0}^∞ √lam_i z_i ψ_i` converges in
mean-square `L²(Ω; L²(X, μ))` norm. -/
theorem karhunen_loeve_hilbert_L2 {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X} {P : Measure Ω} [IsProbabilityMeasure P]
    {ψ : ℕ → Lp ℝ 2 μ} (hψ : Orthonormal ℝ ψ)
    {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hsum : Summable lam)
    {z : ℕ → Ω → ℝ} (hz_law : ∀ i, HasLaw (z i) (gaussianReal 0 1) P) :
    ∃ Θ : Ω → Lp ℝ 2 μ, MemLp Θ 2 P ∧
      Tendsto (fun N : ℕ ↦
        ∫ ω, ‖(∑ i ∈ Finset.range N, (√(lam i) * z i ω) • ψ i) - Θ ω‖ ^ 2 ∂P)
        atTop (𝓝 0) ∧
      ∀ i, (fun ω ↦ ⟪Θ ω, ψ i⟫_ℝ) =ᵐ[P] fun ω ↦ √(lam i) * z i ω := by
  have hz_lp (i : ℕ) : MemLp (z i) 2 P := (hz_law i).hasGaussianLaw.memLp_two
  have hz_sq (i : ℕ) : ∫ ω, z i ω ^ 2 ∂P ≤ 1 := by
    have hm : ∫ ω, z i ω ∂P = 0 := by rw [(hz_law i).integral_eq, integral_id_gaussianReal]
    have hv : Var[z i; P] = 1 := by simpa [variance_id_gaussianReal] using (hz_law i).variance_eq
    have hv_eq := variance_eq_integral (hz_lp i).aemeasurable
    rw [hm] at hv_eq
    simp only [sub_zero] at hv_eq
    linarith
  obtain ⟨Θ, hΘ, _, hint, hcoord⟩ :=
    ProbabilityTheory.exists_karhunenLoeve_limit_nat (0 : Lp ℝ 2 μ) hψ hlam hsum hz_lp hz_sq
  refine ⟨Θ, hΘ, ?_, fun i ↦ ?_⟩
  · simpa [zero_add] using hint
  · simpa [sub_zero] using hcoord i

end MercerAndKarhunenLoeve

/-! ### Section 6: Positive Definite Kernels and Moore–Aronszajn Theorem -/

section MooreAronszajn

variable {X : Type*}

/-- **Section 6.1 — Positive definite kernel characterization**: a real kernel `k : X → X → ℝ` is
symmetric and satisfies `∑_{i,j} a_i a_j k(x_i, x_j) ≥ 0` for all finite node tuples `x` and real
weights `a` if and only if `Matrix.PosSemidef k` holds. -/
theorem posDefKernel_iff_posSemidef {k : X → X → ℝ} :
    ((∀ x y, k x y = k y x) ∧
      ∀ (n : ℕ) (x : Fin n → X) (a : Fin n → ℝ),
        0 ≤ ∑ i, ∑ j, a i * a j * k (x i) (x j)) ↔
      Matrix.PosSemidef k := by
  constructor
  · rintro ⟨hsymm, hquad⟩
    refine ⟨Matrix.IsHermitian.ext fun x y ↦ ?_, fun f ↦ ?_⟩
    · rw [star_trivial]
      exact hsymm y x
    · classical
      let e : Fin f.support.card ≃ f.support := (Finset.equivFin f.support).symm
      have h0 := hquad f.support.card (fun r ↦ (e r).1) (fun r ↦ f (e r).1)
      have hsum : (∑ i : Fin f.support.card, ∑ j : Fin f.support.card,
            f (e i).1 * f (e j).1 * k (e i).1 (e j).1) =
          f.sum fun a x ↦ f.sum fun b y ↦ star x * k a b * y := by
        simp only [Finsupp.sum, star_trivial]
        rw [Equiv.sum_comp e fun i : f.support ↦
          ∑ j : Fin f.support.card, f i.1 * f (e j).1 * k i.1 (e j).1]
        rw [Finset.sum_coe_sort f.support fun a ↦
          ∑ j : Fin f.support.card, f a * f (e j).1 * k a (e j).1]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Equiv.sum_comp e fun j : f.support ↦ f a * f j.1 * k a j.1]
        rw [Finset.sum_coe_sort f.support fun b ↦ f a * f b * k a b]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rwa [hsum] at h0
  · intro hk
    refine ⟨fun x y ↦ ?_, fun n x a ↦ ?_⟩
    · have h := hk.1.apply y x
      rwa [star_trivial] at h
    have hinner : (∑ i : Fin n, ∑ j : Fin n, a i * a j * k (x i) (x j)) =
        ⟪∑ i : Fin n, a i • hk.kolmogorovFeature (x i),
          ∑ j : Fin n, a j • hk.kolmogorovFeature (x j)⟫_ℝ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, hk.inner_kolmogorovFeature]
      ring
    rw [hinner]
    exact real_inner_self_nonneg

/-- **Section 6.2 — Canonical Moore–Aronszajn Hilbert Space `ℋ_k`**:
realized via `hk.KolmogorovSpace` equipped with `Matrix.PosSemidef.rkhs`. -/
abbrev MooreAronszajnSpace {k : X → X → ℝ} (hk : Matrix.PosSemidef k) :=
  hk.KolmogorovSpace

/-- **Section 6.2 & 6.3 — Canonical feature map / kernel section** `φ(x) := k(·, x) ∈ ℋ_k`. -/
def mooreAronszajnFeature {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (x : X) :
    MooreAronszajnSpace hk :=
  hk.kolmogorovFeature x

/-- Pointwise evaluation of the kernel section `(mooreAronszajnFeature hk x) y = k y x`. -/
theorem mooreAronszajnFeature_apply {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (x y : X) :
    let _ : RKHS ℝ (MooreAronszajnSpace hk) X ℝ := hk.rkhs
    mooreAronszajnFeature hk x y = k y x := by
  intro
  rw [Matrix.PosSemidef.rkhs_apply hk, mooreAronszajnFeature, hk.inner_kolmogorovFeature]

/-- **Section 6.2 — Reproducing Property of `MooreAronszajnSpace`**:
`f x = ⟪f, k(·, x)⟫_{ℋ_k}` for every `f ∈ ℋ_k` and `x ∈ X`. -/
theorem mooreAronszajn_reproducing {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (f : MooreAronszajnSpace hk) (x : X) :
    let _ : RKHS ℝ (MooreAronszajnSpace hk) X ℝ := hk.rkhs
    f x = ⟪f, mooreAronszajnFeature hk x⟫_ℝ := by
  intro
  rw [Matrix.PosSemidef.rkhs_apply hk, mooreAronszajnFeature, real_inner_comm]

/-- **Section 6.3 — Feature inner product and Gram matrix identity** (MainMain.tex Eq. (378)–(382)):
`k x x' = ⟪φ(x), φ(x')⟫_{ℋ_k}` and `(K_{XX})_{ij} = ⟪φ(x_i), φ(x_j)⟫_{ℋ_k}`. -/
theorem mooreAronszajn_feature_inner_and_gram {k : X → X → ℝ} (hk : Matrix.PosSemidef k) :
    (∀ x x' : X, k x x' = ⟪mooreAronszajnFeature hk x, mooreAronszajnFeature hk x'⟫_ℝ) ∧
      ∀ {ι : Type*} (x : ι → X) (i j : ι),
        (Matrix.of fun r s ↦ k (x r) (x s)) i j =
          ⟪mooreAronszajnFeature hk (x i), mooreAronszajnFeature hk (x j)⟫_ℝ := by
  refine ⟨fun x x' ↦ (hk.inner_kolmogorovFeature x x').symm, fun x i j ↦ ?_⟩
  simp only [Matrix.of_apply]
  exact (hk.inner_kolmogorovFeature (x i) (x j)).symm

/-- **Theorem — Moore–Aronszajn Existence and Uniqueness Theorem**:
1. For every positive-semidefinite kernel `k : X → X → ℝ`, `MooreAronszajnSpace hk` (`hk.rkhs`) is a
   complete reproducing kernel Hilbert space of functions `X → ℝ` containing `k(·, x)` with
   reproducing property `f(x) = ⟪f, k(·, x)⟫_{ℋ_k}` and reproducing kernel `k`.
2. **Uniqueness**: for any two complete real reproducing kernel Hilbert spaces `H₁` and `H₂` on `X`
   with scalar reproducing kernel `k`, they realize the exact same set of functions `X → ℝ` and
   there exists a unique linear isometry equivalence `Φ : H₁ ≃ₗᵢ[ℝ] H₂` preserving all point
   evaluations. -/
theorem moore_aronszajn_theorem {k : X → X → ℝ} (hk : Matrix.PosSemidef k) :
    let _ : RKHS ℝ (MooreAronszajnSpace hk) X ℝ := hk.rkhs
    (∀ x : X, (RKHS.coeCLM ℝ (mooreAronszajnFeature hk x) : X → ℝ) = fun y ↦ k y x) ∧
    (∀ (f : MooreAronszajnSpace hk) (x : X), f x = ⟪f, mooreAronszajnFeature hk x⟫_ℝ) ∧
    (∀ (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
        [RKHS ℝ H₁ X ℝ] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
        [RKHS ℝ H₂ X ℝ],
        (∀ x y : X, RKHS.kernel H₁ x y 1 = k x y) →
        (∀ x y : X, RKHS.kernel H₂ x y 1 = k x y) →
        Set.range (fun f : H₁ ↦ (RKHS.coeCLM ℝ f : X → ℝ)) =
          Set.range (fun g : H₂ ↦ (RKHS.coeCLM ℝ g : X → ℝ)) ∧
        ∃! Φ : H₁ ≃ₗᵢ[ℝ] H₂, ∀ f : H₁, RKHS.coeCLM ℝ (Φ f) = RKHS.coeCLM ℝ f) := by
  let _ : RKHS ℝ (MooreAronszajnSpace hk) X ℝ := hk.rkhs
  refine ⟨fun x ↦ funext fun y ↦ mooreAronszajnFeature_apply hk x y,
    mooreAronszajn_reproducing hk, fun H₁ H₂ _ _ _ _ _ _ _ _ hk₁ hk₂ ↦ ?_⟩
  have hker_eq : RKHS.kernel H₁ = RKHS.kernel H₂ := by
    ext x y
    exact (hk₁ x y).trans (hk₂ x y).symm
  obtain ⟨Φ, hΦ⟩ :=
    (RKHS.exists_linearIsometryEquiv_coe_eq_iff_kernel_eq (H₁ := H₁) (H₂ := H₂)).mpr hker_eq
  have hΦ_coe (f : H₁) : RKHS.coeCLM ℝ (Φ f) = RKHS.coeCLM ℝ f := funext (hΦ f)
  refine ⟨?_, Φ, hΦ_coe, fun Ψ hΨ ↦ ?_⟩
  · ext fn
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨Φ f, hΦ_coe f⟩
    · rintro ⟨g, rfl⟩
      refine ⟨Φ.symm g, ?_⟩
      simpa using (hΦ_coe (Φ.symm g)).symm
  · refine LinearIsometryEquiv.ext fun f ↦ ?_
    exact RKHS.coeCLM_injective (H := H₂) ((hΨ f).trans (hΦ_coe f).symm)

end MooreAronszajn

end Papers.arxiv_2602_13871
