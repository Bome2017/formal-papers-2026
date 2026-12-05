module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengbo Ma, Luhao Xue, Zhiwen Zhang,
   "Parametric Sensitivity of POD Reduced-Order Models for Semilinear Evolution Equations with
   Applications to G-Equations", arXiv:2607.23212, https://arxiv.org/abs/2607.23212. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23212.ProblemSettings
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

/-!
# Example 1: Dirichlet Convection–Diffusion Verification

Formalization of Example 1 and Appendix A of `arXiv:2607.23212`, verifying that the two-dimensional
homogeneous Dirichlet convection–diffusion equation on $\Omega = (0, 1)^2$ satisfies hypotheses
(A1)–(A3) and (F1)–(F2) of the parametric POD-ROM framework under standard Lean axioms.

## Main declarations

- **Domain and Gelfand triple**: `cdDomain`, `cdDomain_nonempty`, `cdEmbedding`,
  `norm_sq_cdEmbedding_le`, `denseRange_cdEmbedding`.
- **Velocity field**: `cdVelocity`, `norm_cdVelocity_le`, `contDiff_cdVelocity`,
  `cdVelocityDeriv`, `fderiv_cdVelocity`, `trace_cdVelocityDeriv`.
- **Bilinear form and skew-symmetry**: `cdTransportBilin`, `cdTransportBilin_self_eq_zero`,
  `cdBilin`, `cdBilin_self_eq`.
- **Poincaré and (A1)–(A3), (F1)–(F2) verification**: `norm_cdValue_le_norm_cdGrad`,
  `cdBilin_isBilinearCont`, `cdBilin_isBilinearCoercive`, `cdBilin_isBilinearParamCont`,
  `cdNonlinear`, `cdNonlinear_isCrossSpaceLipschitz`, `cdNonlinear_isNonlinearParamCont`.
- **Benchmark specialization and initial datum**: `cdParamSet`,
  `cdBilin_isBilinearCont_benchmark`, `cdBilin_isBilinearCoercive_benchmark`,
  `cdBilin_isBilinearParamCont_benchmark`, `cdInitFn`, `exists_cdInitDatum`.

## Source correspondence

- `ex_article_V5_26pages.tex` (`arXiv:2607.23212`),
  `\label{convection-diffusion}` and `\label{section: Verification}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23212

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

section ConvectionDiffusion

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Domain and Gelfand Triple Spaces -/

section DomainGelfand

/-- The open unit square $\Omega = (0, 1)^2 \subset \mathbb{R}^2$. -/
def cdDomain : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | ∀ i : Fin 2, 0 < x i ∧ x i < 1}
  is_open' := by
    have hset : {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < x i ∧ x i < 1} =
        ⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ⁻¹' Ioo (0 : ℝ) 1 := by
      ext x; simp [mem_iInter, mem_Ioo]
    rw [hset]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

/-- Defining set equality for `Papers.arxiv_2607_23212.cdDomain`. -/
theorem cdDomain_def :
    (cdDomain : Set (EuclideanSpace ℝ (Fin 2))) = {x | ∀ i : Fin 2, 0 < x i ∧ x i < 1} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2607_23212.cdDomain`. -/
@[simp, grind =]
theorem mem_cdDomain_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ cdDomain ↔ ∀ i : Fin 2, 0 < x i ∧ x i < 1 := by
  exact Iff.rfl

/-- The open unit square `cdDomain` is nonempty. -/
theorem cdDomain_nonempty : (cdDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ), fun _ ↦ by norm_num⟩

/-- Every coordinate of a point in `cdDomain` lies in the slab $[0, 1]$. -/
theorem cdDomain_subset_slab (i : Fin 2) :
    ∀ x ∈ (cdDomain : Set (EuclideanSpace ℝ (Fin 2))), x i ∈ Icc (0 : ℝ) 1 := fun _ hx ↦
  ⟨(hx i).1.le, (hx i).2.le⟩

/-- The open unit square `cdDomain` is bounded in $\mathbb{R}^2$. -/
theorem cdDomain_isBounded : Bornology.IsBounded (cdDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨Real.sqrt 2, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have hi (i : Fin 2) : ‖x i‖ ^ 2 ≤ 1 := by
    rw [Real.norm_of_nonneg (hx i).1.le]; nlinarith [(hx i).1, (hx i).2]
  rw [Fin.sum_univ_two]; linarith [hi 0, hi 1]

/-- Canonical continuous embedding $V = H_0^1(\Omega) \hookrightarrow H = L^2(\Omega)$. -/
def cdEmbedding :
    TauCeti.W1p0 volume cdDomain 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (cdDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
  TauCeti.W1p0.valueL

/-- Defining equality for `Papers.arxiv_2607_23212.cdEmbedding`. -/
theorem cdEmbedding_def : cdEmbedding = TauCeti.W1p0.valueL := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2607_23212.cdEmbedding`. -/
@[simp, grind =]
theorem cdEmbedding_apply (u : TauCeti.W1p0 volume cdDomain 2) :
    cdEmbedding u = TauCeti.W1p.value (u : TauCeti.W1p volume cdDomain 2) :=
  TauCeti.W1p0.valueL_apply u

/-- Gelfand embedding bound $\| \iota v \|_{L^2(\Omega)}^2 \le 1 \cdot \|v\|_{H_0^1(\Omega)}^2$. -/
theorem norm_sq_cdEmbedding_le (v : TauCeti.W1p0 volume cdDomain 2) :
    ‖cdEmbedding v‖ ^ 2 ≤ 1 * ‖v‖ ^ 2 := by
  rw [cdEmbedding_apply, one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (TauCeti.W1p.norm_value_le (v : TauCeti.W1p volume cdDomain 2)) 2

/-- Density of the embedding $H_0^1(\Omega) \hookrightarrow L^2(\Omega)$. -/
theorem denseRange_cdEmbedding : DenseRange cdEmbedding := by
  rw [cdEmbedding_def]; exact TauCeti.W1p0.denseRange_valueL_two

/-- The canonical embedding `cdEmbedding` is nonzero. -/
theorem cdEmbedding_ne_zero : cdEmbedding ≠ 0 := by
  rw [cdEmbedding_def]; exact TauCeti.W1p0.valueL_ne_zero cdDomain_nonempty

end DomainGelfand

/-! ### Incompressible Velocity Field -/

section Velocity

/-- Velocity field $\vec{b}(x, y) = (\cos(2\pi y), \cos(2\pi x))^\top$. -/
def cdVelocity (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then Real.cos (2 * Real.pi * x 1) else Real.cos (2 * Real.pi * x 0)

/-- Defining formula for `Papers.arxiv_2607_23212.cdVelocity`. -/
theorem cdVelocity_def (x : EuclideanSpace ℝ (Fin 2)) :
    cdVelocity x = WithLp.toLp 2
      (fun i ↦ if i = 0 then Real.cos (2 * Real.pi * x 1) else Real.cos (2 * Real.pi * x 0)) :=
  by rfl

/-- Coordinate evaluation of `Papers.arxiv_2607_23212.cdVelocity`. -/
@[simp, grind =]
theorem cdVelocity_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    cdVelocity x i =
      if i = 0 then Real.cos (2 * Real.pi * x 1) else Real.cos (2 * Real.pi * x 0) :=
  by rfl

/-- First component of `Papers.arxiv_2607_23212.cdVelocity`. -/
theorem cdVelocity_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    cdVelocity x 0 = Real.cos (2 * Real.pi * x 1) := by simp

/-- Second component of `Papers.arxiv_2607_23212.cdVelocity`. -/
theorem cdVelocity_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    cdVelocity x 1 = Real.cos (2 * Real.pi * x 0) := by simp

private lemma cdVelocity_eq_sum (x : EuclideanSpace ℝ (Fin 2)) :
    cdVelocity x = Real.cos (2 * Real.pi * x 1) • EuclideanSpace.single 0 1 +
      Real.cos (2 * Real.pi * x 0) • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

/-- Uniform $L^\infty$ bound $\|\vec{b}(x)\| \le \sqrt{2}$ on the Euclidean norm of `cdVelocity`.
-/
theorem norm_cdVelocity_le (x : EuclideanSpace ℝ (Fin 2)) : ‖cdVelocity x‖ ≤ Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have hi (i : Fin 2) : ‖Real.cos (2 * Real.pi * x i)‖ ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [Real.cos_sq_le_one (2 * Real.pi * x i)]
  rw [Fin.sum_univ_two, cdVelocity_apply_zero, cdVelocity_apply_one]; linarith [hi 1, hi 0]

/-- `cdVelocity` is continuously differentiable of order $1$ on $\mathbb{R}^2$. -/
theorem contDiff_cdVelocity : ContDiff ℝ 1 cdVelocity := by
  have hp (i : Fin 2) :
      ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (2 * Real.pi * x i)) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (2 * Real.pi * x i)) =
        fun x ↦ Real.cos (2 * Real.pi *
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x) := by ext x; simp
    rw [heq]
    exact Real.contDiff_cos.comp
      (contDiff_const.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)
  rw [funext cdVelocity_eq_sum]
  exact ((hp 1).smul contDiff_const).add ((hp 0).smul contDiff_const)

/-- `cdVelocity` is continuous on $\mathbb{R}^2$. -/
@[fun_prop]
theorem continuous_cdVelocity : Continuous cdVelocity := contDiff_cdVelocity.continuous

/-- Explicit Fréchet derivative of `Papers.arxiv_2607_23212.cdVelocity` at $x$. -/
def cdVelocityDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((-2 * Real.pi * Real.sin (2 * Real.pi * x 1)) •
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single 0 1) +
  ((-2 * Real.pi * Real.sin (2 * Real.pi * x 0)) •
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single 1 1)

/-- Defining formula for `Papers.arxiv_2607_23212.cdVelocityDeriv`. -/
theorem cdVelocityDeriv_def (x : EuclideanSpace ℝ (Fin 2)) :
    cdVelocityDeriv x =
      ((-2 * Real.pi * Real.sin (2 * Real.pi * x 1)) •
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.single 0 1) +
      ((-2 * Real.pi * Real.sin (2 * Real.pi * x 0)) •
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.single 1 1) :=
  by rfl

/-- Evaluation of `Papers.arxiv_2607_23212.cdVelocityDeriv` on a tangent vector $v$. -/
@[simp, grind =]
theorem cdVelocityDeriv_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    cdVelocityDeriv x v =
      (-2 * Real.pi * Real.sin (2 * Real.pi * x 1) * v 1) • EuclideanSpace.single 0 1 +
      (-2 * Real.pi * Real.sin (2 * Real.pi * x 0) * v 0) • EuclideanSpace.single 1 1 := by
  simp [cdVelocityDeriv_def]

/-- Explicit `HasFDerivAt` witness for `Papers.arxiv_2607_23212.cdVelocity`. -/
theorem hasFDerivAt_cdVelocity (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt cdVelocity (cdVelocityDeriv x) x := by
  have hlin (i : Fin 2) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * y i)
        ((2 * Real.pi) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    convert ((2 * Real.pi) •
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).hasFDerivAt (x := x) using 1
    ext y; simp
  have hcos (i : Fin 2) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (2 * Real.pi * y i))
        ((-2 * Real.pi * Real.sin (2 * Real.pi * x i)) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    refine ((Real.hasDerivAt_cos (2 * Real.pi * x i)).comp_hasFDerivAt x (hlin i)).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul, PiLp.proj_apply]; ring
  rw [funext cdVelocity_eq_sum, cdVelocityDeriv_def]
  exact ((hcos 1).smul_const (EuclideanSpace.single 0 1)).add
    ((hcos 0).smul_const (EuclideanSpace.single 1 1))

/-- Explicit Fréchet derivative equality for `Papers.arxiv_2607_23212.cdVelocity`. -/
theorem fderiv_cdVelocity (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ cdVelocity x = cdVelocityDeriv x :=
  (hasFDerivAt_cdVelocity x).fderiv

/-- Incompressibility: the divergence $\mathrm{tr}(D\vec{b}(x))$ vanishes identically. -/
theorem trace_cdVelocityDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (cdVelocityDeriv x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 0 := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp [Fin.sum_univ_two, cdVelocityDeriv_apply, inner_smul_right,
    EuclideanSpace.inner_single_right]

/-- `cdVelocity` has weak Fréchet derivative `cdVelocityDeriv` on `cdDomain`. -/
theorem hasWeakFDerivOn_cdVelocity :
    TauCeti.HasWeakFDerivOn volume cdDomain cdVelocity cdVelocityDeriv := by
  have hloc : LocallyIntegrableOn (fderiv ℝ cdVelocity) cdDomain volume :=
    (contDiff_cdVelocity.continuous_fderiv one_ne_zero).continuousOn.locallyIntegrableOn
      cdDomain.isOpen.measurableSet
  exact (TauCeti.hasWeakFDerivOn_of_differentiableOn hloc fun x _ ↦
    (hasFDerivAt_cdVelocity x).differentiableAt).congr_ae_deriv
      (Filter.Eventually.of_forall fderiv_cdVelocity)

end Velocity

/-! ### Bilinear Form and Skew-Symmetry of Transport -/

section BilinearForm

private lemma integrable_inner_cdVelocity_gradient_mul_value
    (u v : TauCeti.W1p volume cdDomain 2) :
    Integrable
      (fun x ↦ ⟪cdVelocity x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value v x)
      (volume.restrict (cdDomain : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hvel : MemLp cdVelocity ⊤ (volume.restrict (cdDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    memLp_top_of_bound continuous_cdVelocity.aestronglyMeasurable (Real.sqrt 2)
      (Filter.Eventually.of_forall norm_cdVelocity_le)
  have h1 : MemLp (fun x ↦ innerSL ℝ (cdVelocity x) (TauCeti.W1p.gradient u x)) 2
      (volume.restrict (cdDomain : Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine MemLp.of_bilin (innerSL ℝ · ·) 1 hvel (Lp.memLp _) (innerSL ℝ).continuous₂ ?_
    filter_upwards with x
    rw [innerSL_apply_apply, one_mul]; exact nnNorm_inner_le_nnNorm _ _
  exact h1.integrable_mul (Lp.memLp _)

private lemma abs_integral_cdTransport_le (u v : TauCeti.W1p volume cdDomain 2) :
    |∫ x in cdDomain, ⟪cdVelocity x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value v x| ≤
      Real.sqrt 2 * ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.value v‖ := by
  have hgrad := Lp.memLp (TauCeti.W1p.gradient u)
  have hval := Lp.memLp (TauCeti.W1p.value v)
  have hcs :
      ∫ x in cdDomain, ‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.value v x‖ ≤
        ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.value v‖ := by
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := volume.restrict (cdDomain : Set (EuclideanSpace ℝ (Fin 2))))
      (f := fun x ↦ ‖TauCeti.W1p.gradient u x‖)
      (g := fun x ↦ ‖TauCeti.W1p.value v x‖)
      Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by simpa using hgrad.norm) (by simpa using hval.norm)
    have hgrad_sq :
        (∫ x in cdDomain, ‖TauCeti.W1p.gradient u x‖ ^ 2) ^ (1 / 2 : ℝ) =
          ‖TauCeti.W1p.gradient u‖ := by
      rw [TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (norm_nonneg _)]
    have hval_sq :
        (∫ x in cdDomain, ‖TauCeti.W1p.value v x‖ ^ 2) ^ (1 / 2 : ℝ) =
          ‖TauCeti.W1p.value v‖ := by
      have hsq : ∫ x in cdDomain, ‖TauCeti.W1p.value v x‖ ^ 2 = ‖TauCeti.W1p.value v‖ ^ 2 := by
        rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [Real.norm_eq_abs, sq_abs]
      rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
    simpa only [Real.rpow_two, hgrad_sq, hval_sq] using hholder
  calc |∫ x in cdDomain, ⟪cdVelocity x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value v x|
      = ‖∫ x in cdDomain,
          ⟪cdVelocity x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value v x‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in cdDomain,
          ‖⟪cdVelocity x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value v x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in cdDomain, Real.sqrt 2 * (‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.value v x‖) := by
        refine integral_mono (integrable_inner_cdVelocity_gradient_mul_value u v).norm
          ((hgrad.norm.integrable_mul hval.norm).const_mul (Real.sqrt 2)) fun x ↦ ?_
        rw [norm_mul, Real.norm_eq_abs (TauCeti.W1p.value v x), Real.norm_eq_abs, ← mul_assoc]
        gcongr
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_cdVelocity_le x) (norm_nonneg _))
    _ = Real.sqrt 2 * ∫ x in cdDomain, ‖TauCeti.W1p.gradient u x‖ * ‖TauCeti.W1p.value v x‖ :=
        integral_const_mul _ _
    _ ≤ Real.sqrt 2 * ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.value v‖ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg 2)

private def cdTransportLinear :
    TauCeti.W1p volume cdDomain 2 →ₗ[ℝ] TauCeti.W1p volume cdDomain 2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∫ x in cdDomain, ⟪cdVelocity x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value v x)
    (fun u₁ u₂ v ↦ by
      have hg : (TauCeti.W1p.gradient (u₁ + u₂) : _ → _) =ᵐ[volume.restrict (cdDomain : Set _)]
          TauCeti.W1p.gradient u₁ + TauCeti.W1p.gradient u₂ := by
        rw [TauCeti.W1p.gradient_add]; exact Lp.coeFn_add _ _
      rw [← integral_add (integrable_inner_cdVelocity_gradient_mul_value u₁ v)
        (integrable_inner_cdVelocity_gradient_mul_value u₂ v)]
      refine integral_congr_ae ?_
      filter_upwards [hg] with x hx; rw [hx, Pi.add_apply, inner_add_right, add_mul])
    (fun c u v ↦ by
      have hg : (TauCeti.W1p.gradient (c • u) : _ → _) =ᵐ[volume.restrict (cdDomain : Set _)]
          c • TauCeti.W1p.gradient u := by
        rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
        exact Lp.coeFn_smul _ _
      rw [smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hg] with x hx; rw [hx, Pi.smul_apply, real_inner_smul_right]; ring)
    (fun u v₁ v₂ ↦ by
      rw [← integral_add (integrable_inner_cdVelocity_gradient_mul_value u v₁)
        (integrable_inner_cdVelocity_gradient_mul_value u v₂)]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_add_ae v₁ v₂] with x hx; rw [hx, Pi.add_apply, mul_add])
    (fun c u v ↦ by
      rw [smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_smul_ae c v] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]; ring)

/-- Transport bilinear form $\int_\Omega (\vec{b} \cdot \nabla u) v\,\mathrm{d}x$ on
$H^1(\Omega)$. -/
def cdTransportBilin :
    TauCeti.W1p volume cdDomain 2 →L[ℝ] TauCeti.W1p volume cdDomain 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ cdTransportLinear (Real.sqrt 2) fun u v ↦ by
    rw [Real.norm_eq_abs]
    refine (abs_integral_cdTransport_le u v).trans ?_
    gcongr
    · exact TauCeti.W1p.norm_gradient_le u
    · exact TauCeti.W1p.norm_value_le v

/-- Application identity for `Papers.arxiv_2607_23212.cdTransportBilin`. -/
@[simp, grind =]
theorem cdTransportBilin_apply (u v : TauCeti.W1p volume cdDomain 2) :
    cdTransportBilin u v =
      ∫ x in cdDomain, ⟪cdVelocity x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value v x := by
  simp [cdTransportBilin, cdTransportLinear]

/-- Boundedness of `cdTransportBilin` in terms of the gradient and value $L^2$ norms. -/
theorem abs_cdTransportBilin_le (u v : TauCeti.W1p volume cdDomain 2) :
    |cdTransportBilin u v| ≤ Real.sqrt 2 * ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.value v‖ := by
  rw [cdTransportBilin_apply]; exact abs_integral_cdTransport_le u v

/-- On any test function $\varphi \in C_c^\infty(\Omega)$, the diagonal transport integral
$\int_\Omega (\vec{b} \cdot \nabla \varphi) \varphi\,\mathrm{d}x$ vanishes by integration by
parts against $\varphi^2$ and $\mathrm{div}\vec{b} = 0$. -/
theorem cdTransportBilin_ofTestFunction_self (φ : 𝓓(cdDomain, ℝ)) :
    cdTransportBilin (TauCeti.W1p.ofTestFunctionₗ volume cdDomain 2 φ)
      (TauCeti.W1p.ofTestFunctionₗ volume cdDomain 2 φ) = 0 := by
  let φ_sq : 𝓓(cdDomain, ℝ) :=
    ⟨fun x ↦ φ x * φ x, φ.contDiff.mul φ.contDiff, φ.hasCompactSupport.mul_left,
      tsupport_mul_subset_left.trans φ.tsupport_subset⟩
  have hgrad_sq : ∀ x,
      ∇ (φ_sq : EuclideanSpace ℝ (Fin 2) → ℝ) x =
        (2 * φ x) • ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x := fun x ↦ by
    have hdiff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x :=
      φ.contDiff.differentiable (by simp) x
    have hmul : fderiv ℝ (φ_sq : EuclideanSpace ℝ (Fin 2) → ℝ) x =
        (2 * φ x) • fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
      change fderiv ℝ (fun y ↦ φ y * φ y) x = _
      rw [(hdiff.hasFDerivAt.fun_mul hdiff.hasFDerivAt).fderiv, two_mul, add_smul]
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    simp only [toDual_gradient, map_smul, hmul]
  have hset :
      ∫ x in cdDomain, ⟪∇ (φ_sq : EuclideanSpace ℝ (Fin 2) → ℝ) x, cdVelocity x⟫_ℝ =
        ∫ x, ⟪∇ (φ_sq : EuclideanSpace ℝ (Fin 2) → ℝ) x, cdVelocity x⟫_ℝ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [TauCeti.gradient_of_notMem_tsupport (fun h ↦ hx (φ_sq.tsupport_subset h)),
        inner_zero_left]
  have hdiag :
      cdTransportBilin (TauCeti.W1p.ofTestFunctionₗ volume cdDomain 2 φ)
          (TauCeti.W1p.ofTestFunctionₗ volume cdDomain 2 φ) =
        ∫ x in cdDomain, ⟪cdVelocity x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ * φ x := by
    rw [cdTransportBilin_apply]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := cdDomain)
        (p := 2) φ,
      TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := cdDomain) 2 φ]
      with x hv hg
    rw [hv, TauCeti.W1p.gradient_ofTestFunctionₗ, hg]
  have htwo :
      2 * cdTransportBilin (TauCeti.W1p.ofTestFunctionₗ volume cdDomain 2 φ)
          (TauCeti.W1p.ofTestFunctionₗ volume cdDomain 2 φ) = 0 := by
    rw [hdiag, ← integral_const_mul]
    calc ∫ x in cdDomain, 2 * (⟪cdVelocity x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ * φ x)
        = ∫ x in cdDomain, ⟪∇ (φ_sq : EuclideanSpace ℝ (Fin 2) → ℝ) x, cdVelocity x⟫_ℝ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [hgrad_sq x, real_inner_smul_left, real_inner_comm (∇ (φ : _ → ℝ) x)]; ring
      _ = ∫ x, ⟪∇ (φ_sq : EuclideanSpace ℝ (Fin 2) → ℝ) x, cdVelocity x⟫_ℝ := hset
      _ = 0 := by
          rw [hasWeakFDerivOn_cdVelocity.integral_inner_gradient_eq_neg_integral_smul_trace φ_sq]
          simp [trace_cdVelocityDeriv]
  linarith

private theorem continuous_cdTransportBilin_diag :
    Continuous (fun u : TauCeti.W1p volume cdDomain 2 ↦ cdTransportBilin u u) := by
  refine Metric.continuous_iff.mpr fun w ε hε ↦ ?_
  have hC_pos : 0 < Real.sqrt 2 * (2 * ‖w‖ + 1) + 1 := by positivity
  refine ⟨min 1 (ε / (Real.sqrt 2 * (2 * ‖w‖ + 1) + 1)),
    lt_min zero_lt_one (div_pos hε hC_pos), fun u hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have huw : ‖u - w‖ < 1 := hu.trans_le (min_le_left _ _)
  have hu_le : ‖u‖ ≤ ‖w‖ + 1 := by
    calc ‖u‖ = ‖(u - w) + w‖ := by congr 1; abel
      _ ≤ ‖u - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 1 + ‖w‖ := by linarith
      _ = ‖w‖ + 1 := add_comm _ _
  have hdiff : cdTransportBilin u u - cdTransportBilin w w =
      cdTransportBilin (u - w) u + cdTransportBilin w (u - w) := by
    have h1 : cdTransportBilin (u - w) u = cdTransportBilin u u - cdTransportBilin w u :=
      DFunLike.congr_fun (map_sub cdTransportBilin u w) u
    have h2 : cdTransportBilin w (u - w) = cdTransportBilin w u - cdTransportBilin w w :=
      map_sub (cdTransportBilin w) u w
    linarith
  have hbound : ‖cdTransportBilin u u - cdTransportBilin w w‖ ≤
      ‖u - w‖ * (Real.sqrt 2 * (2 * ‖w‖ + 1) + 1) := by
    rw [hdiff, Real.norm_eq_abs]
    have hb1 : |cdTransportBilin (u - w) u| ≤ Real.sqrt 2 * ‖u - w‖ * ‖u‖ :=
      (abs_cdTransportBilin_le _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le _) (Real.sqrt_nonneg 2))
        (TauCeti.W1p.norm_value_le _) (norm_nonneg _) (by positivity))
    have hb2 : |cdTransportBilin w (u - w)| ≤ Real.sqrt 2 * ‖w‖ * ‖u - w‖ :=
      (abs_cdTransportBilin_le _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le _) (Real.sqrt_nonneg 2))
        (TauCeti.W1p.norm_value_le _) (norm_nonneg _) (by positivity))
    have hprod : Real.sqrt 2 * ‖u - w‖ * ‖u‖ ≤ Real.sqrt 2 * ‖u - w‖ * (‖w‖ + 1) :=
      mul_le_mul_of_nonneg_left hu_le (by positivity)
    calc |cdTransportBilin (u - w) u + cdTransportBilin w (u - w)|
        ≤ |cdTransportBilin (u - w) u| + |cdTransportBilin w (u - w)| := abs_add_le _ _
      _ ≤ Real.sqrt 2 * ‖u - w‖ * (‖w‖ + 1) + Real.sqrt 2 * ‖w‖ * ‖u - w‖ := by linarith
      _ ≤ ‖u - w‖ * (Real.sqrt 2 * (2 * ‖w‖ + 1) + 1) := by nlinarith [norm_nonneg (u - w)]
  calc ‖cdTransportBilin u u - cdTransportBilin w w‖
      ≤ ‖u - w‖ * (Real.sqrt 2 * (2 * ‖w‖ + 1) + 1) := hbound
    _ < (ε / (Real.sqrt 2 * (2 * ‖w‖ + 1) + 1)) * (Real.sqrt 2 * (2 * ‖w‖ + 1) + 1) :=
        mul_lt_mul_of_pos_right (hu.trans_le (min_le_right _ _)) hC_pos
    _ = ε := div_mul_cancel₀ ε hC_pos.ne'

/-- Skew-symmetry of transport on $H_0^1(\Omega)$: for every $\psi \in H_0^1(\Omega)$,
$\int_\Omega (\vec{b} \cdot \nabla\psi)\psi\,\mathrm{d}x = 0$. -/
theorem cdTransportBilin_self_eq_zero (ψ : TauCeti.W1p0 volume cdDomain 2) :
    ∫ x in cdDomain,
      ⟪cdVelocity x, TauCeti.W1p.gradient (ψ : TauCeti.W1p volume cdDomain 2) x⟫_ℝ *
        TauCeti.W1p.value (ψ : TauCeti.W1p volume cdDomain 2) x = 0 := by
  have hS_sub := TauCeti.w1p0Submodule_subset_of_isClosed
    (isClosed_eq continuous_cdTransportBilin_diag continuous_const)
    cdTransportBilin_ofTestFunction_self
  simpa [cdTransportBilin_apply] using hS_sub ψ.2

private theorem inner_gradient_eq_setIntegral (φ ψ : TauCeti.W1p0 volume cdDomain 2) :
    ⟪TauCeti.W1p.gradient (φ : TauCeti.W1p volume cdDomain 2),
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume cdDomain 2)⟫_ℝ =
      ∫ x in cdDomain,
        ⟪TauCeti.W1p.gradient (φ : TauCeti.W1p volume cdDomain 2) x,
          TauCeti.W1p.gradient (ψ : TauCeti.W1p volume cdDomain 2) x⟫_ℝ := by
  rw [L2.inner_def]

private theorem abs_diffusion_le (φ ψ : TauCeti.W1p0 volume cdDomain 2) :
    |∫ x in cdDomain,
        ⟪TauCeti.W1p.gradient (φ : TauCeti.W1p volume cdDomain 2) x,
          TauCeti.W1p.gradient (ψ : TauCeti.W1p volume cdDomain 2) x⟫_ℝ| ≤
      ‖TauCeti.W1p.gradient (φ : TauCeti.W1p volume cdDomain 2)‖ *
        ‖TauCeti.W1p.gradient (ψ : TauCeti.W1p volume cdDomain 2)‖ := by
  rw [← inner_gradient_eq_setIntegral]; exact abs_real_inner_le_norm _ _

private def cdBilinLinear (μ : ℝ) :
    TauCeti.W1p0 volume cdDomain 2 →ₗ[ℝ] TauCeti.W1p0 volume cdDomain 2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun φ ψ ↦
      cdTransportBilin (φ : TauCeti.W1p volume cdDomain 2) (ψ : TauCeti.W1p volume cdDomain 2) +
        μ * ⟪TauCeti.W1p.gradient (φ : TauCeti.W1p volume cdDomain 2),
          TauCeti.W1p.gradient (ψ : TauCeti.W1p volume cdDomain 2)⟫_ℝ)
    (fun φ₁ φ₂ ψ ↦ by
      simp only [Submodule.coe_add, map_add, add_apply, TauCeti.W1p.gradient_add, inner_add_left]
      ring)
    (fun c φ ψ ↦ by
      simp only [Submodule.coe_smul, map_smul, smul_apply, smul_eq_mul,
        ← TauCeti.W1p.gradientL_apply, real_inner_smul_left]; ring)
    (fun φ ψ₁ ψ₂ ↦ by
      simp only [Submodule.coe_add, map_add, TauCeti.W1p.gradient_add, inner_add_right]; ring)
    (fun c φ ψ ↦ by
      simp only [Submodule.coe_smul, map_smul, smul_eq_mul,
        ← TauCeti.W1p.gradientL_apply, real_inner_smul_right]; ring)

/-- Continuous parametric bilinear form $a(\varphi, \psi; \mu) = \int_\Omega (\vec{b} \cdot
\nabla\varphi)\psi\,\mathrm{d}x + \mu \int_\Omega \nabla\varphi \cdot \nabla\psi\,\mathrm{d}x$
on $H_0^1(\Omega)$. -/
def cdBilin (μ : ℝ) :
    TauCeti.W1p0 volume cdDomain 2 →L[ℝ] TauCeti.W1p0 volume cdDomain 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (cdBilinLinear μ) (Real.sqrt 2 + |μ|) fun φ ψ ↦ by
    rw [Real.norm_eq_abs]
    have h1 : |cdTransportBilin (φ : TauCeti.W1p volume cdDomain 2)
        (ψ : TauCeti.W1p volume cdDomain 2)| ≤ Real.sqrt 2 * ‖φ‖ * ‖ψ‖ :=
      (abs_cdTransportBilin_le _ _).trans (by
        gcongr
        · exact TauCeti.W1p.norm_gradient_le (φ : TauCeti.W1p volume cdDomain 2)
        · exact TauCeti.W1p.norm_value_le (ψ : TauCeti.W1p volume cdDomain 2))
    have h2 : |μ * ⟪TauCeti.W1p.gradient (φ : TauCeti.W1p volume cdDomain 2),
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume cdDomain 2)⟫_ℝ| ≤ |μ| * ‖φ‖ * ‖ψ‖ := by
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg μ)
      gcongr
      · exact TauCeti.W1p.norm_gradient_le (φ : TauCeti.W1p volume cdDomain 2)
      · exact TauCeti.W1p.norm_gradient_le (ψ : TauCeti.W1p volume cdDomain 2)
    calc |cdBilinLinear μ φ ψ|
        ≤ |cdTransportBilin (φ : TauCeti.W1p volume cdDomain 2)
              (ψ : TauCeti.W1p volume cdDomain 2)| +
            |μ * ⟪TauCeti.W1p.gradient (φ : TauCeti.W1p volume cdDomain 2),
              TauCeti.W1p.gradient (ψ : TauCeti.W1p volume cdDomain 2)⟫_ℝ| := abs_add_le _ _
      _ ≤ (Real.sqrt 2 + |μ|) * ‖φ‖ * ‖ψ‖ := by linarith

/-- Defining formula for `Papers.arxiv_2607_23212.cdBilin`. -/
theorem cdBilin_def (μ : ℝ) (φ ψ : TauCeti.W1p0 volume cdDomain 2) :
    cdBilin μ φ ψ =
      (∫ x in cdDomain,
          ⟪cdVelocity x, TauCeti.W1p.gradient (φ : TauCeti.W1p volume cdDomain 2) x⟫_ℝ *
            TauCeti.W1p.value (ψ : TauCeti.W1p volume cdDomain 2) x) +
        μ * ∫ x in cdDomain,
          ⟪TauCeti.W1p.gradient (φ : TauCeti.W1p volume cdDomain 2) x,
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume cdDomain 2) x⟫_ℝ := by
  have happ : cdBilin μ φ ψ =
      cdTransportBilin (φ : TauCeti.W1p volume cdDomain 2) (ψ : TauCeti.W1p volume cdDomain 2) +
        μ * ⟪TauCeti.W1p.gradient (φ : TauCeti.W1p volume cdDomain 2),
          TauCeti.W1p.gradient (ψ : TauCeti.W1p volume cdDomain 2)⟫_ℝ := by
    simp [cdBilin, cdBilinLinear]
  rw [happ, cdTransportBilin_apply, inner_gradient_eq_setIntegral]

/-- Evaluation identity for `Papers.arxiv_2607_23212.cdBilin`. -/
@[simp, grind =]
theorem cdBilin_apply (μ : ℝ) (φ ψ : TauCeti.W1p0 volume cdDomain 2) :
    cdBilin μ φ ψ =
      (∫ x in cdDomain,
          ⟪cdVelocity x, TauCeti.W1p.gradient (φ : TauCeti.W1p volume cdDomain 2) x⟫_ℝ *
            TauCeti.W1p.value (ψ : TauCeti.W1p volume cdDomain 2) x) +
        μ * ∫ x in cdDomain,
          ⟪TauCeti.W1p.gradient (φ : TauCeti.W1p volume cdDomain 2) x,
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume cdDomain 2) x⟫_ℝ :=
  cdBilin_def μ φ ψ

/-- Diagonal identity $a(\psi, \psi; \mu) = \mu \|\nabla \psi\|_{L^2(\Omega)}^2$ on
$H_0^1(\Omega)$. -/
theorem cdBilin_self_eq (μ : ℝ) (ψ : TauCeti.W1p0 volume cdDomain 2) :
    cdBilin μ ψ ψ = μ * ‖TauCeti.W1p.gradient (ψ : TauCeti.W1p volume cdDomain 2)‖ ^ 2 := by
  rw [cdBilin_apply, cdTransportBilin_self_eq_zero ψ, zero_add,
    ← inner_gradient_eq_setIntegral, real_inner_self_eq_norm_sq]

end BilinearForm

/-! ### Poincaré Inequality and Verification of (A1)–(A3), (F1)–(F2) -/

section Verification

/-- Poincaré inequality on $H_0^1((0,1)^2)$ with sharp slab constant $C_P = 1$:
$\|\psi\|_{L^2(\Omega)} \le \|\nabla\psi\|_{L^2(\Omega)}$. -/
theorem norm_cdValue_le_norm_cdGrad (ψ : TauCeti.W1p0 volume cdDomain 2) :
    ‖TauCeti.W1p.value (ψ : TauCeti.W1p volume cdDomain 2)‖ ≤
      1 * ‖TauCeti.W1p.gradient (ψ : TauCeti.W1p volume cdDomain 2)‖ := by
  simpa using TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab
    (i := (0 : Fin 2)) (a := (0 : ℝ)) (b := (1 : ℝ)) (cdDomain_subset_slab 0) ψ.2

/-- Equivalence of $H_0^1$ and gradient norms on $(0, 1)^2$:
$\|\psi\|_{H_0^1(\Omega)}^2 \le 2 \|\nabla\psi\|_{L^2(\Omega)}^2$. -/
theorem norm_sq_le_two_mul_norm_grad_sq (ψ : TauCeti.W1p0 volume cdDomain 2) :
    ‖ψ‖ ^ 2 ≤ 2 * ‖TauCeti.W1p.gradient (ψ : TauCeti.W1p volume cdDomain 2)‖ ^ 2 := by
  have hpoin := norm_cdValue_le_norm_cdGrad ψ
  rw [one_mul] at hpoin
  have hval := pow_le_pow_left₀ (norm_nonneg _) hpoin 2
  have hnorm : ‖ψ‖ ^ 2 =
      ‖TauCeti.W1p.value (ψ : TauCeti.W1p volume cdDomain 2)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (ψ : TauCeti.W1p volume cdDomain 2)‖ ^ 2 :=
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
      (ψ : TauCeti.W1p volume cdDomain 2)
  linarith

/-- Verification of bilinear continuity (A1) with $\beta(\mu) = \sqrt{2} + \mu$ on any
parameter subset $P \subset (0, \infty)$. -/
theorem cdBilin_isBilinearCont {P : Set ℝ} (hP : P ⊆ Ioi (0 : ℝ)) :
    IsBilinearCont P cdBilin (fun μ ↦ Real.sqrt 2 + μ) := by
  refine (isBilinearCont_iff _ _ _).mpr
    ⟨(continuous_const.add continuous_id).continuousOn, fun μ hμ ↦ ?_, fun μ hμ φ ψ ↦ ?_⟩
  · have hμ0 : 0 < μ := hP hμ; positivity
  · have hμ0 : 0 < μ := hP hμ
    have hop : ‖cdBilin μ‖ ≤ Real.sqrt 2 + μ :=
      (LinearMap.mkContinuous₂_norm_le (cdBilinLinear μ) (by positivity) _).trans_eq
        (by rw [abs_of_pos hμ0])
    calc |cdBilin μ φ ψ| = ‖cdBilin μ φ ψ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖cdBilin μ‖ * ‖φ‖ * ‖ψ‖ := (cdBilin μ).le_opNorm₂ φ ψ
      _ ≤ (Real.sqrt 2 + μ) * ‖φ‖ * ‖ψ‖ := by gcongr

/-- Verification of bilinear coercivity (A2) with $\kappa(\mu) = \mu / (C_P + 1) = \mu / 2$ on
any parameter subset $P \subset (0, \infty)$. -/
theorem cdBilin_isBilinearCoercive {P : Set ℝ} (hP : P ⊆ Ioi (0 : ℝ)) :
    IsBilinearCoercive P cdBilin (fun μ ↦ μ / 2) := by
  refine (isBilinearCoercive_iff _ _ _).mpr
    ⟨(continuous_id.div_const 2).continuousOn, fun μ hμ ↦ half_pos (hP hμ), fun μ hμ ψ ↦ ?_⟩
  have hμ0 : 0 < μ := hP hμ
  rw [cdBilin_self_eq]
  nlinarith [norm_sq_le_two_mul_norm_grad_sq ψ]

/-- Verification of bilinear parameter continuity (A3) with $\omega_a(s) = \max(s, 0)$. -/
theorem cdBilin_isBilinearParamCont (P : Set ℝ) :
    IsBilinearParamCont P cdBilin (fun s ↦ max s 0) := by
  refine (isBilinearParamCont_iff _ _ _).mpr
    ⟨(isContinuityModulus_iff _).mpr ⟨fun r _ ↦ le_max_right r 0, max_self 0,
      fun _ _ _ _ h ↦ max_le_max_right 0 h, ?_⟩, fun μ _ ν _ φ ψ ↦ ?_⟩
  · have hcont : Continuous (fun s : ℝ ↦ max s 0) := continuous_id.max continuous_const
    simpa [max_self] using (hcont.continuousWithinAt (x := 0) (s := Ici 0)).tendsto
  · have hdiff : cdBilin μ φ ψ - cdBilin ν φ ψ =
        (μ - ν) * ∫ x in cdDomain,
          ⟪TauCeti.W1p.gradient (φ : TauCeti.W1p volume cdDomain 2) x,
            TauCeti.W1p.gradient (ψ : TauCeti.W1p volume cdDomain 2) x⟫_ℝ := by
      simp only [cdBilin_apply]; ring
    rw [hdiff, abs_mul, max_eq_left (abs_nonneg (μ - ν)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_diffusion_le φ ψ).trans ?_) (abs_nonneg _)
    gcongr
    · exact TauCeti.W1p.norm_gradient_le (φ : TauCeti.W1p volume cdDomain 2)
    · exact TauCeti.W1p.norm_gradient_le (ψ : TauCeti.W1p volume cdDomain 2)

/-- Vanishing nonlinear operator $F(u; \mu) \equiv 0$ for the linear convection–diffusion
equation. -/
def cdNonlinear (_ : ℝ) (_ : TauCeti.W1p0 volume cdDomain 2) :
    Lp ℝ 2 (volume.restrict (cdDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
  0

/-- Defining formula for `Papers.arxiv_2607_23212.cdNonlinear`. -/
theorem cdNonlinear_def (μ : ℝ) (u : TauCeti.W1p0 volume cdDomain 2) :
    cdNonlinear μ u = 0 := by rfl

/-- Evaluation identity for `Papers.arxiv_2607_23212.cdNonlinear`. -/
@[simp, grind =]
theorem cdNonlinear_apply (μ : ℝ) (u : TauCeti.W1p0 volume cdDomain 2) :
    cdNonlinear μ u = 0 := by rfl

/-- Verification of cross-space Lipschitz continuity (F1) with $L_F \equiv 0$. -/
theorem cdNonlinear_isCrossSpaceLipschitz (P : Set ℝ) :
    IsCrossSpaceLipschitz P cdNonlinear (fun _ ↦ 0) :=
  (isCrossSpaceLipschitz_iff _ _ _).mpr
    ⟨continuousOn_const, fun _ _ ↦ le_rfl, fun _ _ _ _ ↦ by simp⟩

/-- Verification of nonlinear parameter continuity (F2) with $\omega_F \equiv 0$. -/
theorem cdNonlinear_isNonlinearParamCont (P : Set ℝ) :
    IsNonlinearParamCont P cdNonlinear (fun _ ↦ 0) :=
  (isNonlinearParamCont_iff _ _ _).mpr
    ⟨(isContinuityModulus_iff _).mpr
      ⟨fun _ _ ↦ le_rfl, rfl, fun _ _ _ _ _ ↦ le_rfl, tendsto_const_nhds⟩,
      fun _ _ _ _ _ ↦ by simp⟩

end Verification

/-! ### Benchmark Specialization and Initial Datum -/

section Benchmark

/-- Benchmark parameter set $\mathcal{P} = [0.04, 0.06]$ containing $\mu_0 = 0.05$ and
$\mu_1 = 0.06$. -/
def cdParamSet : Set ℝ := Icc (0.04 : ℝ) 0.06

/-- Defining equality for `Papers.arxiv_2607_23212.cdParamSet`. -/
theorem cdParamSet_def : cdParamSet = Icc (0.04 : ℝ) 0.06 := by rfl

/-- Membership characterization for `Papers.arxiv_2607_23212.cdParamSet`. -/
@[simp, grind =]
theorem mem_cdParamSet_iff (μ : ℝ) : μ ∈ cdParamSet ↔ (0.04 : ℝ) ≤ μ ∧ μ ≤ 0.06 := by
  exact Iff.rfl

/-- Compactness of the benchmark parameter set `cdParamSet`. -/
theorem isCompact_cdParamSet : IsCompact cdParamSet := by
  rw [cdParamSet_def]; exact isCompact_Icc

/-- Nonemptiness of the benchmark parameter set `cdParamSet`. -/
theorem nonempty_cdParamSet : cdParamSet.Nonempty := ⟨0.05, by norm_num⟩

/-- Every benchmark parameter in `cdParamSet` is strictly positive. -/
theorem cdParamSet_subset_Ioi : cdParamSet ⊆ Ioi (0 : ℝ) := fun μ hμ ↦ by
  rw [mem_cdParamSet_iff] at hμ
  norm_num [mem_Ioi] at hμ ⊢; linarith

/-- Reference parameter $\mu_0 = 0.05$ lies in `cdParamSet`. -/
theorem cdRefParam_mem_cdParamSet : (0.05 : ℝ) ∈ cdParamSet := by norm_num

/-- Query parameter $\mu_1 = 0.06$ lies in `cdParamSet`. -/
theorem cdQueryParam_mem_cdParamSet : (0.06 : ℝ) ∈ cdParamSet := by norm_num

/-- Verification of (A1) on the benchmark parameter set `cdParamSet`. -/
theorem cdBilin_isBilinearCont_benchmark :
    IsBilinearCont cdParamSet cdBilin (fun μ ↦ Real.sqrt 2 + μ) :=
  cdBilin_isBilinearCont cdParamSet_subset_Ioi

/-- Verification of (A2) on the benchmark parameter set `cdParamSet`. -/
theorem cdBilin_isBilinearCoercive_benchmark :
    IsBilinearCoercive cdParamSet cdBilin (fun μ ↦ μ / 2) :=
  cdBilin_isBilinearCoercive cdParamSet_subset_Ioi

/-- Verification of (A3) on the benchmark parameter set `cdParamSet`. -/
theorem cdBilin_isBilinearParamCont_benchmark :
    IsBilinearParamCont cdParamSet cdBilin (fun s ↦ max s 0) :=
  cdBilin_isBilinearParamCont cdParamSet

/-- Verification of (F1) on the benchmark parameter set `cdParamSet`. -/
theorem cdNonlinear_isCrossSpaceLipschitz_benchmark :
    IsCrossSpaceLipschitz cdParamSet cdNonlinear (fun _ ↦ 0) :=
  cdNonlinear_isCrossSpaceLipschitz cdParamSet

/-- Verification of (F2) on the benchmark parameter set `cdParamSet`. -/
theorem cdNonlinear_isNonlinearParamCont_benchmark :
    IsNonlinearParamCont cdParamSet cdNonlinear (fun _ ↦ 0) :=
  cdNonlinear_isNonlinearParamCont cdParamSet

/-- Uniform coercivity infimum $\underline{\kappa}_{\mathcal{P}} = 0.02$ on $[0.04, 0.06]$. -/
theorem kappaMin_cdParamSet : kappaMin cdParamSet (fun μ ↦ μ / 2) = 0.02 := by
  rw [kappaMin_def]
  refine IsLeast.csInf_eq ⟨⟨0.04, by norm_num, by norm_num⟩, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  rw [mem_cdParamSet_iff] at hμ; linarith

/-- Uniform Lipschitz supremum $\overline{L}_{F,\mathcal{P}} = 0$ on $[0.04, 0.06]$. -/
theorem lipschitzMax_cdParamSet : lipschitzMax cdParamSet (fun _ ↦ 0) = 0 := by
  rw [lipschitzMax_def]
  refine IsGreatest.csSup_eq ⟨⟨0.05, cdRefParam_mem_cdParamSet, rfl⟩, ?_⟩
  rintro _ ⟨_, _, rfl⟩; exact le_rfl

/-- Exponential Grönwall growth rate $E_{\mathcal{P}} = 0$ on $[0.04, 0.06]$. -/
theorem expRate_cdParamSet : expRate cdParamSet (fun μ ↦ μ / 2) (fun _ ↦ 0) = 0 := by
  rw [expRate_def, lipschitzMax_cdParamSet]; norm_num

/-- Sensitivity stability coefficient $\Lambda_{\mathcal{P}} = 300$ on $[0.04, 0.06]$. -/
theorem stabCoeff_cdParamSet : stabCoeff cdParamSet 1 (fun μ ↦ μ / 2) = 300 := by
  rw [stabCoeff_def, kappaMin_cdParamSet]; norm_num

/-- Combined continuity modulus evaluation $\rho_{\mathcal{P}}(|0.06 - 0.05|) = 0.01$. -/
theorem combinedModulus_cdParamSet :
    combinedModulus (fun s ↦ max s 0) (fun _ ↦ 0) |0.06 - 0.05| = 0.01 := by
  rw [combinedModulus_def]; norm_num

/-- Benchmark initial condition $f_0(x, y) = (x^2 - x)(y^2 - y)$. -/
def cdInitFn (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 ^ 2 - x 0) * (x 1 ^ 2 - x 1)

/-- Defining formula for `Papers.arxiv_2607_23212.cdInitFn`. -/
theorem cdInitFn_def (x : EuclideanSpace ℝ (Fin 2)) :
    cdInitFn x = (x 0 ^ 2 - x 0) * (x 1 ^ 2 - x 1) := by rfl

/-- Evaluation identity for `Papers.arxiv_2607_23212.cdInitFn`. -/
@[simp, grind =]
theorem cdInitFn_apply (x : EuclideanSpace ℝ (Fin 2)) :
    cdInitFn x = (x 0 ^ 2 - x 0) * (x 1 ^ 2 - x 1) := by rfl

/-- `cdInitFn` is continuously differentiable of order $1$ on $\mathbb{R}^2$. -/
theorem contDiff_cdInitFn : ContDiff ℝ 1 cdInitFn := by
  have hp (i : Fin 2) :
      ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i ^ 2 - x i) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i ^ 2 - x i) =
        fun x ↦ ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x) ^ 2 -
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x := by ext x; simp
    rw [heq]
    exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2).sub
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  exact (hp 0).mul (hp 1)

/-- The benchmark initial datum `cdInitFn` vanishes everywhere on $\partial (0, 1)^2$. -/
theorem cdInitFn_eq_zero_on_frontier :
    ∀ x ∈ frontier (cdDomain : Set (EuclideanSpace ℝ (Fin 2))), cdInitFn x = 0 := by
  intro x hx
  have hcl_sub : closure (cdDomain : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, y i ∈ Icc (0 : ℝ) 1} := by
    refine closure_minimal (fun y hy i ↦ cdDomain_subset_slab i y hy) ?_
    have hset : {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, y i ∈ Icc (0 : ℝ) 1} =
        ⋂ i : Fin 2, (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) ⁻¹' Icc (0 : ℝ) 1 := by
      ext y; simp [mem_iInter]
    rw [hset]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
  have hx_cl := hcl_sub hx.1
  have hx_not : ¬ ∀ i : Fin 2, 0 < x i ∧ x i < 1 := fun hmem ↦
    hx.2 (cdDomain.isOpen.interior_eq.symm ▸ (mem_cdDomain_iff x).2 hmem)
  push Not at hx_not
  obtain ⟨i, hi⟩ := hx_not
  have hbd : x i = 0 ∨ x i = 1 := by
    rcases (hx_cl i).1.eq_or_lt with h0 | hpos
    · exact Or.inl h0.symm
    · exact Or.inr (le_antisymm (hx_cl i).2 (hi hpos))
  fin_cases i <;> rcases hbd with h | h <;> simp_all [cdInitFn_apply]

/-- Existence of a Sobolev representative in $H_0^1((0,1)^2)$ for the initial condition
$f_0(x, y) = (x^2 - x)(y^2 - y)$. -/
theorem exists_cdInitDatum :
    ∃ u₀ : TauCeti.W1p0 volume cdDomain 2,
      TauCeti.W1p.value (u₀ : TauCeti.W1p volume cdDomain 2) =ᵐ[volume.restrict cdDomain]
        cdInitFn := by
  obtain ⟨v, hv, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := cdDomain) (p := 2) isOpen_univ contDiff_cdInitFn.contDiffOn
    cdDomain_isBounded.isCompact_closure subset_closure (subset_univ _)
  exact ⟨⟨v, TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) cdDomain_isBounded
    contDiff_cdInitFn.continuous.continuousOn cdInitFn_eq_zero_on_frontier hv⟩, hv⟩

end Benchmark

end ConvectionDiffusion

end Papers.arxiv_2607_23212

end
