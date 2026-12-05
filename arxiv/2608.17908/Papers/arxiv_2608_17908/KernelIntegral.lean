module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew LeDuc, "An RKHS Framework for Fixed
   Effects in Permanental Process Models", arXiv:2608.17908, https://arxiv.org/abs/2608.17908.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

import PaperLib.NumericalAnalysis.Approximation.Kernel

/-!
# Continuous and $L^2$ Kernel Integral Operators and RKHS Embeddings

Formalization of the integral operator and RKHS embedding machinery in Section 2.1 of
`arXiv:2608.17908v3`:

1. **Continuous and $L^2$ kernel integral operators**: `kernelContCLM` and `kernelLpCLM` on
   a compact finite-measure space $(\Omega, \mu)$, linked via
   `(ContinuousMap.toLp 2 μ ℝ).comp (kernelContCLM k μ) = kernelLpCLM k μ`.
2. **RKHS embeddings and adjoint-integral identity**: `rkhsToContCLM`, `rkhsToLpCLM`,
   injectivity under `[μ.IsOpenPosMeasure]`, the pointwise adjoint-integral identity
   `((rkhsToLpCLM μ hk_eq).adjoint h) s = kernelContCLM k μ h s`, and operator factorization
   `rkhsToLpCLM μ hk_eq ∘L (rkhsToLpCLM μ hk_eq).adjoint = kernelLpCLM k μ`.
3. **Positivity and self-adjointness**: `isPositive_kernelLpCLM` and
   `isSelfAdjoint_kernelLpCLM` for continuous positive semidefinite kernels.

## Main declarations

* `Papers.arxiv_2608_17908.kernelContCLM`,
  `Papers.arxiv_2608_17908.kernelLpCLM`,
  `Papers.arxiv_2608_17908.toLp_comp_kernelContCLM`.
* `Papers.arxiv_2608_17908.rkhsToContCLM`,
  `Papers.arxiv_2608_17908.rkhsToLpCLM`,
  `Papers.arxiv_2608_17908.injective_rkhsToLpCLM`,
  `Papers.arxiv_2608_17908.adjoint_rkhsToLpCLM_apply`,
  `Papers.arxiv_2608_17908.rkhsToLpCLM_comp_adjoint`,
  `Papers.arxiv_2608_17908.norm_sq_adjoint_rkhsToLpCLM`,
  `Papers.arxiv_2608_17908.isPositive_kernelLpCLM`,
  `Papers.arxiv_2608_17908.isSelfAdjoint_kernelLpCLM`.

## Source correspondence

* `arXiv:2608.17908v3`:
  - Section 2.1 (Eq. (2.1)):
    `kernelContCLM`, `kernelLpCLM`, `rkhsToContCLM`, `rkhsToLpCLM`,
    `adjoint_rkhsToLpCLM_apply`, `isPositive_kernelLpCLM`, `isSelfAdjoint_kernelLpCLM`.
-/

namespace Papers.arxiv_2608_17908

public section

open ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped InnerProductSpace

noncomputable section

/-! ### 1. Continuous and $L^2$ Kernel Integral Operators -/

section KernelIntegral

section KernelCont

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω]

private theorem inner_curry_toLp_eq_integral (k : C(Ω × Ω, ℝ)) (μ : Measure Ω)
    [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) (s : Ω) :
    ⟪(k.curry s).toLp 2 μ ℝ, f⟫_ℝ = ∫ t, k (s, t) * f t ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (k.curry s)] with t ht
  rw [ht, ContinuousMap.curry_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Pointwise integral `s ↦ ∫ t, k (s, t) * f t ∂μ` of a continuous kernel against an $L^2$
function is continuous. -/
theorem continuous_integral_kernel_mul_L2 (k : C(Ω × Ω, ℝ)) (μ : Measure Ω)
    [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    Continuous (fun s : Ω ↦ ∫ t, k (s, t) * f t ∂μ) := by
  have heq : (fun s : Ω ↦ ∫ t, k (s, t) * f t ∂μ) =
      fun s : Ω ↦ ⟪(k.curry s).toLp 2 μ ℝ, f⟫_ℝ :=
    funext fun s ↦ (inner_curry_toLp_eq_integral k μ f s).symm
  rw [heq]
  have hcont_cur : Continuous (fun s : Ω ↦ (k.curry s).toLp 2 μ ℝ) :=
    (ContinuousMap.toLp 2 μ ℝ).continuous.comp k.curry.continuous
  exact hcont_cur.inner continuous_const

private theorem norm_integral_kernel_mul_le (k : C(Ω × Ω, ℝ)) (μ : Measure Ω)
    [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) (s : Ω) :
    |∫ t, k (s, t) * f t ∂μ| ≤
      ((measureUnivNNReal μ : ℝ) ^ (2 : ℝ)⁻¹ * ‖k‖) * ‖f‖ := by
  rw [← inner_curry_toLp_eq_integral k μ f s]
  calc |⟪(k.curry s).toLp 2 μ ℝ, f⟫_ℝ|
      ≤ ‖(k.curry s).toLp 2 μ ℝ‖ * ‖f‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖(ContinuousMap.toLp 2 μ ℝ : C(Ω, ℝ) →L[ℝ] Lp ℝ 2 μ)‖ * ‖k.curry s‖) * ‖f‖ := by
        gcongr
        exact le_opNorm _ _
    _ ≤ ((measureUnivNNReal μ : ℝ) ^ (2 : ℝ)⁻¹ * ‖k‖) * ‖f‖ := by
        gcongr
        · simpa using ContinuousMap.toLp_norm_le (E := ℝ) (α := Ω) (p := 2) (𝕜 := ℝ) μ
        · rw [ContinuousMap.norm_le _ (norm_nonneg k)]
          intro t
          exact k.norm_coe_le_norm (s, t)

/-- Integral operator `K : Lp ℝ 2 μ →L[ℝ] C(Ω, ℝ)` associated with a continuous kernel
`k : C(Ω × Ω, ℝ)`, sending `f` to `s ↦ ∫ t, k (s, t) * f t ∂μ`. -/
def kernelContCLM (k : C(Ω × Ω, ℝ)) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Lp ℝ 2 μ →L[ℝ] C(Ω, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun s ↦ ∫ t, k (s, t) * f t ∂μ, continuous_integral_kernel_mul_L2 k μ f⟩
      map_add' := fun f₁ f₂ ↦ by
        ext s
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        rw [← inner_curry_toLp_eq_integral, ← inner_curry_toLp_eq_integral,
          ← inner_curry_toLp_eq_integral, inner_add_right]
      map_smul' := fun r f ↦ by
        ext s
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [← inner_curry_toLp_eq_integral, ← inner_curry_toLp_eq_integral,
          real_inner_smul_right] }
    ((measureUnivNNReal μ : ℝ) ^ (2 : ℝ)⁻¹ * ‖k‖)
    fun f ↦ by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro s
      exact norm_integral_kernel_mul_le k μ f s

/-- Unfolding formula for `kernelContCLM`. -/
theorem kernelContCLM_def (k : C(Ω × Ω, ℝ)) (μ : Measure Ω) [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    kernelContCLM k μ f =
      ⟨fun s ↦ ∫ t, k (s, t) * f t ∂μ, continuous_integral_kernel_mul_L2 k μ f⟩ := by
  rfl

/-- Pointwise evaluation of `kernelContCLM`. -/
@[simp, grind =]
theorem kernelContCLM_apply (k : C(Ω × Ω, ℝ)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Lp ℝ 2 μ) (s : Ω) :
    kernelContCLM k μ f s = ∫ t, k (s, t) * f t ∂μ := by
  rfl

/-- Inner-product representation of `kernelContCLM` in $L^2(\Omega, \mu)$. -/
theorem kernelContCLM_apply_eq_inner (k : C(Ω × Ω, ℝ)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Lp ℝ 2 μ) (s : Ω) :
    kernelContCLM k μ f s = ⟪(k.curry s).toLp 2 μ ℝ, f⟫_ℝ :=
  (inner_curry_toLp_eq_integral k μ f s).symm

end KernelCont

section KernelLp

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω]

/-- $L^2(\Omega, \mu)$-endomorphism integral operator associated with a continuous kernel
`k : C(Ω × Ω, ℝ)`, defined via `MeasureTheory.hilbertSchmidtIntegralCLM`. -/
def kernelLpCLM (k : C(Ω × Ω, ℝ)) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  hilbertSchmidtIntegralCLM (k.toLp 2 (μ.prod μ) ℝ)

/-- Unfolding formula for `kernelLpCLM`. -/
theorem kernelLpCLM_def (k : C(Ω × Ω, ℝ)) (μ : Measure Ω) [IsFiniteMeasure μ] :
    kernelLpCLM k μ = hilbertSchmidtIntegralCLM (k.toLp 2 (μ.prod μ) ℝ) := by
  rfl

/-- Almost-everywhere integral representation of `kernelLpCLM`. -/
theorem coeFn_kernelLpCLM (k : C(Ω × Ω, ℝ)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Lp ℝ 2 μ) :
    kernelLpCLM k μ f =ᵐ[μ] fun s ↦ ∫ t, k (s, t) * f t ∂μ := by
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM (k.toLp 2 (μ.prod μ) ℝ) f,
    Measure.ae_ae_of_ae_prod
      (ContinuousMap.coeFn_toLp (p := 2) (μ := μ.prod μ) (𝕜 := ℝ) k)] with s hs hks
  rw [kernelLpCLM_def, hs]
  refine integral_congr_ae ?_
  filter_upwards [hks] with t ht
  rw [ht]

/-- Composing `kernelContCLM k μ` with the canonical embedding `ContinuousMap.toLp 2 μ ℝ`
yields `kernelLpCLM k μ`. -/
theorem toLp_comp_kernelContCLM (k : C(Ω × Ω, ℝ)) (μ : Measure Ω) [IsFiniteMeasure μ] :
    (ContinuousMap.toLp 2 μ ℝ).comp (kernelContCLM k μ) = kernelLpCLM k μ := by
  ext f
  change ((ContinuousMap.toLp 2 μ ℝ) (kernelContCLM k μ f) : Ω → ℝ) =ᵐ[μ] kernelLpCLM k μ f
  exact (ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (kernelContCLM k μ f)).trans
    (coeFn_kernelLpCLM k μ f).symm

/-- Embedding `kernelContCLM k μ f` into $L^2(\Omega, \mu)$ yields `kernelLpCLM k μ f`. -/
@[simp, grind =]
theorem toLp_kernelContCLM (k : C(Ω × Ω, ℝ)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Lp ℝ 2 μ) :
    (kernelContCLM k μ f).toLp 2 μ ℝ = kernelLpCLM k μ f :=
  congrArg (fun T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ ↦ T f) (toLp_comp_kernelContCLM k μ)

end KernelLp

end KernelIntegral

/-! ### 2. RKHS Embeddings, Adjoint-Integral Identity, and Operator Positivity -/

section RKHSEmbedding

section RKHSCont

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
variable {H_K : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
  [RKHS ℝ H_K Ω ℝ]

omit [CompactSpace Ω] in
private lemma kernel_eq_smul_id_of_eq {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) (s t : Ω) :
    RKHS.kernel H_K s t = k (s, t) • ContinuousLinearMap.id ℝ ℝ := by
  ext
  simp [hk_eq s t, mul_comm]

omit [CompactSpace Ω] in
/-- Continuity of the operator-valued reproducing kernel `RKHS.kernel H_K` from continuity of
the scalar kernel `k : C(Ω × Ω, ℝ)`. -/
theorem continuous_kernel_of_eq {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) :
    Continuous (fun p : Ω × Ω ↦ RKHS.kernel H_K p.1 p.2) := by
  have heq : (fun p : Ω × Ω ↦ RKHS.kernel H_K p.1 p.2) =
      fun p : Ω × Ω ↦ k p • ContinuousLinearMap.id ℝ ℝ :=
    funext fun p ↦ kernel_eq_smul_id_of_eq hk_eq p.1 p.2
  rw [heq]
  exact k.continuous.smul continuous_const

/-- Bounded linear inclusion `H_K →L[ℝ] C(Ω, ℝ)` of a scalar RKHS with continuous reproducing
kernel `k : C(Ω × Ω, ℝ)`. -/
def rkhsToContCLM {k : C(Ω × Ω, ℝ)} (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) :
    H_K →L[ℝ] C(Ω, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨⇑g, RKHS.continuous_of_continuous_kernel (continuous_kernel_of_eq hk_eq) g⟩
      map_add' := fun _ _ ↦ by ext s; simp
      map_smul' := fun r g ↦ by ext s; simp }
    (Real.sqrt ‖k‖)
    fun g ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      rw [ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
      intro s
      have hbd := RKHS.norm_apply_le g s
      have hker_norm : ‖RKHS.kernel H_K s s‖ ≤ ‖k‖ := by
        rw [kernel_eq_smul_id_of_eq hk_eq s s, norm_smul, Real.norm_eq_abs,
          ContinuousLinearMap.norm_id, mul_one]
        exact k.norm_coe_le_norm (s, s)
      calc ‖g s‖ ≤ ‖g‖ * Real.sqrt ‖RKHS.kernel H_K s s‖ := hbd
        _ ≤ ‖g‖ * Real.sqrt ‖k‖ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hker_norm)
            (norm_nonneg g)
        _ = Real.sqrt ‖k‖ * ‖g‖ := mul_comm _ _

/-- Unfolding formula for `rkhsToContCLM`. -/
theorem rkhsToContCLM_def {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) (g : H_K) :
    rkhsToContCLM hk_eq g =
      ⟨⇑g, RKHS.continuous_of_continuous_kernel (continuous_kernel_of_eq hk_eq) g⟩ := by
  rfl

/-- Pointwise evaluation of `rkhsToContCLM`. -/
@[simp, grind =]
theorem rkhsToContCLM_apply {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) (g : H_K) (s : Ω) :
    rkhsToContCLM hk_eq g s = g s := by
  rfl

/-- `rkhsToContCLM` is injective. -/
theorem injective_rkhsToContCLM {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) :
    Function.Injective (rkhsToContCLM hk_eq) := fun _ _ h ↦
  RKHS.ext fun s ↦ congrArg (fun f : C(Ω, ℝ) ↦ f s) h

omit [CompactSpace Ω] in
/-- Symmetry of a continuous scalar kernel `k` realized by an RKHS. -/
theorem symm_of_scalar_rkhs_kernel_eq {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) (s t : Ω) :
    k (s, t) = k (t, s) := by
  have hadj : (RKHS.kernel H_K t s).adjoint = RKHS.kernel H_K s t :=
    (RKHS.isHermitian_kernel H_K).apply s t
  calc k (s, t) = RKHS.kernel H_K s t 1 := (hk_eq s t).symm
    _ = (RKHS.kernel H_K t s).adjoint 1 := by rw [hadj]
    _ = ⟪(RKHS.kernel H_K t s).adjoint 1, (1 : ℝ)⟫_ℝ := by simp
    _ = ⟪(1 : ℝ), RKHS.kernel H_K t s 1⟫_ℝ := ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = k (t, s) := by simp [hk_eq t s]

/-- Image of `RKHS.kerFun H_K s 1` under `rkhsToContCLM hk_eq` is `k.curry s`. -/
theorem rkhsToContCLM_kerFun_one {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) (s : Ω) :
    rkhsToContCLM hk_eq (RKHS.kerFun H_K s 1) = k.curry s := by
  ext t
  rw [rkhsToContCLM_apply, RKHS.kerFun_apply, hk_eq t s,
    symm_of_scalar_rkhs_kernel_eq hk_eq t s, ContinuousMap.curry_apply]

end RKHSCont

section RKHSLp

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω]
variable {H_K : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
  [RKHS ℝ H_K Ω ℝ]

/-- Continuous linear inclusion `H_K →L[ℝ] Lp ℝ 2 μ` of a scalar RKHS with continuous
reproducing kernel `k : C(Ω × Ω, ℝ)`. -/
def rkhsToLpCLM (μ : Measure Ω) [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) :
    H_K →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousMap.toLp 2 μ ℝ).comp (rkhsToContCLM hk_eq)

/-- Unfolding formula for `rkhsToLpCLM`. -/
theorem rkhsToLpCLM_def (μ : Measure Ω) [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) :
    rkhsToLpCLM (H_K := H_K) μ hk_eq = (ContinuousMap.toLp 2 μ ℝ).comp (rkhsToContCLM hk_eq) := by
  rfl

/-- Evaluation formula for `rkhsToLpCLM`. -/
@[simp, grind =]
theorem rkhsToLpCLM_apply (μ : Measure Ω) [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) (g : H_K) :
    rkhsToLpCLM μ hk_eq g = (rkhsToContCLM hk_eq g).toLp 2 μ ℝ := by
  rfl

/-- Almost-everywhere representative of `rkhsToLpCLM μ hk_eq g`. -/
theorem coeFn_rkhsToLpCLM (μ : Measure Ω) [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) (g : H_K) :
    rkhsToLpCLM μ hk_eq g =ᵐ[μ] g :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (rkhsToContCLM hk_eq g)

/-- Under an open-positive finite Borel measure `μ`, `rkhsToLpCLM μ hk_eq` is injective. -/
theorem injective_rkhsToLpCLM (μ : Measure Ω) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {k : C(Ω × Ω, ℝ)} (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) :
    Function.Injective (rkhsToLpCLM (H_K := H_K) μ hk_eq) :=
  (ContinuousMap.toLp_injective (E := ℝ) (p := 2) (𝕜 := ℝ) μ).comp
    (injective_rkhsToContCLM hk_eq)

/-- **Fundamental adjoint-integral identity**: the adjoint of the RKHS inclusion
`rkhsToLpCLM μ hk_eq : H_K →L[ℝ] Lp ℝ 2 μ` acts pointwise by kernel integration
`((rkhsToLpCLM μ hk_eq).adjoint h) s = kernelContCLM k μ h s`. -/
theorem adjoint_rkhsToLpCLM_apply (μ : Measure Ω) [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) (h : Lp ℝ 2 μ) (s : Ω) :
    ((rkhsToLpCLM (H_K := H_K) μ hk_eq).adjoint h) s = kernelContCLM k μ h s := by
  have h1 : ((rkhsToLpCLM (H_K := H_K) μ hk_eq).adjoint h) s =
      ⟪RKHS.kerFun H_K s 1, (rkhsToLpCLM (H_K := H_K) μ hk_eq).adjoint h⟫_ℝ := by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
  rw [h1, ContinuousLinearMap.adjoint_inner_right, rkhsToLpCLM_apply,
    rkhsToContCLM_kerFun_one hk_eq s, kernelContCLM_apply_eq_inner]

/-- In `C(Ω, ℝ)`, `rkhsToContCLM hk_eq ((rkhsToLpCLM μ hk_eq).adjoint h) = kernelContCLM k μ h`.
-/
theorem rkhsToContCLM_adjoint_rkhsToLpCLM (μ : Measure Ω) [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) (h : Lp ℝ 2 μ) :
    rkhsToContCLM hk_eq ((rkhsToLpCLM (H_K := H_K) μ hk_eq).adjoint h) =
      kernelContCLM k μ h := by
  ext s
  exact adjoint_rkhsToLpCLM_apply μ hk_eq h s

/-- Adjoint inner-product pairing between `Lp ℝ 2 μ` and `H_K`. -/
theorem inner_rkhsToLpCLM_eq (μ : Measure Ω) [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) (h : Lp ℝ 2 μ) (g : H_K) :
    ⟪h, rkhsToLpCLM (H_K := H_K) μ hk_eq g⟫_ℝ =
      ⟪(rkhsToLpCLM (H_K := H_K) μ hk_eq).adjoint h, g⟫_ℝ := by
  rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

end RKHSLp

section RKHSLpSecondCountable

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω]
variable {H_K : Type*} [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
  [RKHS ℝ H_K Ω ℝ]

/-- Operator factorization of the $L^2$ kernel integral operator:
`rkhsToLpCLM μ hk_eq ∘L (rkhsToLpCLM μ hk_eq).adjoint = kernelLpCLM k μ`. -/
theorem rkhsToLpCLM_comp_adjoint (μ : Measure Ω) [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) :
    (rkhsToLpCLM (H_K := H_K) μ hk_eq).comp (rkhsToLpCLM (H_K := H_K) μ hk_eq).adjoint =
      kernelLpCLM k μ := by
  ext h
  rw [ContinuousLinearMap.comp_apply, rkhsToLpCLM_apply,
    rkhsToContCLM_adjoint_rkhsToLpCLM μ hk_eq h, toLp_kernelContCLM]

/-- Squared RKHS norm of `(rkhsToLpCLM μ hk_eq).adjoint h` equals the quadratic form
`⟪h, kernelLpCLM k μ h⟫_ℝ`. -/
theorem norm_sq_adjoint_rkhsToLpCLM (μ : Measure Ω) [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) (h : Lp ℝ 2 μ) :
    ‖(rkhsToLpCLM (H_K := H_K) μ hk_eq).adjoint h‖ ^ 2 = ⟪h, kernelLpCLM k μ h⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, ← inner_rkhsToLpCLM_eq μ hk_eq h,
    ← ContinuousLinearMap.comp_apply, rkhsToLpCLM_comp_adjoint μ hk_eq]

end RKHSLpSecondCountable

end RKHSEmbedding

section Positivity

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

private lemma isPositive_comp_adjoint {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (T : E →L[ℝ] F) :
    (T.comp T.adjoint).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  · rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
    exact sq_nonneg _

/-- Positivity of `T.adjoint ∘L T` for any continuous linear map `T` between real Hilbert
spaces. -/
theorem isPositive_adjoint_comp {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (T : E →L[ℝ] F) :
    (T.adjoint.comp T).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨?_, fun g ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
    exact sq_nonneg _

/-- If `k : C(Ω × Ω, ℝ)` is positive semidefinite as a kernel matrix on `Ω`, then its integral
operator `kernelLpCLM k μ` is a positive operator on `Lp ℝ 2 μ`. -/
theorem isPositive_kernelLpCLM (k : C(Ω × Ω, ℝ)) (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) :
    (kernelLpCLM k μ).IsPositive := by
  let : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
  rw [← rkhsToLpCLM_comp_adjoint (H_K := hk.KolmogorovSpace) μ hk.rkhs_kernel_one]
  exact isPositive_comp_adjoint _

/-- If `k : C(Ω × Ω, ℝ)` is positive semidefinite as a kernel matrix on `Ω`, then its integral
operator `kernelLpCLM k μ` is self-adjoint on `Lp ℝ 2 μ`. -/
theorem isSelfAdjoint_kernelLpCLM (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) :
    IsSelfAdjoint (kernelLpCLM k μ) :=
  (isPositive_kernelLpCLM μ k hk).isSelfAdjoint

end Positivity

end

end

end Papers.arxiv_2608_17908
