module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Luo, "New inequalities for eigenvalues
   of the Dirichlet Laplacian on the hyperbolic space", arXiv:2604.20343,
   https://arxiv.org/abs/2604.20343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.DirichletBuckling
public import Papers.arxiv_2604_20343.C1Approximation

import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Multiplication, First-Order Operators, and Weak Integration by Parts on `SobolevH10`

Constructs bounded multiplication and first-order differential operators on
`TauCeti.Manifold.SobolevH10 I Ω` (`mulCLM`, `gradNormMulLp`, `gradDotLp`, `laplaceMulLp`,
`chengYangDivOp`) together with the weak integration-by-parts identities needed for the
Cheng–Yang eigenvalue inequality (`\cite{CY}`) without assuming $H^2$ eigenfunction regularity.

## Main declarations

* `continuous_integral_toLp_sq_mul`: continuity of quadratic weighted `L²` functionals on
  `SobolevH10 I Ω`.
* `mulCLM`, `mulCLM_ofSmoothCompact`, `toLp_mulCLM_ae_eq`, `mulCLM_ofC1Compact`: bounded
  multiplication by `C¹` functions on `SobolevH10 I Ω`.
* `gradNormMulLp`, `gradDotLp`, `laplaceMulLp`, `chengYangDivOp`: bounded linear extensions of
  `u ↦ u ‖∇f‖`, `u ↦ ⟪∇f, ∇u⟫`, `u ↦ u Δf`, and `u ↦ 2 ⟪∇f, ∇u⟫ + u Δf`.
* `inner_toLp_chengYangDivOp`, `dirichletForm_mulCLM_sub`, `dirichletForm_mulCLM_self`,
  `inner_toLp_mulCLM_chengYangDivOp`, `inner_toLp_gradDotLp`,
  `norm_sq_chengYangDivOp_const_laplace`, `norm_sq_chengYangDivOp_of_bounded_grad_laplace`:
  weak integration-by-parts identities on `SobolevH10 I Ω`.

## Source correspondence

* Supports Proposition (`\cite{CY}`, `L154–165`, `\ref{main ine}`) and the integration-by-parts
  identities in `L183–189` and `L234–245` of `arXiv:2604.20343`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace Papers.arxiv_2604_20343

/-! ### Section 1: Multiplication and First-Order Differential Operators on `SobolevH10` -/

section MultiplicationLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [SigmaCompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma memLp_indicator_mul {Ω : Opens M} {φ : M → ℝ} (hφ : Continuous φ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ (Ω : Set M), |φ x| ≤ C)
    (g : Lp ℝ 2 (riemannianVolume I M)) :
    MemLp (fun x ↦ (Ω : Set M).indicator φ x * g x) 2 (riemannianVolume I M) := by
  have hm : Measurable ((Ω : Set M).indicator φ) :=
    hφ.measurable.indicator Ω.isOpen.measurableSet
  refine (Lp.memLp g).of_le_mul (c := C)
    (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  by_cases hx : x ∈ (Ω : Set M)
  · rw [indicator_of_mem hx]
    exact mul_le_mul_of_nonneg_right (hbound x hx) (abs_nonneg _)
  · rw [indicator_of_notMem hx, abs_zero, zero_mul]
    positivity

private def lpMulByBoundedCLM (Ω : Opens M) {φ : M → ℝ} (hφ : Continuous φ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ (Ω : Set M), |φ x| ≤ C) :
    SobolevH10 I Ω →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  (LinearMap.mkContinuous
    { toFun g := (memLp_indicator_mul hφ hC hbound g).toLp _
      map_add' g₁ g₂ := by
        apply Lp.ext
        filter_upwards [(memLp_indicator_mul hφ hC hbound (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_indicator_mul hφ hC hbound g₁).toLp _)
            ((memLp_indicator_mul hφ hC hbound g₂).toLp _),
          (memLp_indicator_mul hφ hC hbound g₁).coeFn_toLp,
          (memLp_indicator_mul hφ hC hbound g₂).coeFn_toLp,
          Lp.coeFn_add g₁ g₂] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5
        rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' c g := by
        apply Lp.ext
        filter_upwards [(memLp_indicator_mul hφ hC hbound (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_indicator_mul hφ hC hbound g).toLp _),
          (memLp_indicator_mul hφ hC hbound g).coeFn_toLp,
          Lp.coeFn_smul c g] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3, h4]; ring } C fun g ↦ by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(memLp_indicator_mul hφ hC hbound g).coeFn_toLp] with x hx
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [hx, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    by_cases hxm : x ∈ (Ω : Set M)
    · rw [indicator_of_mem hxm]
      exact mul_le_mul_of_nonneg_right (hbound x hxm) (abs_nonneg _)
    · rw [indicator_of_notMem hxm, abs_zero, zero_mul]
      positivity).comp SobolevH10.toLp

private lemma lpMulByBoundedCLM_ae_eq {Ω : Opens M} {φ : M → ℝ} (hφ : Continuous φ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ (Ω : Set M), |φ x| ≤ C) (w : SobolevH10 I Ω) :
    lpMulByBoundedCLM Ω hφ hC hbound w =ᵐ[riemannianVolume I M]
      fun x ↦ φ x * SobolevH10.toLp w x := by
  have hcoe :=
    (memLp_indicator_mul hφ hC hbound (SobolevH10.toLp w)).coeFn_toLp
  filter_upwards [hcoe, toLp_ae_eq_zero_of_notMem w] with x hx hzero
  change lpMulByBoundedCLM Ω hφ hC hbound w x = _ at hx
  rw [hx]
  by_cases hxm : x ∈ (Ω : Set M)
  · rw [indicator_of_mem hxm]
  · rw [indicator_of_notMem hxm, hzero hxm, zero_mul, mul_zero]

/-- Continuity of `w ↦ ∫ (toLp w x)^2 * φ x dV` on `SobolevH10 I Ω` for bounded `φ`. -/
theorem continuous_integral_toLp_sq_mul (Ω : Opens M) {φ : M → ℝ} (hφ : Continuous φ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ (Ω : Set M), |φ x| ≤ C) :
    Continuous (fun w : SobolevH10 I Ω ↦
      ∫ x, SobolevH10.toLp w x ^ 2 * φ x ∂riemannianVolume I M) := by
  have heq : (fun w : SobolevH10 I Ω ↦
        ∫ x, SobolevH10.toLp w x ^ 2 * φ x ∂riemannianVolume I M) =
      fun w ↦ ⟪SobolevH10.toLp w, lpMulByBoundedCLM Ω hφ hC hbound w⟫_ℝ := by
    ext w
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lpMulByBoundedCLM_ae_eq hφ hC hbound w] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial]
    ring
  rw [heq]
  exact (SobolevH10.toLp.continuous).inner (lpMulByBoundedCLM Ω hφ hC hbound).continuous

/-- Continuous $L^2$-operator `w ↦ w * ‖∇f‖` on `SobolevH10 I Ω`. -/
def gradNormMulLp (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {Cg : ℝ} (hCg : 0 ≤ Cg) (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg) :
    SobolevH10 I Ω →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  lpMulByBoundedCLM Ω (continuous_norm_mgradient hf) hCg fun x hx ↦ by
    rw [abs_of_nonneg (norm_nonneg _)]; exact hg_b x hx

/-- Almost everywhere, `gradNormMulLp f w` equals `‖∇f‖ * toLp w`. -/
theorem gradNormMulLp_ae_eq (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {Cg : ℝ} (hCg : 0 ≤ Cg) (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg)
    (w : SobolevH10 I Ω) :
    gradNormMulLp Ω hf hCg hg_b w =ᵐ[riemannianVolume I M]
      fun x ↦ ‖mgradient I f x‖ * SobolevH10.toLp w x :=
  lpMulByBoundedCLM_ae_eq (continuous_norm_mgradient hf) hCg
    (fun x hx ↦ by rw [abs_of_nonneg (norm_nonneg _)]; exact hg_b x hx) w

/-- `‖gradNormMulLp f w‖² = ∫ (toLp w)² * ‖∇f‖² dV`. -/
theorem norm_sq_gradNormMulLp_eq (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {Cg : ℝ} (hCg : 0 ≤ Cg) (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg)
    (w : SobolevH10 I Ω) :
    ‖gradNormMulLp Ω hf hCg hg_b w‖ ^ 2 =
      ∫ x, SobolevH10.toLp w x ^ 2 * ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [gradNormMulLp_ae_eq Ω hf hCg hg_b w] with x hx
  rw [hx, Real.norm_eq_abs, sq_abs, mul_pow]
  ring

section T2Section

variable [T2Space M]

private lemma memLp_gradDot {Ω : Opens M} {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (φ : SmoothCompactSupport I Ω) :
    MemLp (fun x ↦ ⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ) 2 (riemannianVolume I M) :=
  (continuous_inner_mgradient hf (φ.contMDiff.of_le (by simp))).memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact fun x hx ↦ by
      by_contra hnot
      exact hx (by simp [mgradient_eq_zero_of_notMem_tsupport I hnot]))

private def preGradDotLinear (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    PreSobolevH10 I Ω →ₗ[ℝ] Lp ℝ 2 (riemannianVolume I M) where
  toFun u :=
    let φ := PreSobolevH10.ofPre u
    (memLp_gradDot hf φ).toLp _
  map_add' u₁ u₂ := by
    let φ₁ := PreSobolevH10.ofPre u₁
    let φ₂ := PreSobolevH10.ofPre u₂
    apply Lp.ext
    filter_upwards [(memLp_gradDot hf (PreSobolevH10.ofPre (u₁ + u₂))).coeFn_toLp,
      Lp.coeFn_add ((memLp_gradDot hf φ₁).toLp _) ((memLp_gradDot hf φ₂).toLp _),
      (memLp_gradDot hf φ₁).coeFn_toLp,
      (memLp_gradDot hf φ₂).coeFn_toLp] with x h1 h2 h3 h4
    simp only [Pi.add_apply] at h2
    rw [h1, h2, h3, h4, map_add]
    change ⟪mgradient I f x,
        mgradient I ((φ₁ + φ₂ : SmoothCompactSupport I Ω) : M → ℝ) x⟫_ℝ = _
    rw [SmoothCompactSupport.coe_add, mgradient_add
      ((φ₁.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)
      ((φ₂.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero),
      Pi.add_apply, inner_add_right]
  map_smul' c u := by
    let φ := PreSobolevH10.ofPre u
    apply Lp.ext
    filter_upwards [(memLp_gradDot hf (PreSobolevH10.ofPre (c • u))).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_gradDot hf φ).toLp _),
      (memLp_gradDot hf φ).coeFn_toLp] with x h1 h2 h3
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    rw [h1, h2, h3, map_smul]
    change ⟪mgradient I f x,
        mgradient I ((c • φ : SmoothCompactSupport I Ω) : M → ℝ) x⟫_ℝ = _
    rw [SmoothCompactSupport.coe_smul, mgradient_smul, Pi.smul_apply, real_inner_smul_right]

/-- Continuous $L^2$-operator `w ↦ ⟪∇f, ∇w⟫` on `SobolevH10 I Ω` for `C¹` functions `f` with
bounded gradient on `Ω`. -/
def gradDotLp (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {Cg : ℝ} (hCg : 0 ≤ Cg) (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg) :
    SobolevH10 I Ω →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  (LinearMap.mkContinuous (preGradDotLinear Ω hf) Cg fun u ↦ by
    let φ := PreSobolevH10.ofPre u
    have hpt : ∀ x, ‖⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ‖ ^ 2 ≤
        Cg ^ 2 * ‖mgradient I (φ : M → ℝ) x‖ ^ 2 := fun x ↦ by
      by_cases hx : x ∈ (Ω : Set M)
      · have hcs := abs_real_inner_le_norm (mgradient I f x) (mgradient I (φ : M → ℝ) x)
        have h1 : ‖⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ‖ ≤
            Cg * ‖mgradient I (φ : M → ℝ) x‖ := by
          rw [Real.norm_eq_abs]
          exact hcs.trans (mul_le_mul_of_nonneg_right (hg_b x hx) (norm_nonneg _))
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ _)
      · have hnot : x ∉ tsupport (φ : M → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
        rw [mgradient_eq_zero_of_notMem_tsupport I hnot, inner_zero_right, norm_zero,
          zero_pow two_ne_zero]
        positivity
    have hi1 : Integrable (fun x ↦ ‖⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ‖ ^ 2)
        (riemannianVolume I M) :=
      (memLp_gradDot hf φ).norm.integrable_sq
    have hi2 : Integrable (fun x ↦ ‖mgradient I (φ : M → ℝ) x‖ ^ 2)
        (riemannianVolume I M) := by
      simpa only [real_inner_self_eq_norm_sq] using
        integrable_inner_mgradient_smoothCompact I φ φ
    have hsq_u : ∫ x, ‖mgradient I (φ : M → ℝ) x‖ ^ 2 ∂riemannianVolume I M ≤ ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← PreSobolevH10.toPre_ofPre u, PreSobolevH10.inner_toPre,
        dirichletBilinForm_apply]
      simp_rw [← real_inner_self_eq_norm_sq]
      exact le_add_of_nonneg_left (massBilinForm_self_nonneg Ω φ)
    have hsq : ‖preGradDotLinear Ω hf u‖ ^ 2 ≤ (Cg * ‖u‖) ^ 2 := by
      change ‖(memLp_gradDot hf φ).toLp _‖ ^ 2 ≤ _
      rw [(memLp_gradDot hf φ).norm_toLp_sq, mul_pow]
      calc ∫ x, ‖⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ‖ ^ 2 ∂riemannianVolume I M
          ≤ ∫ x, Cg ^ 2 * ‖mgradient I (φ : M → ℝ) x‖ ^ 2 ∂riemannianVolume I M :=
            integral_mono hi1 (hi2.const_mul _) hpt
        _ = Cg ^ 2 * ∫ x, ‖mgradient I (φ : M → ℝ) x‖ ^ 2 ∂riemannianVolume I M :=
            integral_const_mul _ _
        _ ≤ Cg ^ 2 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left hsq_u (sq_nonneg _)
    have habs : |‖preGradDotLinear Ω hf u‖| ≤ |Cg * ‖u‖| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg hCg (norm_nonneg _))] at habs).fromCompletion

/-- On `SmoothCompactSupport`, `gradDotLp f` equals `⟪∇f, ∇φ⟫` almost everywhere. -/
theorem gradDotLp_ofSmoothCompact_ae_eq (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {Cg : ℝ} (hCg : 0 ≤ Cg) (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg)
    (φ : SmoothCompactSupport I Ω) :
    gradDotLp Ω hf hCg hg_b (SobolevH10.ofSmoothCompact φ) =ᵐ[riemannianVolume I M]
      fun x ↦ ⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ := by
  rw [gradDotLp, SobolevH10.ofSmoothCompact_apply, ContinuousLinearMap.fromCompletion_apply_coe,
    LinearMap.mkContinuous_apply]
  dsimp only [preGradDotLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [PreSobolevH10.ofPre_toPre]
  exact (memLp_gradDot hf φ).coeFn_toLp

/-- `gradDotLp` does not depend on the gradient bound constant `Cg`. -/
theorem gradDotLp_eq_of_bounds (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {Cg₁ Cg₂ : ℝ} (hCg₁ : 0 ≤ Cg₁) (hCg₂ : 0 ≤ Cg₂)
    (hg₁ : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg₁)
    (hg₂ : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg₂) :
    gradDotLp Ω hf hCg₁ hg₁ = gradDotLp Ω hf hCg₂ hg₂ := by
  apply DFunLike.coe_injective
  refine SobolevH10.denseRange_ofSmoothCompact.equalizer
    (gradDotLp Ω hf hCg₁ hg₁).continuous (gradDotLp Ω hf hCg₂ hg₂).continuous ?_
  funext φ
  simp only [Function.comp_apply]
  apply Lp.ext
  exact (gradDotLp_ofSmoothCompact_ae_eq Ω hf hCg₁ hg₁ φ).trans
    (gradDotLp_ofSmoothCompact_ae_eq Ω hf hCg₂ hg₂ φ).symm

end T2Section

section BoundarylessSection

variable [I.Boundaryless]

section MulSection

variable [T2Space M]

private lemma norm_ofC1Compact_sq_eq {Ω : Opens M} {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hs : HasCompactSupport h) (hsub : tsupport h ⊆ (Ω : Set M)) :
    ‖ofC1Compact hh hs hsub‖ ^ 2 =
      ∫ x, h x ^ 2 ∂riemannianVolume I M +
        ∫ x, ‖mgradient I h x‖ ^ 2 ∂riemannianVolume I M := by
  have h1 : ‖ofC1Compact hh hs hsub‖ ^ 2 =
      SobolevH10.massForm (ofC1Compact hh hs hsub) (ofC1Compact hh hs hsub) +
        SobolevH10.dirichletForm (ofC1Compact hh hs hsub) (ofC1Compact hh hs hsub) := by
    rw [← real_inner_self_eq_norm_sq, SobolevH10.massForm_apply,
      SobolevH10.dirichletForm_apply, add_sub_cancel]
  rw [h1, SobolevH10.massForm_apply, L2.inner_def, dirichletForm_ofC1Compact_self]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [toLp_ofC1Compact_ae_eq hh hs hsub] with x hx
  simp only [hx, RCLike.inner_apply, conj_trivial, sq]

section WithContMDiffRiemannian

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private def preMulLinear (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    PreSobolevH10 I Ω →ₗ[ℝ] SobolevH10 I Ω where
  toFun u :=
    let φ := PreSobolevH10.ofPre u
    ofC1Compact (hf.mul (φ.contMDiff.of_le (by simp)))
      (φ.hasCompactSupport.mul_left (f := f))
      ((tsupport_mul_subset_right (f := f) (g := (φ : M → ℝ))).trans φ.tsupport_subset)
  map_add' u₁ u₂ := by
    let φ₁ := PreSobolevH10.ofPre u₁
    let φ₂ := PreSobolevH10.ofPre u₂
    have heq : f * ((PreSobolevH10.ofPre (u₁ + u₂) : SmoothCompactSupport I Ω) : M → ℝ) =
        f * (φ₁ : M → ℝ) + f * (φ₂ : M → ℝ) := funext fun x ↦ by
      change f x * ((PreSobolevH10.ofPre (u₁ + u₂) : SmoothCompactSupport I Ω) : M → ℝ) x =
        f x * φ₁ x + f x * φ₂ x
      rw [map_add, SmoothCompactSupport.coe_add, Pi.add_apply, mul_add]
    have h1 := hf.mul (φ₁.contMDiff.of_le (by simp))
    have h2 := hf.mul (φ₂.contMDiff.of_le (by simp))
    have hs1 := φ₁.hasCompactSupport.mul_left (f := f)
    have hs2 := φ₂.hasCompactSupport.mul_left (f := f)
    have hsub1 := (tsupport_mul_subset_right (f := f) (g := (φ₁ : M → ℝ))).trans φ₁.tsupport_subset
    have hsub2 := (tsupport_mul_subset_right (f := f) (g := (φ₂ : M → ℝ))).trans φ₂.tsupport_subset
    dsimp only
    refine (ofC1Compact_eq_of_eq heq _ _ _ (h1.add h2) (hs1.add hs2)
      ((tsupport_add _ _).trans (union_subset hsub1 hsub2))).trans ?_
    exact ofC1Compact_add h1 hs1 hsub1 h2 hs2 hsub2
  map_smul' c u := by
    let φ := PreSobolevH10.ofPre u
    have heq : f * ((PreSobolevH10.ofPre (c • u) : SmoothCompactSupport I Ω) : M → ℝ) =
        (fun _ : M ↦ c) • (f * (φ : M → ℝ)) := funext fun x ↦ by
      change f x * ((PreSobolevH10.ofPre (c • u) : SmoothCompactSupport I Ω) : M → ℝ) x =
        c * (f x * φ x)
      rw [map_smul, SmoothCompactSupport.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have h1 := hf.mul (φ.contMDiff.of_le (by simp))
    have hs1 := φ.hasCompactSupport.mul_left (f := f)
    have hsub1 := (tsupport_mul_subset_right (f := f) (g := (φ : M → ℝ))).trans φ.tsupport_subset
    dsimp only
    refine (ofC1Compact_eq_of_eq heq _ _ _
      ((contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c)).smul h1)
      hs1.smul_left ((tsupport_smul_subset_right (fun _ : M ↦ c) _).trans hsub1)).trans ?_
    exact ofC1Compact_smul c h1 hs1 hsub1

/-- Continuous multiplication operator `w ↦ f * w` on `SobolevH10 I Ω` for `C¹` functions `f`
with bounded value and gradient on `Ω`. -/
def mulCLM (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) {Cf Cg : ℝ}
    (hf_b : ∀ x ∈ (Ω : Set M), |f x| ≤ Cf)
    (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg) :
    SobolevH10 I Ω →L[ℝ] SobolevH10 I Ω :=
  (LinearMap.mkContinuous (preMulLinear Ω hf) (Real.sqrt (3 * Cf ^ 2 + 2 * Cg ^ 2)) fun u ↦ by
    let φ := PreSobolevH10.ofPre u
    have hnorm := norm_ofC1Compact_sq_eq (hf.mul (φ.contMDiff.of_le (by simp)))
      (φ.hasCompactSupport.mul_left (f := f))
      ((tsupport_mul_subset_right (f := f) (g := (φ : M → ℝ))).trans φ.tsupport_subset)
    have hfmd : MDifferentiable I 𝓘(ℝ) f := hf.mdifferentiable one_ne_zero
    have hφmd : MDifferentiable I 𝓘(ℝ) (φ : M → ℝ) :=
      (φ.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero
    have hgrad := mgradient_mul hfmd hφmd
    have hK_const : 0 ≤ 3 * Cf ^ 2 + 2 * Cg ^ 2 := by positivity
    have hpt : ∀ x, (f * (φ : M → ℝ)) x ^ 2 +
          ‖mgradient I (f * (φ : M → ℝ)) x‖ ^ 2 ≤
        (3 * Cf ^ 2 + 2 * Cg ^ 2) * (φ x ^ 2 + ‖mgradient I (φ : M → ℝ) x‖ ^ 2) := fun x ↦ by
      by_cases hx : x ∈ (Ω : Set M)
      · have hg_pt : ‖mgradient I (f * (φ : M → ℝ)) x‖ ≤
            |f x| * ‖mgradient I (φ : M → ℝ) x‖ + |φ x| * ‖mgradient I f x‖ := by
          have hgr := congrFun hgrad x
          rw [hgr]
          refine (norm_add_le _ _).trans ?_
          simp only [norm_smul, Real.norm_eq_abs, le_refl]
        have hg_sq : ‖mgradient I (f * (φ : M → ℝ)) x‖ ^ 2 ≤
            2 * (Cf ^ 2 * ‖mgradient I (φ : M → ℝ) x‖ ^ 2) + 2 * (Cg ^ 2 * φ x ^ 2) := by
          have h1 : ‖mgradient I (f * (φ : M → ℝ)) x‖ ≤
              Cf * ‖mgradient I (φ : M → ℝ) x‖ + |φ x| * Cg :=
            hg_pt.trans (add_le_add
              (mul_le_mul_of_nonneg_right (hf_b x hx) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (hg_b x hx) (abs_nonneg _)))
          have h2 : ‖mgradient I (f * (φ : M → ℝ)) x‖ ^ 2 ≤
              (Cf * ‖mgradient I (φ : M → ℝ) x‖ + |φ x| * Cg) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          have h3 : (Cf * ‖mgradient I (φ : M → ℝ) x‖ + |φ x| * Cg) ^ 2 ≤
              2 * (Cf * ‖mgradient I (φ : M → ℝ) x‖) ^ 2 + 2 * (|φ x| * Cg) ^ 2 := by
            nlinarith [sq_nonneg (Cf * ‖mgradient I (φ : M → ℝ) x‖ - |φ x| * Cg)]
          refine h2.trans (h3.trans_eq ?_)
          rw [mul_pow, mul_pow, sq_abs]; ring
        have hfv : (f * (φ : M → ℝ)) x ^ 2 ≤ Cf ^ 2 * φ x ^ 2 := by
          change (f x * φ x) ^ 2 ≤ _
          rw [mul_pow]
          have hf2 : |f x| ^ 2 ≤ Cf ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf_b x hx) 2
          rw [sq_abs] at hf2
          exact mul_le_mul_of_nonneg_right hf2 (sq_nonneg _)
        nlinarith [sq_nonneg (φ x), sq_nonneg (‖mgradient I (φ : M → ℝ) x‖)]
      · have hφ0 : φ x = 0 := φ.eq_zero_of_notMem hx
        have hnot : x ∉ tsupport (f * (φ : M → ℝ)) := fun h ↦
          hx (φ.tsupport_subset (tsupport_mul_subset_right (f := f) (g := (φ : M → ℝ)) h))
        change (f x * φ x) ^ 2 + ‖mgradient I (f * (φ : M → ℝ)) x‖ ^ 2 ≤ _
        rw [hφ0, mul_zero, zero_pow two_ne_zero, zero_add,
          mgradient_eq_zero_of_notMem_tsupport I hnot, norm_zero, zero_pow two_ne_zero]
        positivity
    have hi1 : Integrable (fun x ↦ (f * (φ : M → ℝ)) x ^ 2) (riemannianVolume I M) :=
      ((hf.continuous.mul φ.continuous).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2)
          (φ.hasCompactSupport.mul_left (f := f)) (zero_pow two_ne_zero))
    have hi2 : Integrable (fun x ↦ ‖mgradient I (f * (φ : M → ℝ)) x‖ ^ 2)
        (riemannianVolume I M) :=
      (continuous_norm_sq_mgradient (hf.mul (φ.contMDiff.of_le (by simp)))
        ).integrable_of_hasCompactSupport (by
          simpa only [real_inner_self_eq_norm_sq] using
            (φ.hasCompactSupport.mul_left (f := f)).inner_mgradient (I := I)
              (mgradient I (f * (φ : M → ℝ))))
    have hi3 : Integrable (fun x ↦ φ x ^ 2) (riemannianVolume I M) := by
      simpa only [sq] using integrable_mul_smoothCompact I φ φ
    have hi4 : Integrable (fun x ↦ ‖mgradient I (φ : M → ℝ) x‖ ^ 2)
        (riemannianVolume I M) := by
      simpa only [real_inner_self_eq_norm_sq] using
        integrable_inner_mgradient_smoothCompact I φ φ
    have hsq_u : ‖u‖ ^ 2 = ∫ x, φ x ^ 2 ∂riemannianVolume I M +
        ∫ x, ‖mgradient I (φ : M → ℝ) x‖ ^ 2 ∂riemannianVolume I M := by
      rw [← real_inner_self_eq_norm_sq, ← PreSobolevH10.toPre_ofPre u, PreSobolevH10.inner_toPre,
        massBilinForm_apply, dirichletBilinForm_apply]
      simp_rw [real_inner_self_eq_norm_sq, sq]
      rfl
    have hsq_le : ‖preMulLinear Ω hf u‖ ^ 2 ≤
        (Real.sqrt (3 * Cf ^ 2 + 2 * Cg ^ 2) * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK_const, hsq_u]
      dsimp only [preMulLinear, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hnorm, ← integral_add hi1 hi2, ← integral_add hi3 hi4, ← integral_const_mul]
      exact integral_mono (hi1.add hi2) ((hi3.add hi4).const_mul _) hpt
    exact (sq_le_sq₀ (norm_nonneg (preMulLinear Ω hf u))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))).mp hsq_le).fromCompletion

/-- Value of `mulCLM` on `SobolevH10.ofSmoothCompact φ` is `ofC1Compact (f * φ)`. -/
theorem mulCLM_ofSmoothCompact (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) {Cf Cg : ℝ}
    (hf_b : ∀ x ∈ (Ω : Set M), |f x| ≤ Cf) (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg)
    (φ : SmoothCompactSupport I Ω) :
    mulCLM Ω hf hf_b hg_b (SobolevH10.ofSmoothCompact φ) =
      ofC1Compact (hf.mul (φ.contMDiff.of_le (by simp))) (φ.hasCompactSupport.mul_left (f := f))
        ((tsupport_mul_subset_right (f := f) (g := (φ : M → ℝ))).trans φ.tsupport_subset) := by
  rw [mulCLM, SobolevH10.ofSmoothCompact_apply, ContinuousLinearMap.fromCompletion_apply_coe,
    LinearMap.mkContinuous_apply]
  dsimp only [preMulLinear, LinearMap.coe_mk, AddHom.coe_mk]
  exact ofC1Compact_eq_of_eq (by simp [PreSobolevH10.ofPre_toPre]) _ _ _ _ _ _

/-- Almost everywhere, `toLp (mulCLM f w)` equals `f * toLp w`. -/
theorem toLp_mulCLM_ae_eq (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) {Cf Cg : ℝ}
    (hf_b : ∀ x ∈ (Ω : Set M), |f x| ≤ Cf) (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg)
    (w : SobolevH10 I Ω) :
    SobolevH10.toLp (mulCLM Ω hf hf_b hg_b w) =ᵐ[riemannianVolume I M]
      fun x ↦ f x * SobolevH10.toLp w x := by
  have hCf' : 0 ≤ max Cf 0 := le_max_right _ _
  have hf_b' : ∀ x ∈ (Ω : Set M), |f x| ≤ max Cf 0 := fun x hx ↦ (hf_b x hx).trans (le_max_left _ _)
  let L₁ : SobolevH10 I Ω →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
    SobolevH10.toLp.comp (mulCLM Ω hf hf_b hg_b)
  let L₂ : SobolevH10 I Ω →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
    lpMulByBoundedCLM Ω hf.continuous hCf' hf_b'
  have hL : L₁ = L₂ := by
    apply DFunLike.coe_injective
    refine SobolevH10.denseRange_ofSmoothCompact.equalizer L₁.continuous L₂.continuous ?_
    funext φ
    simp only [Function.comp_apply, L₁, L₂, ContinuousLinearMap.comp_apply]
    rw [mulCLM_ofSmoothCompact]
    apply Lp.ext
    filter_upwards [toLp_ofC1Compact_ae_eq _ _ _,
      lpMulByBoundedCLM_ae_eq hf.continuous hCf' hf_b' (SobolevH10.ofSmoothCompact φ),
      SobolevH10.toLp_ofSmoothCompact_ae_eq φ] with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  have heq : (L₁ w : M → ℝ) = (L₂ w : M → ℝ) :=
    congrArg (fun z : Lp ℝ 2 (riemannianVolume I M) ↦ (z : M → ℝ)) (DFunLike.congr_fun hL w)
  filter_upwards [lpMulByBoundedCLM_ae_eq hf.continuous hCf' hf_b' w] with x hx
  change (L₁ w : M → ℝ) x = _
  rw [heq]
  exact hx

/-- On `ofC1Compact h`, `mulCLM f` coincides with `ofC1Compact (f * h)`. -/
theorem mulCLM_ofC1Compact (Ω : Opens M) {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hh : ContMDiff I 𝓘(ℝ) 1 h) (hs : HasCompactSupport h) (hsub : tsupport h ⊆ (Ω : Set M))
    {Cf Cg : ℝ} (hf_b : ∀ x ∈ (Ω : Set M), |f x| ≤ Cf)
    (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg) :
    mulCLM Ω hf hf_b hg_b (ofC1Compact hh hs hsub) =
      ofC1Compact (hf.mul hh) (hs.mul_left (f := f))
        ((tsupport_mul_subset_right (f := f) (g := h)).trans hsub) := by
  apply SobolevH10.toLp_injective
  apply Lp.ext
  filter_upwards [toLp_mulCLM_ae_eq Ω hf hf_b hg_b (ofC1Compact hh hs hsub),
    toLp_ofC1Compact_ae_eq hh hs hsub,
    toLp_ofC1Compact_ae_eq (hf.mul hh) (hs.mul_left (f := f))
      ((tsupport_mul_subset_right (f := f) (g := h)).trans hsub)] with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- `mulCLM` is symmetric with respect to `L²` pairings on `SobolevH10 I Ω`. -/
theorem inner_toLp_mulCLM (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) {Cf Cg : ℝ}
    (hf_b : ∀ x ∈ (Ω : Set M), |f x| ≤ Cf) (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg)
    (w v : SobolevH10 I Ω) :
    ⟪SobolevH10.toLp (mulCLM Ω hf hf_b hg_b w), SobolevH10.toLp v⟫_ℝ =
      ⟪SobolevH10.toLp w, SobolevH10.toLp (mulCLM Ω hf hf_b hg_b v)⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toLp_mulCLM_ae_eq Ω hf hf_b hg_b w,
    toLp_mulCLM_ae_eq Ω hf hf_b hg_b v] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
  ring

end WithContMDiffRiemannian

end MulSection

end BoundarylessSection

section LaplaceSection

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Continuous $L^2$-operator `w ↦ w * Δf` on `SobolevH10 I Ω` for `C²` functions `f` with
bounded Laplacian on `Ω`. -/
def laplaceMulLp (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    {Cl : ℝ} (hCl : 0 ≤ Cl) (hl_b : ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl) :
    SobolevH10 I Ω →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  lpMulByBoundedCLM Ω (continuous_laplaceBeltrami hf) hCl hl_b

/-- Almost everywhere, `laplaceMulLp f w` equals `Δf * toLp w`. -/
theorem laplaceMulLp_ae_eq (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    {Cl : ℝ} (hCl : 0 ≤ Cl) (hl_b : ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl)
    (w : SobolevH10 I Ω) :
    laplaceMulLp Ω hf hCl hl_b w =ᵐ[riemannianVolume I M]
      fun x ↦ laplaceBeltrami I f x * SobolevH10.toLp w x :=
  lpMulByBoundedCLM_ae_eq (continuous_laplaceBeltrami hf) hCl hl_b w

/-- On `SmoothCompactSupport`, `laplaceMulLp f` equals `Δf * φ` almost everywhere. -/
theorem laplaceMulLp_ofSmoothCompact_ae_eq (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    {Cl : ℝ} (hCl : 0 ≤ Cl) (hl_b : ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl)
    (φ : SmoothCompactSupport I Ω) :
    laplaceMulLp Ω hf hCl hl_b (SobolevH10.ofSmoothCompact φ) =ᵐ[riemannianVolume I M]
      fun x ↦ laplaceBeltrami I f x * φ x := by
  filter_upwards [laplaceMulLp_ae_eq Ω hf hCl hl_b (SobolevH10.ofSmoothCompact φ),
    SobolevH10.toLp_ofSmoothCompact_ae_eq φ] with x h1 h2
  rw [h1, h2]

/-- `laplaceMulLp` does not depend on the Laplacian bound constant `Cl`. -/
theorem laplaceMulLp_eq_of_bounds (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    {Cl₁ Cl₂ : ℝ} (hCl₁ : 0 ≤ Cl₁) (hCl₂ : 0 ≤ Cl₂)
    (hl₁ : ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl₁)
    (hl₂ : ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl₂) :
    laplaceMulLp Ω hf hCl₁ hl₁ = laplaceMulLp Ω hf hCl₂ hl₂ := by
  ext1 w
  apply Lp.ext
  exact (laplaceMulLp_ae_eq Ω hf hCl₁ hl₁ w).trans (laplaceMulLp_ae_eq Ω hf hCl₂ hl₂ w).symm

section ChengYangDivSection

variable [T2Space M]

/-- Continuous Cheng–Yang divergence operator `w ↦ 2 ⟪∇f, ∇w⟫ + w Δf` on `SobolevH10 I Ω`. -/
def chengYangDivOp (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    {Cg Cl : ℝ} (hCg : 0 ≤ Cg) (hCl : 0 ≤ Cl)
    (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg)
    (hl_b : ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl) :
    SobolevH10 I Ω →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  (2 : ℝ) • gradDotLp Ω (hf.of_le (by simp)) hCg hg_b + laplaceMulLp Ω hf hCl hl_b

theorem chengYangDivOp_def (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    {Cg Cl : ℝ} (hCg : 0 ≤ Cg) (hCl : 0 ≤ Cl)
    (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg)
    (hl_b : ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl) (w : SobolevH10 I Ω) :
    chengYangDivOp Ω hf hCg hCl hg_b hl_b w =
      (2 : ℝ) • gradDotLp Ω (hf.of_le (by simp)) hCg hg_b w +
        laplaceMulLp Ω hf hCl hl_b w := by
  simp only [chengYangDivOp, add_apply, smul_apply]

/-- On `SmoothCompactSupport`, `chengYangDivOp f` equals `2 ⟪∇f, ∇φ⟫ + φ Δf` a.e. -/
theorem chengYangDivOp_ofSmoothCompact_ae_eq (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    {Cg Cl : ℝ} (hCg : 0 ≤ Cg) (hCl : 0 ≤ Cl)
    (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg)
    (hl_b : ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl)
    (φ : SmoothCompactSupport I Ω) :
    chengYangDivOp Ω hf hCg hCl hg_b hl_b (SobolevH10.ofSmoothCompact φ) =ᵐ[riemannianVolume I M]
      fun x ↦ 2 * ⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ +
        φ x * laplaceBeltrami I f x := by
  rw [chengYangDivOp_def]
  filter_upwards [Lp.coeFn_add ((2 : ℝ) • gradDotLp Ω (hf.of_le (by simp)) hCg hg_b
        (SobolevH10.ofSmoothCompact φ))
      (laplaceMulLp Ω hf hCl hl_b (SobolevH10.ofSmoothCompact φ)),
    Lp.coeFn_smul (2 : ℝ) (gradDotLp Ω (hf.of_le (by simp)) hCg hg_b
      (SobolevH10.ofSmoothCompact φ)),
    gradDotLp_ofSmoothCompact_ae_eq Ω (hf.of_le (by simp)) hCg hg_b φ,
    laplaceMulLp_ofSmoothCompact_ae_eq Ω hf hCl hl_b φ] with x h1 h2 h3 h4
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
  rw [h1, h2, h3, h4, mul_comm (φ x)]

/-- `chengYangDivOp` does not depend on the bound constants `(Cg, Cl)`. -/
theorem chengYangDivOp_eq_of_bounds (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    {Cg₁ Cg₂ Cl₁ Cl₂ : ℝ} (hCg₁ : 0 ≤ Cg₁) (hCg₂ : 0 ≤ Cg₂) (hCl₁ : 0 ≤ Cl₁) (hCl₂ : 0 ≤ Cl₂)
    (hg₁ : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg₁)
    (hg₂ : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg₂)
    (hl₁ : ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl₁)
    (hl₂ : ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl₂) :
    chengYangDivOp Ω hf hCg₁ hCl₁ hg₁ hl₁ = chengYangDivOp Ω hf hCg₂ hCl₂ hg₂ hl₂ := by
  ext1 w
  simp only [chengYangDivOp_def]
  rw [gradDotLp_eq_of_bounds Ω (hf.of_le (by simp)) hCg₁ hCg₂ hg₁ hg₂,
    laplaceMulLp_eq_of_bounds Ω hf hCl₁ hCl₂ hl₁ hl₂]

end ChengYangDivSection

end LaplaceSection

end MultiplicationLp

end Papers.arxiv_2604_20343

end
