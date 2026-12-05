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
public import Papers.arxiv_2604_20343.SobolevOperators

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weak Integration-by-Parts Identities on `SobolevH10`

Establishes the weak integration-by-parts identities for `mulCLM`, `gradNormMulLp`, `gradDotLp`,
`laplaceMulLp`, and `chengYangDivOp` on `TauCeti.Manifold.SobolevH10 I Ω` by continuous density of
`SmoothCompactSupport I Ω`, avoiding any $H^2$ eigenfunction regularity assumptions.

## Main declarations

* `inner_toLp_chengYangDivOp`, `inner_toLp_chengYangDivOp_self`: antisymmetric pairing of
  `chengYangDivOp f` against `toLp`.
* `dirichletForm_mulCLM_sub`, `dirichletForm_mulCLM_self`: commutator and product-energy
  identities for `mulCLM f`.
* `inner_toLp_mulCLM_chengYangDivOp`, `inner_toLp_gradDotLp`: pairing identities yielding
  `‖u ∇f‖²` and `⟪toLp w, gradDotLp f w⟫`.
* `norm_sq_chengYangDivOp_const_laplace`, `norm_sq_chengYangDivOp_of_bounded_grad_laplace`:
  quadratic divergence norm expansions for constant `Δf` and bounded `⟪∇f, ∇(Δf)⟫`.

## Source correspondence

* Supports Proposition (`\cite{CY}`, `L154–165`, `\ref{main ine}`) and the integration-by-parts
  calculations in `L183–189` and `L234–245` of `arXiv:2604.20343`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace Papers.arxiv_2604_20343

/-! ### Weak Integration-by-Parts Identities on `SobolevH10` -/

section WeakIBP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Antisymmetry identity:
`⟪toLp v, chengYangDivOp f w⟫ = ⟪toLp v, gradDotLp f w⟫ - ⟪toLp w, gradDotLp f v⟫`. -/
theorem inner_toLp_chengYangDivOp (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    {Cg Cl : ℝ} (hCg : 0 ≤ Cg) (hCl : 0 ≤ Cl)
    (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg)
    (hl_b : ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl)
    (v w : SobolevH10 I Ω) :
    ⟪SobolevH10.toLp v, chengYangDivOp Ω hf hCg hCl hg_b hl_b w⟫_ℝ =
      ⟪SobolevH10.toLp v, gradDotLp Ω (hf.of_le (by simp)) hCg hg_b w⟫_ℝ -
        ⟪SobolevH10.toLp w, gradDotLp Ω (hf.of_le (by simp)) hCg hg_b v⟫_ℝ := by
  induction v using SobolevH10.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h φ =>
    induction w using SobolevH10.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | h ψ =>
      have hf1 : ContMDiff I 𝓘(ℝ) 1 f := hf.of_le (by simp)
      have hφψ_c1 : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ φ x * ψ x) :=
        (φ.contMDiff.of_le (by simp)).mul (ψ.contMDiff.of_le (by simp))
      have hφψ_supp : HasCompactSupport (fun x ↦ φ x * ψ x) :=
        φ.hasCompactSupport.mul_right
      have hgreen := integral_mul_laplaceBeltrami hφψ_c1 hφψ_supp hf
      have hgrad_prod := mgradient_mul ((φ.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)
        ((ψ.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)
      have hLHS : ⟪SobolevH10.toLp (SobolevH10.ofSmoothCompact φ),
            chengYangDivOp Ω hf hCg hCl hg_b hl_b (SobolevH10.ofSmoothCompact ψ)⟫_ℝ =
          ∫ x, 2 * φ x * ⟪mgradient I f x, mgradient I (ψ : M → ℝ) x⟫_ℝ +
            (φ x * ψ x) * laplaceBeltrami I f x ∂riemannianVolume I M := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [SobolevH10.toLp_ofSmoothCompact_ae_eq φ,
          chengYangDivOp_ofSmoothCompact_ae_eq Ω hf hCg hCl hg_b hl_b ψ] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial]
        ring
      have hR1 : ⟪SobolevH10.toLp (SobolevH10.ofSmoothCompact φ),
            gradDotLp Ω hf1 hCg hg_b (SobolevH10.ofSmoothCompact ψ)⟫_ℝ =
          ∫ x, φ x * ⟪mgradient I f x, mgradient I (ψ : M → ℝ) x⟫_ℝ ∂riemannianVolume I M := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [SobolevH10.toLp_ofSmoothCompact_ae_eq φ,
          gradDotLp_ofSmoothCompact_ae_eq Ω hf1 hCg hg_b ψ] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      have hR2 : ⟪SobolevH10.toLp (SobolevH10.ofSmoothCompact ψ),
            gradDotLp Ω hf1 hCg hg_b (SobolevH10.ofSmoothCompact φ)⟫_ℝ =
          ∫ x, ψ x * ⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ ∂riemannianVolume I M := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [SobolevH10.toLp_ofSmoothCompact_ae_eq ψ,
          gradDotLp_ofSmoothCompact_ae_eq Ω hf1 hCg hg_b φ] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      have hi1 : Integrable (fun x ↦ 2 * φ x * ⟪mgradient I f x,
          mgradient I (ψ : M → ℝ) x⟫_ℝ) (riemannianVolume I M) :=
        ((φ.continuous.const_mul 2).mul (continuous_inner_mgradient hf1
          (ψ.contMDiff.of_le (by simp)))).integrable_of_hasCompactSupport
          ((HasCompactSupport.comp_left (g := fun t : ℝ ↦ 2 * t)
            φ.hasCompactSupport (mul_zero 2)).mul_right)
      have hi2 : Integrable (fun x ↦ (φ x * ψ x) * laplaceBeltrami I f x)
          (riemannianVolume I M) :=
        ((φ.continuous.mul ψ.continuous).mul (continuous_laplaceBeltrami hf)
          ).integrable_of_hasCompactSupport hφψ_supp.mul_right
      have hi_a : Integrable (fun x ↦ φ x * ⟪mgradient I f x,
          mgradient I (ψ : M → ℝ) x⟫_ℝ) (riemannianVolume I M) :=
        (φ.continuous.mul (continuous_inner_mgradient hf1 (ψ.contMDiff.of_le (by simp)))
          ).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
      have hi_b : Integrable (fun x ↦ ψ x * ⟪mgradient I f x,
          mgradient I (φ : M → ℝ) x⟫_ℝ) (riemannianVolume I M) :=
        (ψ.continuous.mul (continuous_inner_mgradient hf1 (φ.contMDiff.of_le (by simp)))
          ).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_right
      have hgreen' : ∫ x, (φ x * ψ x) * laplaceBeltrami I f x ∂riemannianVolume I M =
          -(∫ x, φ x * ⟪mgradient I f x, mgradient I (ψ : M → ℝ) x⟫_ℝ ∂riemannianVolume I M +
            ∫ x, ψ x * ⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ ∂riemannianVolume I M) := by
        rw [hgreen, ← integral_add hi_a hi_b]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hgr : mgradient I (fun y ↦ φ y * ψ y) x =
            φ x • mgradient I (ψ : M → ℝ) x + ψ x • mgradient I (φ : M → ℝ) x :=
          congrFun hgrad_prod x
        rw [hgr, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_comm (mgradient I (ψ : M → ℝ) x),
          real_inner_comm (mgradient I (φ : M → ℝ) x)]
      rw [hLHS, hR1, hR2, integral_add hi1 hi2, hgreen']
      have h2eq : ∫ x, 2 * φ x * ⟪mgradient I f x, mgradient I (ψ : M → ℝ) x⟫_ℝ
            ∂riemannianVolume I M =
          2 * ∫ x, φ x * ⟪mgradient I f x, mgradient I (ψ : M → ℝ) x⟫_ℝ
            ∂riemannianVolume I M := by
        simp_rw [mul_assoc, integral_const_mul]
      rw [h2eq]
      ring

/-- Diagonal vanishing: `⟪toLp w, chengYangDivOp f w⟫ = 0`. -/
theorem inner_toLp_chengYangDivOp_self (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    {Cg Cl : ℝ} (hCg : 0 ≤ Cg) (hCl : 0 ≤ Cl)
    (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg)
    (hl_b : ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl)
    (w : SobolevH10 I Ω) :
    ⟪SobolevH10.toLp w, chengYangDivOp Ω hf hCg hCl hg_b hl_b w⟫_ℝ = 0 := by
  rw [inner_toLp_chengYangDivOp, sub_self]

/-- Commutator identity: `D(w, f v) - D(f w, v) = ⟪toLp v, chengYangDivOp f w⟫`. -/
theorem dirichletForm_mulCLM_sub (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    {Cf Cg Cl : ℝ} (hCg : 0 ≤ Cg) (hCl : 0 ≤ Cl)
    (hf_b : ∀ x ∈ (Ω : Set M), |f x| ≤ Cf) (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg)
    (hl_b : ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl)
    (w v : SobolevH10 I Ω) :
    SobolevH10.dirichletForm w (mulCLM Ω (hf.of_le (by simp)) hf_b hg_b v) -
        SobolevH10.dirichletForm (mulCLM Ω (hf.of_le (by simp)) hf_b hg_b w) v =
      ⟪SobolevH10.toLp v, chengYangDivOp Ω hf hCg hCl hg_b hl_b w⟫_ℝ := by
  rw [inner_toLp_chengYangDivOp]
  induction w using SobolevH10.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h ψ =>
    induction v using SobolevH10.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | h φ =>
      have hf1 : ContMDiff I 𝓘(ℝ) 1 f := hf.of_le (by simp)
      have hsymm : ∀ a b : SobolevH10 I Ω,
          SobolevH10.dirichletForm a b = SobolevH10.dirichletForm b a := fun a b ↦ by
        simp only [SobolevH10.dirichletForm_apply, real_inner_comm]
      rw [mulCLM_ofSmoothCompact, mulCLM_ofSmoothCompact, hsymm (SobolevH10.ofSmoothCompact ψ),
        dirichletForm_ofC1Compact_smoothCompact, dirichletForm_ofC1Compact_smoothCompact]
      have hgrad_fφ := mgradient_mul (hf1.mdifferentiable one_ne_zero)
        ((φ.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)
      have hgrad_fψ := mgradient_mul (hf1.mdifferentiable one_ne_zero)
        ((ψ.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)
      have hLHS1 : ∫ x, ⟪mgradient I (f * (φ : M → ℝ)) x,
            mgradient I (ψ : M → ℝ) x⟫_ℝ ∂riemannianVolume I M =
          ∫ x, f x * ⟪mgradient I (φ : M → ℝ) x, mgradient I (ψ : M → ℝ) x⟫_ℝ +
            φ x * ⟪mgradient I f x, mgradient I (ψ : M → ℝ) x⟫_ℝ ∂riemannianVolume I M := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hgr : mgradient I (f * (φ : M → ℝ)) x =
            f x • mgradient I (φ : M → ℝ) x + φ x • mgradient I f x :=
          congrFun hgrad_fφ x
        rw [hgr, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hLHS2 : ∫ x, ⟪mgradient I (f * (ψ : M → ℝ)) x,
            mgradient I (φ : M → ℝ) x⟫_ℝ ∂riemannianVolume I M =
          ∫ x, f x * ⟪mgradient I (ψ : M → ℝ) x, mgradient I (φ : M → ℝ) x⟫_ℝ +
            ψ x * ⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ ∂riemannianVolume I M := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hgr : mgradient I (f * (ψ : M → ℝ)) x =
            f x • mgradient I (ψ : M → ℝ) x + ψ x • mgradient I f x :=
          congrFun hgrad_fψ x
        rw [hgr, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hi_fφψ : Integrable (fun x ↦ f x * ⟪mgradient I (φ : M → ℝ) x,
          mgradient I (ψ : M → ℝ) x⟫_ℝ) (riemannianVolume I M) :=
        (hf1.continuous.mul (continuous_inner_mgradient (φ.contMDiff.of_le (by simp))
          (ψ.contMDiff.of_le (by simp)))).integrable_of_hasCompactSupport
          (φ.hasCompactSupport.inner_mgradient (I := I) _).mul_left
      have hi_fψφ : Integrable (fun x ↦ f x * ⟪mgradient I (ψ : M → ℝ) x,
          mgradient I (φ : M → ℝ) x⟫_ℝ) (riemannianVolume I M) := by
        simpa only [real_inner_comm] using hi_fφψ
      have hi_φfψ : Integrable (fun x ↦ φ x * ⟪mgradient I f x,
          mgradient I (ψ : M → ℝ) x⟫_ℝ) (riemannianVolume I M) :=
        (φ.continuous.mul (continuous_inner_mgradient hf1 (ψ.contMDiff.of_le (by simp)))
          ).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
      have hi_ψfφ : Integrable (fun x ↦ ψ x * ⟪mgradient I f x,
          mgradient I (φ : M → ℝ) x⟫_ℝ) (riemannianVolume I M) :=
        (ψ.continuous.mul (continuous_inner_mgradient hf1 (φ.contMDiff.of_le (by simp)))
          ).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_right
      have hR1 : ⟪SobolevH10.toLp (SobolevH10.ofSmoothCompact φ),
            gradDotLp Ω hf1 hCg hg_b (SobolevH10.ofSmoothCompact ψ)⟫_ℝ =
          ∫ x, φ x * ⟪mgradient I f x, mgradient I (ψ : M → ℝ) x⟫_ℝ ∂riemannianVolume I M := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [SobolevH10.toLp_ofSmoothCompact_ae_eq φ,
          gradDotLp_ofSmoothCompact_ae_eq Ω hf1 hCg hg_b ψ] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      have hR2 : ⟪SobolevH10.toLp (SobolevH10.ofSmoothCompact ψ),
            gradDotLp Ω hf1 hCg hg_b (SobolevH10.ofSmoothCompact φ)⟫_ℝ =
          ∫ x, ψ x * ⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ ∂riemannianVolume I M := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [SobolevH10.toLp_ofSmoothCompact_ae_eq ψ,
          gradDotLp_ofSmoothCompact_ae_eq Ω hf1 hCg hg_b φ] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hLHS1, hLHS2, integral_add hi_fφψ hi_φfψ, integral_add hi_fψφ hi_ψfφ, hR1, hR2]
      have hcomm_int : ∫ x, f x * ⟪mgradient I (φ : M → ℝ) x, mgradient I (ψ : M → ℝ) x⟫_ℝ
            ∂riemannianVolume I M =
          ∫ x, f x * ⟪mgradient I (ψ : M → ℝ) x, mgradient I (φ : M → ℝ) x⟫_ℝ
            ∂riemannianVolume I M := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [real_inner_comm]
      rw [hcomm_int]
      ring

/-- Energy difference identity: `D(f w, f w) - D(w, f (f w)) = ‖gradNormMulLp f w‖²`. -/
theorem dirichletForm_mulCLM_self (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    {Cf Cg : ℝ} (hCg : 0 ≤ Cg)
    (hf_b : ∀ x ∈ (Ω : Set M), |f x| ≤ Cf) (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg)
    (w : SobolevH10 I Ω) :
    SobolevH10.dirichletForm (mulCLM Ω hf hf_b hg_b w) (mulCLM Ω hf hf_b hg_b w) -
        SobolevH10.dirichletForm w (mulCLM Ω hf hf_b hg_b (mulCLM Ω hf hf_b hg_b w)) =
      ‖gradNormMulLp Ω hf hCg hg_b w‖ ^ 2 := by
  induction w using SobolevH10.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h φ =>
    rw [mulCLM_ofSmoothCompact, mulCLM_ofC1Compact, dirichletForm_ofC1Compact_self]
    have hsymm : ∀ a b : SobolevH10 I Ω,
        SobolevH10.dirichletForm a b = SobolevH10.dirichletForm b a := fun a b ↦ by
      simp only [SobolevH10.dirichletForm_apply, real_inner_comm]
    rw [hsymm (SobolevH10.ofSmoothCompact φ), dirichletForm_ofC1Compact_smoothCompact,
      norm_sq_gradNormMulLp_eq]
    have hfmd : MDifferentiable I 𝓘(ℝ) f := hf.mdifferentiable one_ne_zero
    have hf2md : MDifferentiable I 𝓘(ℝ) (fun x ↦ f x ^ 2) := (hf.pow 2).mdifferentiable one_ne_zero
    have hφmd : MDifferentiable I 𝓘(ℝ) (φ : M → ℝ) :=
      (φ.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero
    have hgrad1 := mgradient_mul hfmd hφmd
    have hgrad2 := mgradient_mul hf2md hφmd
    have hgrad_sq : ∀ x, mgradient I (fun y ↦ f y ^ 2) x = (2 * f x) • mgradient I f x := fun x ↦
      mgradient_comp_hasDerivAt (I := I) (g := fun t : ℝ ↦ t ^ 2)
        (by simpa [pow_one] using hasDerivAt_pow 2 (f x)) (hfmd x)
    have hpt1 : ∀ x, ‖mgradient I (f * (φ : M → ℝ)) x‖ ^ 2 =
        f x ^ 2 * ‖mgradient I (φ : M → ℝ) x‖ ^ 2 +
          2 * f x * φ x * ⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ +
          φ x ^ 2 * ‖mgradient I f x‖ ^ 2 := fun x ↦ by
      have hgr : mgradient I (f * (φ : M → ℝ)) x =
          f x • mgradient I (φ : M → ℝ) x + φ x • mgradient I f x :=
        congrFun hgrad1 x
      rw [hgr, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (mgradient I (φ : M → ℝ) x)]
      ring
    have hpt2 : ∀ x, ⟪mgradient I (f * (f * (φ : M → ℝ))) x,
          mgradient I (φ : M → ℝ) x⟫_ℝ =
        f x ^ 2 * ‖mgradient I (φ : M → ℝ) x‖ ^ 2 +
          2 * f x * φ x * ⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ := fun x ↦ by
      have heq_f : f * (f * (φ : M → ℝ)) = (fun y ↦ f y ^ 2) * (φ : M → ℝ) :=
        funext fun y ↦ by dsimp only [Pi.mul_apply]; ring
      have hgr : mgradient I ((fun y ↦ f y ^ 2) * (φ : M → ℝ)) x =
          f x ^ 2 • mgradient I (φ : M → ℝ) x + φ x • mgradient I (fun y ↦ f y ^ 2) x :=
        congrFun hgrad2 x
      rw [heq_f, hgr, inner_add_left, real_inner_smul_left, real_inner_smul_left, hgrad_sq x,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    have hi1 : Integrable (fun x ↦ ‖mgradient I (f * (φ : M → ℝ)) x‖ ^ 2)
        (riemannianVolume I M) :=
      (continuous_norm_sq_mgradient (hf.mul (φ.contMDiff.of_le (by simp)))
        ).integrable_of_hasCompactSupport (by
          simpa only [real_inner_self_eq_norm_sq] using
            (φ.hasCompactSupport.mul_left (f := f)).inner_mgradient (I := I)
              (mgradient I (f * (φ : M → ℝ))))
    have hi2 : Integrable (fun x ↦ ⟪mgradient I (f * (f * (φ : M → ℝ))) x,
          mgradient I (φ : M → ℝ) x⟫_ℝ) (riemannianVolume I M) :=
      (continuous_inner_mgradient (hf.mul (hf.mul (φ.contMDiff.of_le (by simp))))
        (φ.contMDiff.of_le (by simp))).integrable_of_hasCompactSupport
        (((φ.hasCompactSupport.mul_left (f := f)).mul_left (f := f)).inner_mgradient (I := I)
          (mgradient I (φ : M → ℝ)))
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [SobolevH10.toLp_ofSmoothCompact_ae_eq φ] with x hx
    rw [hpt1 x, hpt2 x, hx]
    ring

/-- Pairing identity: `⟪toLp (mulCLM f w), chengYangDivOp f w⟫ = -‖gradNormMulLp f w‖²`. -/
theorem inner_toLp_mulCLM_chengYangDivOp (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    {Cf Cg Cl : ℝ} (hCg : 0 ≤ Cg) (hCl : 0 ≤ Cl)
    (hf_b : ∀ x ∈ (Ω : Set M), |f x| ≤ Cf) (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg)
    (hl_b : ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl)
    (w : SobolevH10 I Ω) :
    ⟪SobolevH10.toLp (mulCLM Ω (hf.of_le (by simp)) hf_b hg_b w),
        chengYangDivOp Ω hf hCg hCl hg_b hl_b w⟫_ℝ =
      -‖gradNormMulLp Ω (hf.of_le (by simp)) hCg hg_b w‖ ^ 2 := by
  induction w using SobolevH10.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h φ =>
    have hf1 : ContMDiff I 𝓘(ℝ) 1 f := hf.of_le (by simp)
    have hfmd : MDifferentiable I 𝓘(ℝ) f := hf1.mdifferentiable one_ne_zero
    have hφmd : MDifferentiable I 𝓘(ℝ) (φ : M → ℝ) :=
      (φ.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero
    have hψ_c1 : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ f x * φ x ^ 2) :=
      hf1.mul ((φ.contMDiff.of_le (by simp)).pow 2)
    have hψ_supp : HasCompactSupport (fun x ↦ f x * φ x ^ 2) := by
      have heq : (fun x ↦ f x * φ x ^ 2) = fun x ↦ φ x * (f x * φ x) := funext fun x ↦ by ring
      rw [heq]; exact φ.hasCompactSupport.mul_right
    have hgreen := integral_mul_laplaceBeltrami hψ_c1 hψ_supp hf
    have hgrad_sq : ∀ x, mgradient I (fun y ↦ φ y ^ 2) x =
        (2 * φ x) • mgradient I (φ : M → ℝ) x := fun x ↦
      mgradient_comp_hasDerivAt (I := I) (g := fun t : ℝ ↦ t ^ 2)
        (by simpa [pow_one] using hasDerivAt_pow 2 (φ x)) (hφmd x)
    have hgrad_prod := mgradient_mul hfmd (hφmd.pow 2)
    have hLHS : ⟪SobolevH10.toLp (mulCLM Ω hf1 hf_b hg_b
            (SobolevH10.ofSmoothCompact φ)),
          chengYangDivOp Ω hf hCg hCl hg_b hl_b (SobolevH10.ofSmoothCompact φ)⟫_ℝ =
        ∫ x, 2 * f x * φ x * ⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ +
          (f x * φ x ^ 2) * laplaceBeltrami I f x ∂riemannianVolume I M := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [toLp_mulCLM_ae_eq Ω hf1 hf_b hg_b (SobolevH10.ofSmoothCompact φ),
        SobolevH10.toLp_ofSmoothCompact_ae_eq φ,
        chengYangDivOp_ofSmoothCompact_ae_eq Ω hf hCg hCl hg_b hl_b φ] with x h1 h2 h3
      rw [h1, h2, h3, RCLike.inner_apply, conj_trivial]
      ring
    have hi1 : Integrable (fun x ↦ 2 * f x * φ x *
        ⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ) (riemannianVolume I M) :=
      (((hf1.continuous.const_mul 2).mul φ.continuous).mul
        (continuous_inner_mgradient hf1 (φ.contMDiff.of_le (by simp)))
        ).integrable_of_hasCompactSupport
        ((φ.hasCompactSupport.mul_left (f := fun x ↦ 2 * f x)).mul_right)
    have hi2 : Integrable (fun x ↦ (f x * φ x ^ 2) * laplaceBeltrami I f x)
        (riemannianVolume I M) :=
      ((hf1.continuous.mul (φ.continuous.pow 2)).mul (continuous_laplaceBeltrami hf)
        ).integrable_of_hasCompactSupport hψ_supp.mul_right
    have hi_norm : Integrable (fun x ↦ φ x ^ 2 * ‖mgradient I f x‖ ^ 2)
        (riemannianVolume I M) :=
      ((φ.continuous.pow 2).mul (continuous_norm_sq_mgradient hf1)
        ).integrable_of_hasCompactSupport
        ((HasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2)
          φ.hasCompactSupport (zero_pow two_ne_zero)).mul_right)
    have hgreen' : ∫ x, (f x * φ x ^ 2) * laplaceBeltrami I f x ∂riemannianVolume I M =
        -(∫ x, 2 * f x * φ x * ⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ
            ∂riemannianVolume I M +
          ∫ x, φ x ^ 2 * ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M) := by
      rw [hgreen, ← integral_add hi1 hi_norm]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hgr : mgradient I (fun y ↦ f y * φ y ^ 2) x =
          f x • mgradient I (fun y ↦ φ y ^ 2) x + φ x ^ 2 • mgradient I f x := by
        rw [show (fun y ↦ f y * φ y ^ 2) = f * ((φ : M → ℝ) ^ 2) from funext fun y ↦ rfl]
        exact congrFun hgrad_prod x
      rw [hgr, hgrad_sq x, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_comm (mgradient I (φ : M → ℝ) x)]
      ring
    rw [hLHS, integral_add hi1 hi2, hgreen', norm_sq_gradNormMulLp_eq]
    have hRHS : ∫ x, SobolevH10.toLp (SobolevH10.ofSmoothCompact φ) x ^ 2 *
          ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M =
        ∫ x, φ x ^ 2 * ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M := by
      refine integral_congr_ae ?_
      filter_upwards [SobolevH10.toLp_ofSmoothCompact_ae_eq φ] with x hx
      rw [hx]
    rw [hRHS]
    ring

/-- Diagonal gradient-dot pairing:
`⟪toLp w, gradDotLp f w⟫ = -(1/2) ⟪toLp w, laplaceMulLp f w⟫`. -/
theorem inner_toLp_gradDotLp (Ω : Opens M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    {Cg Cl : ℝ} (hCg : 0 ≤ Cg) (hCl : 0 ≤ Cl)
    (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg)
    (hl_b : ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl)
    (w : SobolevH10 I Ω) :
    ⟪SobolevH10.toLp w, gradDotLp Ω (hf.of_le (by simp)) hCg hg_b w⟫_ℝ =
      -(1 / 2 : ℝ) * ⟪SobolevH10.toLp w, laplaceMulLp Ω hf hCl hl_b w⟫_ℝ := by
  have h0 := inner_toLp_chengYangDivOp_self Ω hf hCg hCl hg_b hl_b w
  rw [chengYangDivOp_def, inner_add_right, real_inner_smul_right] at h0
  linarith

/-- Quadratic divergence norm identity when `Δf = c` is constant on `Ω`:
`‖2 ⟪∇f, ∇w⟫ + c w‖² = 4 ‖⟪∇f, ∇w⟫‖² - c² ‖toLp w‖²`. -/
theorem norm_sq_chengYangDivOp_const_laplace (Ω : Opens M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) {Cg Cl : ℝ} (hCg : 0 ≤ Cg) (hCl : 0 ≤ Cl)
    (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg)
    (hl_b : ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl)
    {c : ℝ} (hconst : ∀ x ∈ (Ω : Set M), laplaceBeltrami I f x = c) (w : SobolevH10 I Ω) :
    ‖chengYangDivOp Ω hf hCg hCl hg_b hl_b w‖ ^ 2 =
      4 * ‖gradDotLp Ω (hf.of_le (by simp)) hCg hg_b w‖ ^ 2 -
        c ^ 2 * ‖SobolevH10.toLp w‖ ^ 2 := by
  have hL : laplaceMulLp Ω hf hCl hl_b w = c • SobolevH10.toLp w := by
    apply Lp.ext
    filter_upwards [laplaceMulLp_ae_eq Ω hf hCl hl_b w,
      Lp.coeFn_smul c (SobolevH10.toLp w), toLp_ae_eq_zero_of_notMem w] with x h1 h2 hzero
    rw [h1, h2, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ (Ω : Set M)
    · rw [hconst x hx]
    · rw [hzero hx, mul_zero, mul_zero]
  have hdot := inner_toLp_gradDotLp Ω hf hCg hCl hg_b hl_b w
  rw [hL, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm] at hdot
  rw [chengYangDivOp_def, hL, norm_add_sq_real, norm_smul,
    norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, show |(2 : ℝ)| = 2 by norm_num, mul_pow,
    mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right]
  rw [hdot]
  ring

/-- Quadratic divergence norm identity for bounded `⟪∇f, ∇(Δf)⟫`:
`‖2 ⟪∇f, ∇w⟫ + w Δf‖² = 4 ‖⟪∇f, ∇w⟫‖² - 2 ∫ w² ⟪∇f, ∇(Δf)⟫ - ‖w Δf‖²`. -/
theorem norm_sq_chengYangDivOp_of_bounded_grad_laplace (Ω : Opens M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hΔf : ContMDiff I 𝓘(ℝ) 1 (laplaceBeltrami I f))
    {Cg Cl Cgl : ℝ} (hCg : 0 ≤ Cg) (hCl : 0 ≤ Cl) (hCgl : 0 ≤ Cgl)
    (hg_b : ∀ x ∈ (Ω : Set M), ‖mgradient I f x‖ ≤ Cg)
    (hl_b : ∀ x ∈ (Ω : Set M), |laplaceBeltrami I f x| ≤ Cl)
    (hgl_b : ∀ x ∈ (Ω : Set M),
      |⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫_ℝ| ≤ Cgl)
    (w : SobolevH10 I Ω) :
    ‖chengYangDivOp Ω hf hCg hCl hg_b hl_b w‖ ^ 2 =
      4 * ‖gradDotLp Ω (hf.of_le (by simp)) hCg hg_b w‖ ^ 2 -
        2 * ∫ x, SobolevH10.toLp w x ^ 2 *
            ⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫_ℝ ∂riemannianVolume I M -
        ‖laplaceMulLp Ω hf hCl hl_b w‖ ^ 2 := by
  have hcont_gl : Continuous (fun x ↦
      ⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫_ℝ) :=
    continuous_inner_mgradient (hf.of_le (by simp)) hΔf
  have hcont_int := continuous_integral_toLp_sq_mul (E := E) (I := I) Ω hcont_gl hCgl hgl_b
  induction w using SobolevH10.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (((by fun_prop : Continuous fun x : SobolevH10 I Ω ↦
      4 * ‖gradDotLp Ω (hf.of_le (by simp)) hCg hg_b x‖ ^ 2).sub
      (continuous_const.mul hcont_int)).sub (by fun_prop))
  | h φ =>
    have hf1 : ContMDiff I 𝓘(ℝ) 1 f := hf.of_le (by simp)
    have hfmd : MDifferentiable I 𝓘(ℝ) f := hf1.mdifferentiable one_ne_zero
    have hΔmd : MDifferentiable I 𝓘(ℝ) (laplaceBeltrami I f) := hΔf.mdifferentiable one_ne_zero
    have hφmd : MDifferentiable I 𝓘(ℝ) (φ : M → ℝ) :=
      (φ.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero
    have hψ_c1 : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ φ x ^ 2 * laplaceBeltrami I f x) :=
      ((φ.contMDiff.of_le (by simp)).pow 2).mul hΔf
    have hψ_supp : HasCompactSupport (fun x ↦ φ x ^ 2 * laplaceBeltrami I f x) :=
      (HasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2)
        φ.hasCompactSupport (zero_pow two_ne_zero)).mul_right
    have hgreen := integral_mul_laplaceBeltrami hψ_c1 hψ_supp hf
    have hgrad_sq : ∀ x, mgradient I (fun y ↦ φ y ^ 2) x =
        (2 * φ x) • mgradient I (φ : M → ℝ) x := fun x ↦
      mgradient_comp_hasDerivAt (I := I) (g := fun t : ℝ ↦ t ^ 2)
        (by simpa [pow_one] using hasDerivAt_pow 2 (φ x)) (hφmd x)
    have hgrad_prod := mgradient_mul (hφmd.pow 2) hΔmd
    have hD_sq : ‖laplaceMulLp Ω hf hCl hl_b (SobolevH10.ofSmoothCompact φ)‖ ^ 2 =
        ∫ x, (φ x ^ 2 * laplaceBeltrami I f x) * laplaceBeltrami I f x
          ∂riemannianVolume I M := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [laplaceMulLp_ofSmoothCompact_ae_eq Ω hf hCl hl_b φ] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
      ring
    have hGD : ⟪gradDotLp Ω hf1 hCg hg_b (SobolevH10.ofSmoothCompact φ),
          laplaceMulLp Ω hf hCl hl_b (SobolevH10.ofSmoothCompact φ)⟫_ℝ =
        ∫ x, ⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ * (φ x * laplaceBeltrami I f x)
          ∂riemannianVolume I M := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [gradDotLp_ofSmoothCompact_ae_eq Ω hf1 hCg hg_b φ,
        laplaceMulLp_ofSmoothCompact_ae_eq Ω hf hCl hl_b φ] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial]
      ring
    have hGL : ∫ x, SobolevH10.toLp (SobolevH10.ofSmoothCompact φ) x ^ 2 *
          ⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫_ℝ ∂riemannianVolume I M =
        ∫ x, φ x ^ 2 * ⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫_ℝ
          ∂riemannianVolume I M := by
      refine integral_congr_ae ?_
      filter_upwards [SobolevH10.toLp_ofSmoothCompact_ae_eq φ] with x hx
      rw [hx]
    have hi1 : Integrable (fun x ↦ φ x ^ 2 *
        ⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫_ℝ) (riemannianVolume I M) :=
      ((φ.continuous.pow 2).mul hcont_gl).integrable_of_hasCompactSupport
        ((HasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2)
          φ.hasCompactSupport (zero_pow two_ne_zero)).mul_right)
    have hi2 : Integrable (fun x ↦ 2 * ⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ *
        (φ x * laplaceBeltrami I f x)) (riemannianVolume I M) :=
      (((continuous_const.mul (continuous_inner_mgradient hf1 (φ.contMDiff.of_le (by simp)))).mul
        (φ.continuous.mul (continuous_laplaceBeltrami hf)))).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.mul_right.mul_left)
    have hgreen' : ∫ x, (φ x ^ 2 * laplaceBeltrami I f x) * laplaceBeltrami I f x
          ∂riemannianVolume I M =
        -(∫ x, φ x ^ 2 * ⟪mgradient I f x, mgradient I (laplaceBeltrami I f) x⟫_ℝ
            ∂riemannianVolume I M +
          ∫ x, 2 * ⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ *
            (φ x * laplaceBeltrami I f x) ∂riemannianVolume I M) := by
      rw [hgreen, ← integral_add hi1 hi2]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hgr : mgradient I (fun y ↦ φ y ^ 2 * laplaceBeltrami I f y) x =
          φ x ^ 2 • mgradient I (laplaceBeltrami I f) x +
            laplaceBeltrami I f x • mgradient I (fun y ↦ φ y ^ 2) x := by
        rw [show (fun y ↦ φ y ^ 2 * laplaceBeltrami I f y) =
          (fun y ↦ φ y ^ 2) * laplaceBeltrami I f from funext fun y ↦ rfl]
        exact congrFun hgrad_prod x
      rw [hgr, hgrad_sq x, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_comm (mgradient I (laplaceBeltrami I f) x),
        real_inner_comm (mgradient I (φ : M → ℝ) x)]
      ring
    have h2mul : ∫ x, 2 * ⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ *
          (φ x * laplaceBeltrami I f x) ∂riemannianVolume I M =
        2 * ∫ x, ⟪mgradient I f x, mgradient I (φ : M → ℝ) x⟫_ℝ *
          (φ x * laplaceBeltrami I f x) ∂riemannianVolume I M := by
      simp_rw [mul_assoc, integral_const_mul]
    rw [chengYangDivOp_def, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      show |(2 : ℝ)| = 2 by norm_num, mul_pow, real_inner_smul_left, hD_sq, hGD, hGL]
    rw [h2mul] at hgreen'
    linarith

end WeakIBP

end Papers.arxiv_2604_20343

end
