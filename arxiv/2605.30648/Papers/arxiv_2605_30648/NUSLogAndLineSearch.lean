module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharan Vaswani, Yifan Sun, Reza Babanezhad,
   "Convergence of Steepest Descent and Adam under Non-Uniform Smoothness", arXiv:2605.30648
   (v1), https://arxiv.org/abs/2605.30648. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30648.NUSProperties
public import Papers.arxiv_2605_30648.ModelsAndAlgorithms
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient

/-!
# Log-Gradient Smoothness, Clarke Chain Rules, Multiplicative Gradient Bounds, and Line Search

Formalizes the remaining structural properties of `(H₀, H₁)` non-uniformly smooth functions in
`Appendix/Properties.tex:179-359` and the steepest-descent Armijo line-search lower bound in
`Appendix/LS.tex:1-31` of `arXiv:2605.30648v1`:

1. **Log-gradient smoothness** (`nus_log_smoothness`, `nus_log_smoothness_gen`).
2. **Clarke subdifferential chain rules and Item 2 equality erratum**
   (`clarke_chain_rule_item1`, `clarkeGradSubdiff_chain_rule_item1`,
   `clarke_chain_rule_item2_subset`, `clarkeGradSubdiff_chain_rule_item2_subset`,
   `clarke_chain_rule_item2_equality_counterexample`).
3. **Multiplicative gradient Lipschitzness** (`nus_grad_multi_lip_part1`,
   `nus_grad_multi_lip_part1_div`, `nus_grad_multi_lip_part2`).
4. **Steepest-descent Armijo line-search lower bound and unscaled Armijo erratum**
   (`armijo_unscaled_counterexample`, `armijo_sd_step_lower_bound`).
-/

public section

namespace Papers.arxiv_2605_30648

open scoped ENNReal NNReal RealInnerProductSpace BigOperators Topology
open Set Filter

/-! ### 1. Log-Gradient Smoothness (`lemma:log-smoothness`, `lemma:log-smoothness-gen`) -/

section LogSmoothness

variable {ι : Type*} [Fintype ι]

private lemma gradient_add_const_eq_log (f : EuclideanSpace ℝ ι → ℝ) (c : ℝ)
    (θ : EuclideanSpace ℝ ι) : gradient (fun x ↦ f x + c) θ = gradient f θ :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).injective <| by
    rw [toDual_gradient, toDual_gradient, fderiv_add_const]

private lemma hessianCLM_add_const_eq_log (f : EuclideanSpace ℝ ι → ℝ) (c : ℝ)
    (θ : EuclideanSpace ℝ ι) : hessianCLM (fun x ↦ f x + c) θ = hessianCLM f θ := by
  rw [hessianCLM_def, hessianCLM_def,
    show gradient (fun x ↦ f x + c) = gradient f from funext (gradient_add_const_eq_log f c)]

private lemma hasDerivAt_inner_gradient_log {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (θ u v : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪v, gradient f (θ + s • u)⟫) ⟪v, hessianCLM f (θ + t • u) u⟫ t := by
  have hgrad_c1 : ContDiff ℝ 1 (gradient f) := hf.gradient_right (by decide)
  have hdgrad : HasFDerivAt (gradient f) (hessianCLM f (θ + t • u)) (θ + t • u) := by
    rw [hessianCLM_def]; exact (hgrad_c1.differentiable one_ne_zero (θ + t • u)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ θ + s • u) u t := by
    simpa using ((hasDerivAt_id' t).smul_const u).const_add θ
  exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t
    (by simpa [Function.comp_def] using hdgrad.comp_hasDerivAt t hline)

private lemma inner_hessianCLM_le_log {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (f : EuclideanSpace ℝ ι → ℝ) (θ u v : EuclideanSpace ℝ ι) :
    ⟪u, hessianCLM f θ v⟫ ≤ hessianOpNorm p q f θ * lpNorm p u * lpNorm p v := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  calc ⟪u, hessianCLM f θ v⟫
      ≤ lpNorm p u * lpNorm q (hessianCLM f θ v) :=
        inner_le_lpNorm_mul_lpNorm hpq u (hessianCLM f θ v)
    _ ≤ lpNorm p u * (clmLpOpNorm p q (hessianCLM f θ) * lpNorm p v) :=
        mul_le_mul_of_nonneg_left (lpNorm_apply_le_clmLpOpNorm hp1 hq1 (hessianCLM f θ) v)
          (lpNorm_nonneg hp1 u)
    _ = hessianOpNorm p q f θ * lpNorm p u * lpNorm p v := by rw [hessianOpNorm_def]; ring

private lemma continuous_hessianCLM_log {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (hessianCLM f) := by
  have hgrad_c1 : ContDiff ℝ 1 (gradient f) := hf.gradient_right (by decide)
  rw [show hessianCLM f = fderiv ℝ (gradient f) from funext (hessianCLM_def f)]
  exact (hgrad_c1.fderiv_right (m := 0) (by decide)).continuous

/-- Log-gradient smoothness under `(0, H₁)` non-uniform smoothness (`\label{lemma:log-smoothness}`):
for strictly positive `f`, `‖∇ f(y) / f(y) - ∇ f(x) / f(x)‖_q ≤ 2 H₁ ‖y - x‖_p`. -/
theorem nus_log_smoothness {p q : ℝ≥0∞} {H₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q 0 H₁ f) (hf_pos : ∀ θ, 0 < f θ)
    (x y : EuclideanSpace ℝ ι) :
    lpNorm q ((f y)⁻¹ • gradient f y - (f x)⁻¹ • gradient f x) ≤ 2 * H₁ * lpNorm p (y - x) := by
  obtain ⟨hpq, _, hH₁, hhess⟩ := isNUS_iff.mp hnus
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  refine lpNorm_le_of_forall_inner_le hpq fun u hu ↦ ?_
  let γ : ℝ → EuclideanSpace ℝ ι := fun t ↦ x + t • (y - x)
  let ψ : ℝ → ℝ := fun t ↦ (f (γ t))⁻¹ * ⟪u, gradient f (γ t)⟫
  let ψ' : ℝ → ℝ := fun t ↦
    (f (γ t))⁻¹ * ⟪u, hessianCLM f (γ t) (y - x)⟫ -
      (f (γ t)) ^ (-2 : ℤ) * ⟪u, gradient f (γ t)⟫ * ⟪gradient f (γ t), y - x⟫
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
    have hf_t : HasDerivAt (fun s : ℝ ↦ f (γ s)) ⟪gradient f (γ t), y - x⟫ t := by
      rw [inner_gradient_left]
      exact (hf.contDiff.differentiable (by decide) (γ t)).hasFDerivAt.comp_hasDerivAt t hline
    convert (hf_t.inv (hf_pos (γ t)).ne').mul
      (hasDerivAt_inner_gradient_log hf.contDiff x (y - x) u t) using 1
    dsimp [ψ', γ]
    have hf_ne : f (x + t • (y - x)) ≠ 0 := (hf_pos (γ t)).ne'
    rw [zpow_neg, zpow_two]; field_simp [hf_ne]; ring
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hf_cont : Continuous (fun t : ℝ ↦ f (γ t)) := hf.contDiff.continuous.comp hγ_cont
  have hgrad_c1 : ContDiff ℝ 1 (gradient f) := hf.contDiff.gradient_right (by decide)
  have hgrad_cont : Continuous (fun t : ℝ ↦ gradient f (γ t)) := hgrad_c1.continuous.comp hγ_cont
  have hψ'_cont : Continuous ψ' :=
    ((hf_cont.inv₀ fun t ↦ (hf_pos (γ t)).ne').mul ((innerSL ℝ u).continuous.comp
      (((continuous_hessianCLM_log hf.contDiff).comp hγ_cont).clm_apply continuous_const))).sub
      (((hf_cont.zpow₀ (-2) fun t ↦ .inl (hf_pos (γ t)).ne').mul
        (continuous_const.inner hgrad_cont)).mul (hgrad_cont.inner continuous_const))
  have hftc : ∫ t in (0 : ℝ)..1, ψ' t =
      ⟪u, (f y)⁻¹ • gradient f y - (f x)⁻¹ • gradient f x⟫ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hψ_deriv t)
      (hψ'_cont.intervalIntegrable 0 1)]
    simp [ψ, γ, inner_sub_right, inner_smul_right]
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ψ' t ≤ 2 * H₁ * lpNorm p (y - x) := fun t _ ↦ by
    have hfθ := hf_pos (γ t)
    have hdx : 0 ≤ lpNorm p (y - x) := lpNorm_nonneg hp1 (y - x)
    have h1 : ⟪u, hessianCLM f (γ t) (y - x)⟫ ≤ H₁ * f (γ t) * lpNorm p (y - x) := by
      calc ⟪u, hessianCLM f (γ t) (y - x)⟫
          ≤ hessianOpNorm p q f (γ t) * lpNorm p u * lpNorm p (y - x) :=
            inner_hessianCLM_le_log hpq f (γ t) u (y - x)
        _ ≤ hessianOpNorm p q f (γ t) * lpNorm p (y - x) := mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (hessianOpNorm_nonneg hp1 hq1 f (γ t)) hu) hdx
        _ ≤ (0 + H₁ * f (γ t)) * lpNorm p (y - x) := mul_le_mul_of_nonneg_right (hhess (γ t)) hdx
        _ = H₁ * f (γ t) * lpNorm p (y - x) := by ring
    have hterm1 : (f (γ t))⁻¹ * ⟪u, hessianCLM f (γ t) (y - x)⟫ ≤ H₁ * lpNorm p (y - x) :=
      (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hfθ.le)).trans_eq (by field_simp [hfθ.ne'])
    have hgrad_bd := nus_grad_norm_le_of_zero hf hnus (γ t)
    have h_abs_u : |⟪u, gradient f (γ t)⟫| ≤ Real.sqrt H₁ * f (γ t) :=
      (abs_inner_le_lpNorm_mul_lpNorm hpq u _).trans
        (by simpa using mul_le_mul hu hgrad_bd (lpNorm_nonneg hq1 _) zero_le_one)
    have h_abs_dx : |⟪gradient f (γ t), y - x⟫| ≤ Real.sqrt H₁ * f (γ t) * lpNorm p (y - x) := by
      rw [real_inner_comm]
      exact (abs_inner_le_lpNorm_mul_lpNorm hpq (y - x) _).trans
        ((mul_le_mul_of_nonneg_left hgrad_bd hdx).trans_eq (by ring))
    have hprod : |⟪u, gradient f (γ t)⟫ * ⟪gradient f (γ t), y - x⟫| ≤
        H₁ * (f (γ t)) ^ 2 * lpNorm p (y - x) := by
      rw [abs_mul]
      calc |⟪u, gradient f (γ t)⟫| * |⟪gradient f (γ t), y - x⟫|
          ≤ (Real.sqrt H₁ * f (γ t)) * (Real.sqrt H₁ * f (γ t) * lpNorm p (y - x)) :=
            mul_le_mul h_abs_u h_abs_dx (abs_nonneg _) (by positivity)
        _ = (Real.sqrt H₁) ^ 2 * (f (γ t)) ^ 2 * lpNorm p (y - x) := by ring
        _ = H₁ * (f (γ t)) ^ 2 * lpNorm p (y - x) := by rw [Real.sq_sqrt hH₁]
    have hterm2 : -((f (γ t)) ^ (-2 : ℤ) * ⟪u, gradient f (γ t)⟫ * ⟪gradient f (γ t), y - x⟫) ≤
        H₁ * lpNorm p (y - x) := by
      have h_le := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hprod) (zpow_nonneg hfθ.le (-2))
      have h_eq : (f (γ t)) ^ (-2 : ℤ) * (H₁ * (f (γ t)) ^ 2 * lpNorm p (y - x)) =
          H₁ * lpNorm p (y - x) := by rw [zpow_neg, zpow_two]; field_simp [hfθ.ne']
      linarith
    dsimp [ψ']; linarith
  rw [← hftc]
  exact (intervalIntegral.integral_mono_on zero_le_one (hψ'_cont.intervalIntegrable 0 1)
    intervalIntegrable_const hpt).trans_eq (by simp)

/-- Unrestricted shifted log-gradient smoothness under `(H₀, H₁)` non-uniform smoothness
(`H₁ > 0`, `\label{lemma:log-smoothness-gen}`). -/
theorem nus_log_smoothness_gen {p q : ℝ≥0∞} {H₀ H₁ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f) (hH₁ : 0 < H₁)
    (hshift_pos : ∀ θ, 0 < f θ + H₀ / H₁) (x y : EuclideanSpace ℝ ι) :
    lpNorm q ((f y + H₀ / H₁)⁻¹ • gradient f y - (f x + H₀ / H₁)⁻¹ • gradient f x) ≤
      2 * H₁ * lpNorm p (y - x) := by
  obtain ⟨hpq, _, _, hhess⟩ := isNUS_iff.mp hnus
  let f_shift : EuclideanSpace ℝ ι → ℝ := fun θ ↦ f θ + H₀ / H₁
  have hf_shift : IsNonnegC2 f_shift :=
    isNonnegC2_iff.mpr ⟨hf.contDiff.add contDiff_const, fun θ ↦ (hshift_pos θ).le⟩
  have hnus_shift : IsNUS p q 0 H₁ f_shift := isNUS_iff.mpr ⟨hpq, le_rfl, hH₁.le, fun θ ↦ by
    rw [hessianOpNorm_def, hessianCLM_add_const_eq_log, ← hessianOpNorm_def]
    calc hessianOpNorm p q f θ ≤ H₀ + H₁ * f θ := hhess θ
      _ = 0 + H₁ * (f θ + H₀ / H₁) := by
          rw [zero_add, mul_add, mul_div_cancel₀ H₀ hH₁.ne']; ring⟩
  simpa [f_shift, gradient_add_const_eq_log] using
    nus_log_smoothness hf_shift hnus_shift hshift_pos x y

end LogSmoothness

/-! ### 2. Clarke Subdifferential Chain Rules & Erratum (`lem:clarkesubdiffchainrule`) -/

section ClarkeChainRule

/-- Scalar-outer Clarke chain rule (`lem:clarkesubdiffchainrule`, Item 1): for `C¹` `f : ℝ → ℝ`
and locally Lipschitz `g : EuclideanSpace ℝ ι → ℝ`,
`∂_C (f ∘ g)(x) = {f'(g x) • v | v ∈ ∂_C g(x)}`. -/
theorem clarke_chain_rule_item1 {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    {g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 1 f (g x)) (hg : VariationalAnalysis.IsLocallyLipschitzAt g x) :
    VariationalAnalysis.clarkeSubdiff (f ∘ g) x =
      (fun v : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦ deriv f (g x) • v) ''
        VariationalAnalysis.clarkeSubdiff g x := by
  obtain ⟨K, hK⟩ := hg
  have hcoe : VariationalAnalysis.IsLocallyLipschitzWithAt ((K.toNNReal : ℝ≥0) : ℝ) g x := by
    rwa [Real.coe_toNNReal K hK.nonneg]
  obtain ⟨U, hU, hlip⟩ :=
    VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mp hcoe
  rw [VariationalAnalysis.clarkeSubdiff_comp_eq_of_hasStrictFDerivAt hU hlip
      (hf.hasStrictFDerivAt_fderiv one_ne_zero),
    VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff ⟨K, hK⟩]
  ext ξ; simp only [Set.mem_image]
  constructor
  · rintro ⟨M, hM, rfl⟩; exact ⟨M, hM, by ext w; simp [ContinuousLinearMap.comp_apply, mul_comm]⟩
  · rintro ⟨M, hM, rfl⟩; exact ⟨M, hM, by ext w; simp [ContinuousLinearMap.comp_apply, mul_comm]⟩

/-- Hilbert-gradient form of `clarke_chain_rule_item1` (`lem:clarkesubdiffchainrule`, Item 1). -/
theorem clarkeGradSubdiff_chain_rule_item1 {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    {g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 1 f (g x)) (hg : VariationalAnalysis.IsLocallyLipschitzAt g x) :
    VariationalAnalysis.clarkeGradSubdiff (f ∘ g) x =
      (fun v : EuclideanSpace ℝ ι ↦ deriv f (g x) • v) ''
        VariationalAnalysis.clarkeGradSubdiff g x := by
  ext w
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff, clarke_chain_rule_item1 hf hg]
  simp only [Set.mem_image, VariationalAnalysis.mem_clarkeGradSubdiff_iff]
  constructor
  · rintro ⟨ξ, hξ, hEq⟩
    let v : EuclideanSpace ℝ ι := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm ξ
    have hv_eq : innerSL ℝ v = ξ := by
      ext z; change ⟪v, z⟫ = ξ z
      rw [← InnerProductSpace.toDual_apply_apply (x := v) (y := z)]; simp [v]
    refine ⟨v, by rwa [hv_eq], ext_inner_right ℝ fun z ↦ ?_⟩
    have h1z := DFunLike.congr_fun hEq z; rw [← hv_eq] at h1z
    simpa [innerSL_apply_apply, inner_smul_right, real_inner_comm] using h1z
  · rintro ⟨v, hv, rfl⟩; exact ⟨innerSL ℝ v, hv, by ext z; simp [innerSL_apply_apply]⟩

/-- Sharp `⊆` repair of `lem:clarkesubdiffchainrule`, Item 2 (`Appendix/Properties.tex:317-322`):
for locally Lipschitz `f` and `C¹` `g`, `∂_C (f ∘ g)(x) ⊆ {v ∘ J_g(x) | v ∈ ∂_C f(g x)}`. -/
theorem clarke_chain_rule_item2_subset {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : EuclideanSpace ℝ κ → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    {x : EuclideanSpace ℝ ι}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f (g x)) (hg : ContDiffAt ℝ 1 g x) :
    VariationalAnalysis.clarkeSubdiff (f ∘ g) x ⊆
      (fun v : EuclideanSpace ℝ κ →L[ℝ] ℝ ↦ v.comp (fderiv ℝ g x)) ''
        VariationalAnalysis.clarkeSubdiff f (g x) := by
  obtain ⟨K, U, hU, hlip⟩ := (hg.hasStrictFDerivAt_fderiv one_ne_zero).exists_lipschitzOnWith
  have hsub := VariationalAnalysis.clarkeSubdiff_comp_subset hU hlip hf
  let Lcomp : (EuclideanSpace ℝ κ →L[ℝ] ℝ) →ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) ℝ).flip
      (fderiv ℝ g x)
  rw [show {ξ : EuclideanSpace ℝ ι →L[ℝ] ℝ |
      ∃ v ∈ VariationalAnalysis.clarkeSubdiff f (g x),
      ∃ M ∈ VariationalAnalysis.clarkeJacobian g x, ξ = v.comp M} =
      Lcomp '' VariationalAnalysis.clarkeSubdiff f (g x) by
    ext ξ; rw [hg.clarkeJacobian_eq_singleton]; simp [Lcomp, eq_comm]] at hsub
  exact hsub.trans_eq
    ((VariationalAnalysis.convex_clarkeSubdiff f (g x)).linear_image Lcomp).convexHull_eq

/-- Column-gradient form of `clarke_chain_rule_item2_subset`. -/
theorem clarkeGradSubdiff_chain_rule_item2_subset {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : EuclideanSpace ℝ κ → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    {x : EuclideanSpace ℝ ι}
    (hf : VariationalAnalysis.IsLocallyLipschitzAt f (g x)) (hg : ContDiffAt ℝ 1 g x) :
    VariationalAnalysis.clarkeGradSubdiff (f ∘ g) x ⊆
      (fun y : EuclideanSpace ℝ κ ↦ (fderiv ℝ g x).adjoint y) ''
        VariationalAnalysis.clarkeGradSubdiff f (g x) := by
  intro w hw; rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff] at hw
  obtain ⟨v, hv, hv_eq⟩ := clarke_chain_rule_item2_subset hf hg hw
  let y : EuclideanSpace ℝ κ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)).symm v
  have hy_eq : innerSL ℝ y = v := by
    ext z; change ⟪y, z⟫ = v z
    rw [← InnerProductSpace.toDual_apply_apply (x := y) (y := z)]; simp [y]
  refine ⟨y, by rwa [VariationalAnalysis.mem_clarkeGradSubdiff_iff, hy_eq],
    ext_inner_right ℝ fun z ↦ ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h1 := DFunLike.congr_fun hv_eq z; rw [← hy_eq] at h1
  simpa [innerSL_apply_apply, ContinuousLinearMap.comp_apply] using h1

/-- Erratum counterexample refuting equality in `lem:clarkesubdiffchainrule`, Item 2
(`Appendix/Properties.tex:317-322`): for `f(u₀, u₁) = min |u₀| |u₁|` (globally `1`-Lipschitz) and
`g(x) = (x, 0)` (`C^∞`), `f ∘ g = 0` so `∂_C(f ∘ g)(0) = {0}`, whereas `u ↦ u₀` belongs to
`∂_C f(0)` and pulls back to `x ↦ x ≠ 0`. -/
theorem clarke_chain_rule_item2_equality_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ min |u.ofLp 0| |u.ofLp 1|
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x.ofLp 0, 0]
    LipschitzWith 1 f ∧ ContDiff ℝ ⊤ g ∧
      (fun v : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ v.comp (fderiv ℝ g 0)) ''
        VariationalAnalysis.clarkeSubdiff f (g 0) ≠
          VariationalAnalysis.clarkeSubdiff (f ∘ g) 0 := by
  intro f g
  have hcoord : ∀ (a b : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      |a.ofLp i| - |b.ofLp i| ≤ ‖a - b‖ := fun a b i ↦
    (abs_sub_abs_le_abs_sub _ _).trans <| by
      simpa [lpNorm_two] using abs_coord_le_lpNorm (by norm_num : (1 : ℝ≥0∞) ≤ 2) (a - b) i
  have hf_lip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have h0 := hcoord u v 0; have h1 := hcoord u v 1
    have h0' : |v.ofLp 0| - |u.ofLp 0| ≤ ‖u - v‖ := by rw [norm_sub_rev]; exact hcoord v u 0
    have h1' : |v.ofLp 1| - |u.ofLp 1| ≤ ‖u - v‖ := by rw [norm_sub_rev]; exact hcoord v u 1
    refine abs_le.mpr ⟨?_, ?_⟩ <;> simp only [f] <;>
      rcases min_cases |u.ofLp 0| |u.ofLp 1| with ⟨hu, _⟩ | ⟨hu, _⟩ <;>
      rcases min_cases |v.ofLp 0| |v.ofLp 1| with ⟨hv, _⟩ | ⟨hv, _⟩ <;> linarith
  let Lg : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := g
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [g]
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [g] }
  have hsub_zero : VariationalAnalysis.clarkeSubdiff (f ∘ g) 0 = {0} := by
    rw [show f ∘ g = 0 from funext fun x ↦ by simp [f, g]]
    exact VariationalAnalysis.clarkeSubdiff_zero 0
  let v₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hv₀_mem : v₀ ∈ VariationalAnalysis.clarkeSubdiff f (g 0) := by
    rw [show g 0 = 0 from by ext i; fin_cases i <;> simp [g]]
    let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      WithLp.toLp 2 ![((k : ℝ) + 1)⁻¹, 2 * ((k : ℝ) + 1)⁻¹]
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hu_tend : Tendsto u atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) :=
      ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).tendsto 0).comp <|
        tendsto_pi_nhds.mpr fun i ↦ by fin_cases i <;> [exact h0; simpa using h0.const_mul 2]
    have hev (k : ℕ) : f =ᶠ[𝓝 (u k)] v₀ := by
      let S : Set (EuclideanSpace ℝ (Fin 2)) := {w | 0 < w.ofLp 0 ∧ w.ofLp 0 < w.ofLp 1}
      have hS_open : IsOpen S :=
        (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).inter
          (isOpen_lt (EuclideanSpace.proj 0).continuous (EuclideanSpace.proj 1).continuous)
      have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      filter_upwards [hS_open.mem_nhds ⟨by simpa [u] using hk, by dsimp [u]; linarith⟩] with w hw
      simp [f, v₀, abs_of_pos hw.1, abs_of_pos (hw.1.trans hw.2), min_eq_left hw.2.le]
    exact VariationalAnalysis.bouligandJacobian_subset_clarkeSubdiff f 0
      ⟨u, hu_tend, fun k ↦ v₀.differentiableAt.congr_of_eventuallyEq (hev k),
        tendsto_const_nhds.congr fun k ↦ by rw [(hev k).fderiv_eq, ContinuousLinearMap.fderiv]⟩
  refine ⟨hf_lip, Lg.contDiff, fun heq ↦ ?_⟩
  have hmem : v₀.comp (fderiv ℝ g 0) ∈ VariationalAnalysis.clarkeSubdiff (f ∘ g) 0 := by
    rw [← heq]; exact ⟨v₀, hv₀_mem, rfl⟩
  rw [hsub_zero, Set.mem_singleton_iff] at hmem
  have h1 : v₀.comp (fderiv ℝ g 0) (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
    rw [show fderiv ℝ g 0 = Lg from Lg.fderiv, ContinuousLinearMap.comp_apply]
    change (g (EuclideanSpace.single 0 (1 : ℝ))).ofLp 0 = 1; simp [g]
  have h0 : v₀.comp (fderiv ℝ g 0) (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by rw [hmem]; simp
  linarith

end ClarkeChainRule

/-! ### 3. Multiplicative Gradient Lipschitzness (`lemma:grad-multi-lip-gen`) -/

section GradMultiLip

variable {ι : Type*} [Fintype ι]

/-- Local multiplicative gradient Lipschitzness (`lemma:grad-multi-lip-gen`, Part 1,
`Appendix/Properties.tex:221-225`): if `√H₁ ‖y - x‖_p ≤ 1` and `c > 0`,
`‖∇ f(y)‖_q + c ≤ (‖∇ f(x)‖_q + c) exp((H₀ + H₁ f(x)) e ‖y - x‖_p / c)`. -/
theorem nus_grad_multi_lip_part1 {p q : ℝ≥0∞} {H₀ H₁ c : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f) (hc : 0 < c)
    {x y : EuclideanSpace ℝ ι} (hxy : Real.sqrt H₁ * lpNorm p (y - x) ≤ 1) :
    lpNorm q (gradient f y) + c ≤
      (lpNorm q (gradient f x) + c) *
        Real.exp ((H₀ + H₁ * f x) * Real.exp 1 * lpNorm p (y - x) / c) := by
  obtain ⟨hpq, hH₀, hH₁, _⟩ := isNUS_iff.mp hnus
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  have hgx_pos : 0 < lpNorm q (gradient f x) + c :=
    add_pos_of_nonneg_of_pos (lpNorm_nonneg hq1 _) hc
  let M : ℝ := (H₀ + H₁ * f x) * Real.exp 1 * lpNorm p (y - x)
  have hdiff : lpNorm q (gradient f y) - lpNorm q (gradient f x) ≤ M :=
    (le_abs_self _).trans ((abs_lpNorm_sub_lpNorm_le hq1 _ _).trans (nus_grad_lip_gen hf hnus hxy))
  have hdiv : (lpNorm q (gradient f y) + c) / (lpNorm q (gradient f x) + c) ≤ 1 + M / c := by
    rw [div_le_iff₀ hgx_pos]
    have h1 : (1 + M / c) * (lpNorm q (gradient f x) + c) = (lpNorm q (gradient f x) + c) +
        (lpNorm q (gradient f x) / c + 1) * M := by field_simp [hc.ne']
    have hfac : 1 ≤ lpNorm q (gradient f x) / c + 1 := by
      linarith [div_nonneg (lpNorm_nonneg hq1 (gradient f x)) hc.le]
    have hnum : 0 ≤ M := mul_nonneg (mul_nonneg (add_nonneg hH₀ (mul_nonneg hH₁ (hf.nonneg x)))
      (Real.exp_nonneg 1)) (lpNorm_nonneg hp1 (y - x))
    linarith [le_mul_of_one_le_left hnum hfac]
  exact ((div_le_iff₀ hgx_pos).mp (hdiv.trans <| by
    simpa [add_comm] using Real.add_one_le_exp (M / c))).trans_eq (mul_comm _ _)

/-- Division-form specialization of `nus_grad_multi_lip_part1` for `H₁ > 0` and
`‖y - x‖_p ≤ 1 / √H₁`. -/
theorem nus_grad_multi_lip_part1_div {p q : ℝ≥0∞} {H₀ H₁ c : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f) (hH₁ : 0 < H₁) (hc : 0 < c)
    {x y : EuclideanSpace ℝ ι} (hxy : lpNorm p (y - x) ≤ 1 / Real.sqrt H₁) :
    lpNorm q (gradient f y) + c ≤
      (lpNorm q (gradient f x) + c) *
        Real.exp ((H₀ + H₁ * f x) * Real.exp 1 * lpNorm p (y - x) / c) := by
  have hsqrt : 0 < Real.sqrt H₁ := Real.sqrt_pos.mpr hH₁
  exact nus_grad_multi_lip_part1 hf hnus hc <|
    (mul_le_mul_of_nonneg_left hxy hsqrt.le).trans_eq (mul_one_div_cancel hsqrt.ne')

private lemma nus_grad_multi_lip_part2_pos {p q : ℝ≥0∞} {H₀ H₁ μ c : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f)
    (hH₁ : 0 < H₁) (hpl : IsUniformLojasiewicz q 1 μ f) (hc_lb : μ * (H₀ + H₁ * optVal f) / H₁ ≤ c)
    (x y : EuclideanSpace ℝ ι) :
    lpNorm q (gradient f y) + c ≤
      (lpNorm q (gradient f x) + c) * Real.exp ((H₁ / μ) * lpNorm p (y - x)) := by
  obtain ⟨hpq, _, _, hhess⟩ := isNUS_iff.mp hnus
  obtain ⟨_, hμ_pos, hpl_bd⟩ := isUniformLojasiewicz_iff.mp hpl
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  let γ : ℝ → EuclideanSpace ℝ ι := fun t ↦ x + t • (y - x)
  let ψ : ℝ → ℝ := fun t ↦ lpNorm q (gradient f (γ t)) + c
  let K : ℝ := (H₁ / μ) * lpNorm p (y - x)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hgrad_c1 : ContDiff ℝ 1 (gradient f) := hf.contDiff.gradient_right (by decide)
  have hgrad_cont : Continuous (fun t : ℝ ↦ gradient f (γ t)) :=
    hgrad_c1.continuous.comp hγ_cont
  have hlp_cont : Continuous (fun z : EuclideanSpace ℝ ι ↦ lpNorm q z) := by
    have : Fact (1 ≤ q) := ⟨hq1⟩; simp_rw [lpNorm_def]
    exact continuous_norm.comp
      ((PiLp.continuous_toLp q (fun _ : ι ↦ ℝ)).comp (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)))
  have hψ_cont : Continuous ψ := (hlp_cont.comp hgrad_cont).add continuous_const
  have hψ_int : ∀ t ∈ Icc (0 : ℝ) 1, ψ t - ψ 0 ≤ K * ∫ s in (0 : ℝ)..t, ψ s := fun t ht ↦ by
    have hdx : 0 ≤ lpNorm p (y - x) := lpNorm_nonneg hp1 (y - x)
    suffices hdiff : lpNorm q (gradient f (γ t)) - lpNorm q (gradient f x) ≤
        K * ∫ s in (0 : ℝ)..t, ψ s by simpa [ψ, γ] using hdiff
    refine (le_abs_self _).trans ((abs_lpNorm_sub_lpNorm_le hq1 _ _).trans
      (lpNorm_le_of_forall_inner_le hpq fun u hu ↦ ?_))
    let φ' : ℝ → ℝ := fun s ↦ ⟪u, hessianCLM f (γ s) (y - x)⟫
    have hφ'_cont : Continuous φ' := (innerSL ℝ u).continuous.comp
      (((continuous_hessianCLM_log hf.contDiff).comp hγ_cont).clm_apply continuous_const)
    have hftc : ∫ s in (0 : ℝ)..t, φ' s = ⟪u, gradient f (γ t) - gradient f x⟫ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_inner_gradient_log hf.contDiff x (y - x) u s)
        (hφ'_cont.intervalIntegrable 0 t)]
      simp [γ, inner_sub_right]
    have hpt : ∀ s ∈ Icc (0 : ℝ) t, φ' s ≤ K * ψ s := fun s _ ↦ by
      have hpl_s : μ * (f (γ s) - optVal f) ≤ lpNorm q (gradient f (γ s)) := by
        simpa [Real.rpow_one] using hpl_bd (γ s)
      have hmul : H₁ * (f (γ s) - optVal f) ≤ (H₁ / μ) * lpNorm q (gradient f (γ s)) :=
        (by field_simp [hμ_pos.ne'] : H₁ * (f (γ s) - optVal f) =
          (H₁ / μ) * (μ * (f (γ s) - optVal f))).trans_le
          (mul_le_mul_of_nonneg_left hpl_s (div_nonneg hH₁.le hμ_pos.le))
      have hconst : H₀ + H₁ * optVal f ≤ (H₁ / μ) * c := by
        have hμc : μ * (H₀ + H₁ * optVal f) ≤ μ * ((H₁ / μ) * c) :=
          ((div_le_iff₀ hH₁).mp hc_lb).trans_eq (by field_simp [hμ_pos.ne'])
        exact le_of_mul_le_mul_left hμc hμ_pos
      have hH_s : H₀ + H₁ * f (γ s) ≤ (H₁ / μ) * ψ s := by dsimp [ψ]; linarith
      calc ⟪u, hessianCLM f (γ s) (y - x)⟫
          ≤ hessianOpNorm p q f (γ s) * lpNorm p u * lpNorm p (y - x) :=
            inner_hessianCLM_le_log hpq f (γ s) u (y - x)
        _ ≤ hessianOpNorm p q f (γ s) * lpNorm p (y - x) := mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (hessianOpNorm_nonneg hp1 hq1 f (γ s)) hu) hdx
        _ ≤ (H₀ + H₁ * f (γ s)) * lpNorm p (y - x) := mul_le_mul_of_nonneg_right (hhess (γ s)) hdx
        _ ≤ ((H₁ / μ) * ψ s) * lpNorm p (y - x) := mul_le_mul_of_nonneg_right hH_s hdx
        _ = K * ψ s := by dsimp [K]; ring
    rw [← hftc]
    exact (intervalIntegral.integral_mono_on ht.1 (hφ'_cont.intervalIntegrable 0 t)
      ((continuous_const.mul hψ_cont).intervalIntegrable 0 t) hpt).trans_eq
      (intervalIntegral.integral_const_mul K _)
  let Ψ : ℝ → ℝ := fun t ↦ ψ 0 + K * ∫ s in (0 : ℝ)..t, ψ s
  have hΨ_deriv : ∀ t : ℝ, HasDerivAt Ψ (K * ψ t) t := fun t ↦
    ((intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 t)
      (hψ_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t))
      hψ_cont.continuousAt).const_mul K).const_add (ψ 0)
  let Φ : ℝ → ℝ := fun t ↦ Real.exp (-(K * t)) * Ψ t
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (Real.exp (-(K * t)) * (K * (ψ t - Ψ t))) t := fun t ↦ by
    have hlin := ((hasDerivAt_id' t).const_mul K).fun_neg
    rw [mul_one] at hlin; convert hlin.exp.mul (hΨ_deriv t) using 1; ring
  have hΦ_diff : Differentiable ℝ Φ := fun t ↦ (hΦ_deriv t).differentiableAt
  have hK_nonneg : 0 ≤ K := mul_nonneg (div_nonneg hH₁.le hμ_pos.le) (lpNorm_nonneg hp1 (y - x))
  have hΦ_anti : AntitoneOn Φ (Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hΦ_diff.continuous.continuousOn
      hΦ_diff.differentiableOn fun t ht ↦ by
        rw [(hΦ_deriv t).deriv]
        have hle : ψ t ≤ Ψ t := by linarith [hψ_int t (interior_subset ht)]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
          (mul_nonpos_of_nonneg_of_nonpos hK_nonneg (sub_nonpos.mpr hle))
  have hΦ_10 : Real.exp (-K) * Ψ 1 ≤ ψ 0 := by
    simpa [Φ, Ψ] using hΦ_anti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      zero_le_one
  have hψ1_le : ψ 1 ≤ Ψ 1 := by linarith [hψ_int 1 (right_mem_Icc.mpr zero_le_one)]
  have hΨ1_le : Ψ 1 ≤ ψ 0 * Real.exp K := by
    have hcalc : Ψ 1 ≤ Real.exp K * ψ 0 := calc
      Ψ 1 = Real.exp K * (Real.exp (-K) * Ψ 1) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp K * ψ 0 := mul_le_mul_of_nonneg_left hΦ_10 (Real.exp_nonneg K)
    exact hcalc.trans_eq (mul_comm _ _)
  simpa [ψ, γ, K] using hψ1_le.trans hΨ1_le

/-- Global multiplicative gradient Lipschitzness under uniform Łojasiewicz (`τ = 1`,
`lemma:grad-multi-lip-gen`, Part 2, `Appendix/Properties.tex:226-230`):
with `c = μ (H₀ + H₁ f*) / H₁`, `‖∇ f(y)‖_q + c ≤ (‖∇ f(x)‖_q + c) exp((H₁ / μ) ‖y - x‖_p)`. -/
theorem nus_grad_multi_lip_part2 {p q : ℝ≥0∞} {H₀ H₁ μ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f) (hH₁ : 0 < H₁)
    (hpl : IsUniformLojasiewicz q 1 μ f) (x y : EuclideanSpace ℝ ι) :
    let c := μ * (H₀ + H₁ * optVal f) / H₁
    lpNorm q (gradient f y) + c ≤
      (lpNorm q (gradient f x) + c) * Real.exp ((H₁ / μ) * lpNorm p (y - x)) := by
  intro c
  have hc_add : Tendsto (fun ε : ℝ ↦ c + ε) (𝓝 (0 : ℝ)) (𝓝 c) := by
    have h := (tendsto_const_nhds (x := c)).add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
    rwa [add_zero] at h
  have h0_l : Tendsto (fun ε : ℝ ↦ lpNorm q (gradient f y) + (c + ε))
      (𝓝 (0 : ℝ)) (𝓝 (lpNorm q (gradient f y) + c)) := tendsto_const_nhds.add hc_add
  have h0_r : Tendsto (fun ε : ℝ ↦
      (lpNorm q (gradient f x) + (c + ε)) * Real.exp ((H₁ / μ) * lpNorm p (y - x)))
      (𝓝 (0 : ℝ))
      (𝓝 ((lpNorm q (gradient f x) + c) * Real.exp ((H₁ / μ) * lpNorm p (y - x)))) :=
    (tendsto_const_nhds.add hc_add).mul tendsto_const_nhds
  exact le_of_tendsto_of_tendsto (h0_l.mono_left nhdsWithin_le_nhds)
    (h0_r.mono_left nhdsWithin_le_nhds)
    ((eventually_mem_of_tendsto_nhdsWithin (s := Ioi (0 : ℝ)) tendsto_id).mono fun ε hε ↦
      nus_grad_multi_lip_part2_pos hf hnus hH₁ hpl (by linarith [show 0 < ε from hε]) x y)

end GradMultiLip

/-! ### 4. Steepest-Descent Armijo Line Search & Erratum (`lemma:armijo-lb`) -/

section ArmijoLineSearch

variable {ι : Type*} [Fintype ι]

/-- Erratum counterexample refuting `lemma:armijo-lb` under the literal unscaled Armijo display
`IsArmijoCondition` (`eq:sd-armijo`, `Appendix/LS.tex:7,11`): for `f(θ) = θ² / 2` on `ℝ¹`,
`IsNonnegC2 f` and `IsNUS 2 2 1 0 f`, `θ = 100`, `d = 1` is an `ℓ₂`-NSD direction, yet
no `η > 0` satisfies `IsArmijoCondition 2 f (1/2) 1 θ d η` (so `ηₜ = 0 < 1/2`). -/
theorem armijo_unscaled_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (θ.ofLp 0) ^ 2 / 2
    let θ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![100]
    let d : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    IsNonnegC2 f ∧ IsNUS 2 2 1 0 f ∧ IsNSDDirection 2 (gradient f θ) d ∧
      ∀ η : ℝ, IsArmijoCondition 2 f (1 / 2) 1 θ d η → η = 0 := by
  intro f θ d
  have hf_eq_norm : (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z - 0‖ ^ 2) = f := by
    ext z
    have hsqz : ‖z‖ ^ 2 = (z.ofLp 0) ^ 2 := by
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [Real.norm_eq_abs]
    simp only [sub_zero, hsqz, f]; ring
  have hf_c2 : IsNonnegC2 f := isNonnegC2_iff.mpr
    ⟨by simpa [f] using ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow 2).div_const 2,
      fun x ↦ div_nonneg (sq_nonneg _) (by norm_num)⟩
  have hgrad_eq : ∀ x : EuclideanSpace ℝ (Fin 1), gradient f x = x := fun x ↦ by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
    rw [toDual_gradient]
    have hd : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) x) x := by
      have hsq := (TauCeti.hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 1)) x).const_mul
        (1 / 2 : ℝ)
      rw [hf_eq_norm] at hsq; convert hsq using 1; ext v
      change _ = (1 / 2 : ℝ) * (2 : ℕ) • ⟪x - 0, v⟫
      rw [sub_zero, nsmul_eq_mul]; simp [InnerProductSpace.toDual_apply_apply]
    exact hd.fderiv
  have hnus : IsNUS 2 2 1 0 f := isNUS_iff.mpr
    ⟨ENNReal.HolderConjugate.instTwoTwo, zero_le_one, le_rfl, fun x ↦ by
      rw [hessianOpNorm_def, clmLpOpNorm_two_two, hessianCLM_def,
        show gradient f = id from funext hgrad_eq, fderiv_id]
      linarith [hf_c2.nonneg x, ContinuousLinearMap.norm_id_le (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin 1))]⟩
  have hd_nsd : IsNSDDirection 2 (gradient f θ) d := isNSDDirection_iff.mpr
    ⟨by rw [lpNorm_two, PiLp.norm_eq_of_L2]; simp [d], fun u hu ↦ by
      rw [hgrad_eq]
      have hu_le : u.ofLp 0 ≤ 1 := (le_abs_self _).trans <| by
        simpa [lpNorm_two] using abs_coord_le_lpNorm (by norm_num : (1 : ℝ≥0∞) ≤ 2) u 0 |>.trans hu
      have h1 : ⟪u, θ⟫ = 100 * u.ofLp 0 := by simp [PiLp.inner_apply, θ]
      have h2 : ⟪d, θ⟫ = 100 := by simp [PiLp.inner_apply, d, θ]
      nlinarith⟩
  refine ⟨hf_c2, hnus, hd_nsd, fun η hη ↦ ?_⟩
  rcases isArmijoCondition_iff.mp hη with ⟨hη0, _, hdesc⟩
  have hgradθ : lpNorm 2 (gradient f θ) = 100 := by
    rw [hgrad_eq, lpNorm_two, PiLp.norm_eq_of_L2]
    norm_num [θ]; rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hval_θ : f θ = 5000 := by norm_num [f, θ]
  have hval_step : f (θ - η • d) = (100 - η) ^ 2 / 2 := by simp [f, θ, d]
  rw [hgradθ, hval_θ, hval_step] at hdesc; nlinarith

/-- Sharp Armijo line-search lower bound (`\label{lemma:armijo-lb}`, `Appendix/LS.tex:11-29`)
for the steepest-descent Armijo condition `IsArmijoSDStep` (`eq:sdls`):
`ηₜ ≥ min η_max ((1 - c) / (H₀ + H₁ f(θ)))`. -/
theorem armijo_sd_step_lower_bound {p q : ℝ≥0∞} {H₀ H₁ c ηMax ηₜ : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {θ d : EuclideanSpace ℝ ι}
    (hf : IsNonnegC2 f) (hnus : IsNUS p q H₀ H₁ f) (hc : c ∈ Ioo (0 : ℝ) 1)
    (hηMax : 0 < ηMax) (hpos : 0 < H₀ + H₁ * f θ)
    (hArmijo : IsArmijoSDStep p q f c ηMax θ d ηₜ) :
    min ηMax ((1 - c) / (H₀ + H₁ * f θ)) ≤ ηₜ := by
  obtain ⟨hpq, hH₀, hH₁, _⟩ := isNUS_iff.mp hnus
  obtain ⟨hd_nsd, _, hmax_step⟩ := isArmijoSDStep_iff.mp hArmijo
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  let η₀ : ℝ := min ηMax ((1 - c) / (H₀ + H₁ * f θ))
  refine hmax_step η₀ ?_
  have hη₀_nonneg : 0 ≤ η₀ := le_min hηMax.le (div_nonneg (sub_nonneg.mpr hc.2.le) hpos.le)
  have hη₀_le_inv : η₀ ≤ 1 / (H₀ + H₁ * f θ) :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (by linarith [hc.1]) hpos.le)
  have hd1 : lpNorm p d ≤ 1 := (isNSDDirection_iff.mp hd_nsd).1
  have hgq_nonneg : 0 ≤ lpNorm q (gradient f θ) := lpNorm_nonneg hq1 (gradient f θ)
  have hstep_norm : Real.sqrt H₁ * lpNorm p ((η₀ * lpNorm q (gradient f θ)) • d) ≤ 1 := by
    rw [lpNorm_smul hp1, abs_of_nonneg (mul_nonneg hη₀_nonneg hgq_nonneg)]
    have h_rad : Real.sqrt H₁ * Real.sqrt (2 * H₀ * f θ + H₁ * (f θ) ^ 2) ≤ H₀ + H₁ * f θ := by
      rw [← Real.sqrt_mul hH₁]; exact Real.sqrt_le_iff.mpr ⟨hpos.le, by nlinarith [sq_nonneg H₀]⟩
    have hstep1 : Real.sqrt H₁ * (η₀ * lpNorm q (gradient f θ) * lpNorm p d) ≤
        (1 / (H₀ + H₁ * f θ)) * (Real.sqrt H₁ * lpNorm q (gradient f θ)) := by
      have h1 := mul_le_of_le_one_right (mul_nonneg hη₀_nonneg hgq_nonneg) hd1
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg H₁)
      have h3 := mul_le_mul_of_nonneg_right hη₀_le_inv (mul_nonneg (Real.sqrt_nonneg H₁) hgq_nonneg)
      linarith
    calc Real.sqrt H₁ * (η₀ * lpNorm q (gradient f θ) * lpNorm p d)
        ≤ (1 / (H₀ + H₁ * f θ)) * (Real.sqrt H₁ * lpNorm q (gradient f θ)) := hstep1
      _ ≤ (1 / (H₀ + H₁ * f θ)) * (Real.sqrt H₁ * Real.sqrt (2 * H₀ * f θ + H₁ * (f θ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (nus_grad_norm_le hf hnus θ) (Real.sqrt_nonneg H₁)) (by positivity)
      _ ≤ (1 / (H₀ + H₁ * f θ)) * (H₀ + H₁ * f θ) := mul_le_mul_of_nonneg_left h_rad (by positivity)
      _ = 1 := one_div_mul_cancel hpos.ne'
  let y : EuclideanSpace ℝ ι := θ - (η₀ * lpNorm q (gradient f θ)) • d
  have hdesc := nus_descent_ineq_gen hf hnus (x := θ) (y := y) <| by
    simpa [y, sub_sub_cancel_left, lpNorm_neg p hp1] using hstep_norm
  have hy_sub : y - θ = -((η₀ * lpNorm q (gradient f θ)) • d) := by dsimp [y]; abel
  have hnorm_y : lpNorm p (y - θ) ≤ η₀ * lpNorm q (gradient f θ) := by
    rw [hy_sub, lpNorm_neg p hp1, lpNorm_smul hp1, abs_of_nonneg (mul_nonneg hη₀_nonneg hgq_nonneg)]
    exact mul_le_of_le_one_right (mul_nonneg hη₀_nonneg hgq_nonneg) hd1
  have hinner : ⟪gradient f θ, y - θ⟫ = -(η₀ * (lpNorm q (gradient f θ)) ^ 2) := by
    rw [hy_sub, inner_neg_right, inner_smul_right, real_inner_comm, hd_nsd.inner_eq_lpNorm hpq]
    ring
  have hη₀_quad : η₀ * (H₀ + H₁ * f θ) ≤ 1 - c :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le).trans_eq (div_mul_cancel₀ _ hpos.ne')
  refine isArmijoScaledCondition_iff.mpr ⟨hη₀_nonneg, min_le_left _ _, ?_⟩
  have hsq : (lpNorm p (y - θ)) ^ 2 ≤ (η₀ * lpNorm q (gradient f θ)) ^ 2 :=
    pow_le_pow_left₀ (lpNorm_nonneg hp1 _) hnorm_y 2
  calc f y ≤ f θ + ⟪gradient f θ, y - θ⟫ + (H₀ + H₁ * f θ) * (lpNorm p (y - θ)) ^ 2 := hdesc
    _ ≤ f θ - η₀ * (1 - η₀ * (H₀ + H₁ * f θ)) * (lpNorm q (gradient f θ)) ^ 2 := by
        rw [hinner]; nlinarith
    _ ≤ f θ - c * η₀ * (lpNorm q (gradient f θ)) ^ 2 := by
        nlinarith [mul_nonneg hη₀_nonneg (sq_nonneg (lpNorm q (gradient f θ)))]
end ArmijoLineSearch
end Papers.arxiv_2605_30648
