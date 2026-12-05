module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theophilus Amaefuna, Hitesh Vaidya,
   Anshuman Chhabra, Ankur Mali, "Curvature-Weighted Capacity Allocation: A Minimum Description
   Length Framework for Layer-Adaptive Large Language Model Optimization", arXiv:2603.00910
   (v3), https://arxiv.org/abs/2603.00910. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.TrustRegion.MoreSorensen
public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Embedding.Basic
public import Papers.arxiv_2603_00910.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Curvature-Adjusted Layer Gain and Surrogate Regularization Validity

Formalization in Lean with standard Lean axioms of Sections 2.1–2.2 and Appendix B.3 of
Amaefuna, Vaidya, Chhabra, and Mali,
*"Curvature-Weighted Capacity Allocation: A Minimum Description Length Framework for
Layer-Adaptive Large Language Model Optimization"* (`arXiv:2603.00910v3`). Core definitions
(`empiricalRisk`, `coordSelectMatrix`, `LayerPartition`, `layerGrad`, `layerHessian`,
`tikhonovSurrogate`, `layerQuadModel`, `regLayerQuadModel`, `regLayerStep`, `layerGain`) are
imported from `Papers.arxiv_2603_00910.Defs`.

## Main declarations

- **Risk, Taylor & partitions**: `hasGradientAt_empiricalRisk`, `gradient_empiricalRisk`,
  `taylor_second_order_cubic_remainder_ball`, `norm_transpose_mulVec_coordSelectMatrix`,
  `LayerPartition.sum_blockDim`, `LayerPartition.norm_sq_eq_sum_selectMatrix`.
- **Layer models & gain**: `posSemidef_layerHessian`, `posDef_layerHessian_coordSelectMatrix`,
  `posDef_tikhonovSurrogate_of_posSemidef`, `layerQuadModel_eq_global_quadratic`,
  `layer_restricted_optimum`, `iInf_regLayerQuadModel_eq`,
  `norm_grad_sq_div_maxEigenvalue_le_layerGain`, `layerGain_le_norm_grad_sq_div_minEigenvalue`.
- **Surrogate validity & ranking**: `hessianMatrix`, `surrogate_quadratic_decomposition`,
  `surrogate_true_decrease_taylor`, `norm_regLayerStep_sq_le_div_layerGain`,
  `div_minEigenvalue_tikhonovSurrogate_mem_Ioc`, `surrogate_ranking_preserved`,
  `surrogate_ranking_preserved_of_minEigenvalue`, `surrogate_ranking_preserved_of_posSemidef`,
  `surrogateErrorMargin`, `surrogateErrorMargin_def`,
  `surrogate_ranking_preserved_of_errorMargin`, `surrogate_ranking_certified_of_abs_diff`.
- **Influence & witness**: `sampleInfluence`, `layerInfluence`,
  `sum_layerInfluence_eq_neg_mul_layerGain`, `sampleInfluence_eq_sum_layerInfluence_of_blockDiag`,
  `two_layer_curvature_gain_witness`.

## Source correspondence (`camera_ready.tex`)

- Section 2.1–2.2: `hasGradientAt_empiricalRisk`,
  `posDef_tikhonovSurrogate_of_posSemidef`, `iInf_regLayerQuadModel_eq`,
  `norm_grad_sq_div_maxEigenvalue_le_layerGain`, `layerGain_le_norm_grad_sq_div_minEigenvalue`.
- Section 2: `sampleInfluence`, `layerInfluence`,
  `sum_layerInfluence_eq_neg_mul_layerGain`, `sampleInfluence_eq_sum_layerInfluence_of_blockDiag`.
- Appendix B.3:
  `surrogate_ranking_preserved`, `surrogate_ranking_preserved_of_posSemidef`,
  `surrogateErrorMargin`, `surrogate_ranking_preserved_of_errorMargin`,
  `surrogate_ranking_certified_of_abs_diff`.

## Formalization notes

None.
-/

public section

open Filter Matrix Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2603_00910

/-! ### Empirical Risk -/

section EmpiricalRisk

/-- Empirical risk specialization for a parameterized model `model : X → Θ → Z`, per-sample
loss `φ : Z → Y → ℝ`, inputs `x : ι → X`, and targets `y : ι → Y` (Section 2.1). -/
lemma empiricalRisk_comp_model {ι Θ X Y Z : Type*}
    (φ : Z → Y → ℝ) (model : X → Θ → Z) (x : ι → X) (y : ι → Y)
    (s : Finset ι) (θ : Θ) :
    empiricalRisk (fun i ϑ ↦ φ (model (x i) ϑ) (y i)) s θ =
      (1 / (s.card : ℝ)) * ∑ i ∈ s, φ (model (x i) θ) (y i) :=
  empiricalRisk_def _ s θ

lemma empiricalRisk_eq_sum_div {ι Θ : Type*} (loss : ι → Θ → ℝ) (s : Finset ι) (θ : Θ) :
    empiricalRisk loss s θ = (∑ i ∈ s, loss i θ) / (s.card : ℝ) := by
  rw [empiricalRisk_def, one_div_mul_eq_div]

theorem empiricalRisk_nonneg {ι Θ : Type*} {loss : ι → Θ → ℝ} {s : Finset ι} {θ : Θ}
    (h : ∀ i ∈ s, 0 ≤ loss i θ) : 0 ≤ empiricalRisk loss s θ := by
  rw [empiricalRisk_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg h)

lemma empiricalRisk_add {ι Θ : Type*} (loss₁ loss₂ : ι → Θ → ℝ) (s : Finset ι) (θ : Θ) :
    empiricalRisk (fun i x ↦ loss₁ i x + loss₂ i x) s θ =
      empiricalRisk loss₁ s θ + empiricalRisk loss₂ s θ := by
  simp only [empiricalRisk_def, Finset.sum_add_distrib, mul_add]

lemma empiricalRisk_const_mul {ι Θ : Type*} (c : ℝ) (loss : ι → Θ → ℝ)
    (s : Finset ι) (θ : Θ) :
    empiricalRisk (fun i x ↦ c * loss i x) s θ = c * empiricalRisk loss s θ := by
  simp only [empiricalRisk_def, ← Finset.mul_sum]
  ring

/-- Exact gradient of the empirical risk on a real Hilbert space when every per-sample loss in
`s` is differentiable at `θ`. -/
theorem hasGradientAt_empiricalRisk {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {loss : ι → E → ℝ} {s : Finset ι} {θ : E}
    (hdiff : ∀ i ∈ s, DifferentiableAt ℝ (loss i) θ) :
    HasGradientAt (empiricalRisk loss s)
      ((1 / (s.card : ℝ)) • ∑ i ∈ s, gradient (loss i) θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum_fn : (fun x ↦ ∑ i ∈ s, loss i x) = ∑ i ∈ s, loss i := by
    ext x
    simp
  have hsum : HasFDerivAt (fun x ↦ ∑ i ∈ s, loss i x)
      (∑ i ∈ s, InnerProductSpace.toDual ℝ E (gradient (loss i) θ)) θ :=
    hsum_fn ▸ HasFDerivAt.sum fun i hi ↦ (hdiff i hi).hasGradientAt.hasFDerivAt
  have hmul : HasFDerivAt (fun x ↦ (1 / (s.card : ℝ)) * ∑ i ∈ s, loss i x)
      ((1 / (s.card : ℝ)) • ∑ i ∈ s, InnerProductSpace.toDual ℝ E (gradient (loss i) θ)) θ :=
    hsum.const_mul (1 / (s.card : ℝ))
  change HasFDerivAt (empiricalRisk loss s)
    ((1 / (s.card : ℝ)) • ∑ i ∈ s, InnerProductSpace.toDual ℝ E (gradient (loss i) θ)) θ at hmul
  refine hmul.congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    inner_smul_left, conj_trivial]
  rw [sum_inner]

/-- Gradient formula for `empiricalRisk` on a real Hilbert space. -/
theorem gradient_empiricalRisk {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {loss : ι → E → ℝ} {s : Finset ι} {θ : E}
    (hdiff : ∀ i ∈ s, DifferentiableAt ℝ (loss i) θ) :
    gradient (empiricalRisk loss s) θ =
      (1 / (s.card : ℝ)) • ∑ i ∈ s, gradient (loss i) θ :=
  (hasGradientAt_empiricalRisk hdiff).gradient

end EmpiricalRisk

/-! ### Second-Order Taylor Expansion With Cubic Remainder -/

section TaylorCubic

private lemma add_smul_mem_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Ω : Set E} (hΩ : Convex ℝ Ω) {x p : E} (hx : x ∈ Ω) (hxp : x + p ∈ Ω)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : x + τ • p ∈ Ω := by
  have heq : x + τ • p = (1 - τ) • x + τ • (x + p) := by
    rw [smul_add, sub_smul, one_smul]
    abel
  rw [heq]
  exact hΩ hx hxp (sub_nonneg.mpr hτ.2) hτ.1 (sub_add_cancel 1 τ)

private lemma mul_mem_Icc_of_Icc {τ t : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : τ * t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hτ.1 ht.1, by nlinarith [hτ.1, hτ.2, ht.1, ht.2]⟩

private lemma norm_sub_fderiv_le_half_mul_norm_sq {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} {A : X → (X →L[ℝ] Y)} {x p : X} {M : ℝ}
    (hg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt g (A (x + τ • p)) (x + τ • p))
    (hA : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖A (x + τ • p) - A x‖ ≤ M * τ * ‖p‖) :
    ‖g (x + p) - g x - A x p‖ ≤ (M / 2) * ‖p‖ ^ 2 := by
  let φ : ℝ → Y := fun τ ↦ g (x + τ • p) - g x - τ • (A x p)
  have hderiv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ ((A (x + τ • p) - A x) p) τ := by
    intro τ hτ
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • p) p τ := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id τ).smul_const p).const_add x
    have h1 := (hg τ hτ).comp_hasDerivAt τ hline
    have h2 : HasDerivAt (fun t : ℝ ↦ t • (A x p)) (A x p) τ := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id τ).smul_const (A x p)
    exact (h1.sub_const (g x)).sub h2
  let B : ℝ → ℝ := fun τ ↦ (M / 2) * ‖p‖ ^ 2 * τ ^ 2
  let B' : ℝ → ℝ := fun τ ↦ M * ‖p‖ ^ 2 * τ
  have hB : ∀ τ : ℝ, HasDerivAt B (B' τ) τ := fun τ ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * τ) τ := by simpa using hasDerivAt_pow 2 τ
    convert hsq.const_mul ((M / 2) * ‖p‖ ^ 2) using 1
    simp only [B']
    ring
  have hbound : ∀ τ ∈ Set.Ico (0 : ℝ) 1, ‖(A (x + τ • p) - A x) p‖ ≤ B' τ := by
    intro τ hτ
    have hτ_cc : τ ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hτ
    calc ‖(A (x + τ • p) - A x) p‖
        ≤ ‖A (x + τ • p) - A x‖ * ‖p‖ := ContinuousLinearMap.le_opNorm _ p
      _ ≤ (M * τ * ‖p‖) * ‖p‖ := mul_le_mul_of_nonneg_right (hA τ hτ_cc) (norm_nonneg p)
      _ = B' τ := by simp only [B']; ring
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun τ hτ ↦ (hderiv τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hderiv τ (Set.Ico_subset_Icc_self hτ)).hasDerivWithinAt)
    (by simp [φ, B]) hB hbound (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [φ, B, one_smul, one_pow, mul_one] using hres

/-- Second-order Taylor expansion with cubic remainder bound: if `L : E → ℝ` on a real Hilbert
space is differentiable with differentiable gradient along `[θ, θ + Δ]` inside a convex set `Ω`
and `Optimization.gradHessian L` is `M`-Lipschitz on `Ω`, then the second-order Taylor remainder
at `θ + Δ` has magnitude at most `(M / 6) * ‖Δ‖ ^ 3`. -/
theorem taylor_second_order_cubic_remainder {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Set E} {L : E → ℝ} {θ Δ : E} {M : ℝ}
    (hΩ : Convex ℝ Ω) (hθ : θ ∈ Ω) (hθΔ : θ + Δ ∈ Ω)
    (hL : ∀ τ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ L (θ + τ • Δ))
    (hgrad : ∀ τ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (gradient L) (θ + τ • Δ))
    (hLip : ∀ y ∈ Ω, ∀ z ∈ Ω,
      ‖Optimization.gradHessian L y - Optimization.gradHessian L z‖ ≤ M * ‖y - z‖) :
    |L (θ + Δ) - L θ - ⟪gradient L θ, Δ⟫_ℝ -
        (1 / 2 : ℝ) * ⟪Δ, Optimization.gradHessian L θ Δ⟫_ℝ| ≤
      (M / 6) * ‖Δ‖ ^ 3 := by
  by_cases hΔ : Δ = 0
  · subst hΔ
    simp
  let r : ℝ → ℝ := fun t ↦
    L (θ + t • Δ) -
      Optimization.quadraticModel (L θ) (gradient L θ) (Optimization.gradHessian L θ) θ
        (θ + t • Δ)
  let r' : ℝ → ℝ := fun t ↦
    ⟪Δ, gradient L (θ + t • Δ) - gradient L θ - Optimization.gradHessian L θ (t • Δ)⟫_ℝ
  have hr_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt r (r' t) t := by
    intro t ht
    have hline : HasDerivAt (fun τ : ℝ ↦ θ + τ • Δ) Δ t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const Δ).const_add θ
    have hL_d : HasDerivAt (fun τ ↦ L (θ + τ • Δ)) ⟪gradient L (θ + t • Δ), Δ⟫_ℝ t := by
      have hfd := (hL t ht).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hfd
    refine (hL_d.sub
      (Optimization.hasDerivAt_quadraticModel_line (L θ) (gradient L θ)
        (Optimization.gradHessian L θ) θ Δ t)).congr_deriv ?_
    change ⟪gradient L (θ + t • Δ), Δ⟫_ℝ -
      (⟪gradient L θ, Δ⟫_ℝ + t * ⟪Δ, Optimization.gradHessian L θ Δ⟫_ℝ) = r' t
    simp only [r', map_smul, inner_sub_right, inner_smul_right]
    rw [real_inner_comm (gradient L (θ + t • Δ)) Δ, real_inner_comm (gradient L θ) Δ]
    ring
  let B : ℝ → ℝ := fun t ↦ (M / 6) * ‖Δ‖ ^ 3 * t ^ 3
  let B' : ℝ → ℝ := fun t ↦ (M / 2) * ‖Δ‖ ^ 3 * t ^ 2
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have hcb : HasDerivAt (fun τ : ℝ ↦ τ ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
    convert hcb.const_mul ((M / 6) * ‖Δ‖ ^ 3) using 1
    simp only [B']
    ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖r' t‖ ≤ B' t := by
    intro t ht
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self ht
    have hgrad_err :
        ‖gradient L (θ + t • Δ) - gradient L θ - Optimization.gradHessian L θ (t • Δ)‖ ≤
          (M / 2) * ‖t • Δ‖ ^ 2 := by
      refine norm_sub_fderiv_le_half_mul_norm_sq (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
      · rw [smul_smul]
        exact Optimization.hasFDerivAt_gradHessian (hgrad (τ * t) (mul_mem_Icc_of_Icc hτ ht_cc))
      · have hmem : θ + τ • (t • Δ) ∈ Ω := by
          rw [smul_smul]
          exact add_smul_mem_convex hΩ hθ hθΔ (mul_mem_Icc_of_Icc hτ ht_cc)
        have hLτ := hLip (θ + τ • (t • Δ)) hmem θ hθ
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1] at hLτ
        simpa only [mul_assoc] using hLτ
    have hcs : ‖r' t‖ ≤
        ‖Δ‖ * ‖gradient L (θ + t • Δ) - gradient L θ - Optimization.gradHessian L θ (t • Δ)‖ := by
      simpa only [r', Real.norm_eq_abs] using abs_real_inner_le_norm Δ _
    calc ‖r' t‖
        ≤ ‖Δ‖ * ((M / 2) * ‖t • Δ‖ ^ 2) :=
          hcs.trans (mul_le_mul_of_nonneg_left hgrad_err (norm_nonneg Δ))
      _ = B' t := by
          rw [norm_smul, Real.norm_of_nonneg ht_cc.1]
          simp only [B']
          ring
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hr_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hr_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [r, B]) hB hbound (Set.right_mem_Icc.mpr zero_le_one)
  have hr1 : r 1 = L (θ + Δ) - L θ - ⟪gradient L θ, Δ⟫_ℝ -
      (1 / 2 : ℝ) * ⟪Δ, Optimization.gradHessian L θ Δ⟫_ℝ := by
    simp only [r, one_smul, Optimization.quadraticModel_add]
    ring
  simpa only [hr1, B, one_pow, mul_one, Real.norm_eq_abs] using hres

/-- Second-order Taylor expansion with cubic remainder bound on an open ball `Metric.ball θ r`
of radius `r > 0` for any perturbation `Δ` with `‖Δ‖ < r`. -/
theorem taylor_second_order_cubic_remainder_ball {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : E → ℝ} {θ Δ : E} {r M : ℝ}
    (hr : 0 < r) (hΔ : ‖Δ‖ < r)
    (hL : ∀ τ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ L (θ + τ • Δ))
    (hgrad : ∀ τ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (gradient L) (θ + τ • Δ))
    (hLip : ∀ y ∈ Metric.ball θ r, ∀ z ∈ Metric.ball θ r,
      ‖Optimization.gradHessian L y - Optimization.gradHessian L z‖ ≤ M * ‖y - z‖) :
    |L (θ + Δ) - L θ - ⟪gradient L θ, Δ⟫_ℝ -
        (1 / 2 : ℝ) * ⟪Δ, Optimization.gradHessian L θ Δ⟫_ℝ| ≤
      (M / 6) * ‖Δ‖ ^ 3 := by
  refine taylor_second_order_cubic_remainder (convex_ball θ r) (Metric.mem_ball_self hr)
    ?_ hL hgrad hLip
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  exact hΔ

end TaylorCubic

/-! ### Coordinate-Selection Matrices and Layer Partitions -/

section CoordSelect

lemma coordSelectMatrix_mem_zero_one {p_k p : ℕ} (ι : Fin p_k ↪ Fin p)
    (r : Fin p_k) (c : Fin p) :
    coordSelectMatrix ι r c = 0 ∨ coordSelectMatrix ι r c = 1 := by
  by_cases h : ι r = c <;> simp [coordSelectMatrix_apply, h]

lemma transpose_coordSelectMatrix_mulVec_apply_of_not_mem {p_k p : ℕ} (ι : Fin p_k ↪ Fin p)
    (d : Fin p_k → ℝ) {c : Fin p} (hc : c ∉ Set.range ι) :
    ((coordSelectMatrix ι)ᵀ *ᵥ d) c = 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, coordSelectMatrix_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hne : ι r ≠ c := fun h ↦ hc ⟨r, h⟩
  simp [hne]

/-- Lifting via `(coordSelectMatrix ι)ᵀ` preserves Euclidean dot products. -/
theorem dotProduct_transpose_mulVec_coordSelectMatrix {p_k p : ℕ} (ι : Fin p_k ↪ Fin p)
    (d₁ d₂ : Fin p_k → ℝ) :
    dotProduct ((coordSelectMatrix ι)ᵀ *ᵥ d₁) ((coordSelectMatrix ι)ᵀ *ᵥ d₂) =
      dotProduct d₁ d₂ := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    coordSelectMatrix_mulVec_transpose_mulVec]

/-- Lifting via `(coordSelectMatrix ι)ᵀ` preserves Euclidean norms: `‖E_kᵀ *ᵥ d‖ = ‖d‖`. -/
@[simp, grind =]
theorem norm_transpose_mulVec_coordSelectMatrix {p_k p : ℕ} (ι : Fin p_k ↪ Fin p)
    (d : Fin p_k → ℝ) :
    ‖WithLp.toLp 2 ((coordSelectMatrix ι)ᵀ *ᵥ d)‖ = ‖WithLp.toLp 2 d‖ := by
  have hsq : ‖WithLp.toLp 2 ((coordSelectMatrix ι)ᵀ *ᵥ d)‖ ^ 2 = ‖WithLp.toLp 2 d‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simpa only [Real.norm_eq_abs, sq_abs, ← sq, dotProduct] using
      dotProduct_transpose_mulVec_coordSelectMatrix ι d d
  nlinarith [norm_nonneg (WithLp.toLp 2 ((coordSelectMatrix ι)ᵀ *ᵥ d)),
    norm_nonneg (WithLp.toLp 2 d)]

lemma transpose_coordSelectMatrix_mulVec_inj {p_k p : ℕ} (ι : Fin p_k ↪ Fin p) :
    Function.Injective (fun d : Fin p_k → ℝ ↦ (coordSelectMatrix ι)ᵀ *ᵥ d) := by
  intro d₁ d₂ h
  simpa only [coordSelectMatrix_mulVec_transpose_mulVec] using
    congrArg (coordSelectMatrix ι *ᵥ ·) h

/-- Total parameter count equals the sum of layer block dimensions: `∑ k, p_k = p`. -/
theorem LayerPartition.sum_blockDim {p K : ℕ} (P : LayerPartition p K) :
    ∑ k : Fin K, P.blockDim k = p := by
  have hcard := Fintype.card_congr P.equiv
  simpa only [Fintype.card_fin, Fintype.card_sigma] using hcard.symm

/-- Within-layer row orthogonality: `E_k * E_kᵀ = 1`. -/
@[simp, grind =]
theorem LayerPartition.selectMatrix_mul_transpose_self {p K : ℕ}
    (P : LayerPartition p K) (k : Fin K) :
    P.selectMatrix k * (P.selectMatrix k)ᵀ = 1 :=
  coordSelectMatrix_mul_transpose_eq_one (P.embedding k)

/-- Cross-layer disjoint orthogonality: `E_j * E_kᵀ = 0` for `j ≠ k`. -/
theorem LayerPartition.selectMatrix_mul_transpose_of_ne {p K : ℕ}
    (P : LayerPartition p K) {j k : Fin K} (hjk : j ≠ k) :
    P.selectMatrix j * (P.selectMatrix k)ᵀ = 0 := by
  ext r₁ r₂
  simp only [LayerPartition.selectMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
    coordSelectMatrix_apply, LayerPartition.embedding_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases h1 : P.equiv.symm ⟨j, r₁⟩ = c
  · have h2 : P.equiv.symm ⟨k, r₂⟩ ≠ c := by
      intro h2
      have heq := P.equiv.symm.injective (h1.trans h2.symm)
      exact hjk (Sigma.ext_iff.mp heq).1
    simp [h1, h2]
  · simp [h1]

/-- Partition completeness identity: `∑ k, E_kᵀ * E_k = 1`. -/
theorem LayerPartition.sum_transpose_mul_selectMatrix {p K : ℕ} (P : LayerPartition p K) :
    ∑ k : Fin K, (P.selectMatrix k)ᵀ * P.selectMatrix k = 1 := by
  ext c₁ c₂
  rw [Matrix.sum_apply]
  have hterm : ∀ k : Fin K,
      ((P.selectMatrix k)ᵀ * P.selectMatrix k) c₁ c₂ =
        ∑ r : Fin (P.blockDim k),
          if P.equiv.symm ⟨k, r⟩ = c₁ ∧ P.equiv.symm ⟨k, r⟩ = c₂ then (1 : ℝ) else 0 := by
    intro k
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.transpose_apply, LayerPartition.selectMatrix_def, coordSelectMatrix_apply,
      LayerPartition.embedding_apply]
    split_ifs <;> simp_all
  simp_rw [hterm]
  rw [← Fintype.sum_sigma (f := fun x : Σ k : Fin K, Fin (P.blockDim k) ↦
    if P.equiv.symm x = c₁ ∧ P.equiv.symm x = c₂ then (1 : ℝ) else 0)]
  rw [Fintype.sum_equiv P.equiv.symm _ (fun y : Fin p ↦
    if y = c₁ ∧ y = c₂ then (1 : ℝ) else 0) (fun _ ↦ rfl)]
  by_cases h : c₁ = c₂
  · subst h
    simp
  · simp [h]

private lemma sum_mulVec {ι m n : Type*} [Fintype n]
    (s : Finset ι) (M : ι → Matrix m n ℝ) (v : n → ℝ) :
    (∑ k ∈ s, M k) *ᵥ v = ∑ k ∈ s, M k *ᵥ v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Direct-sum decomposition of a parameter vector `v : Fin p → ℝ` across layer blocks. -/
theorem LayerPartition.sum_transpose_mulVec_selectMatrix_mulVec {p K : ℕ}
    (P : LayerPartition p K) (v : Fin p → ℝ) :
    ∑ k : Fin K, (P.selectMatrix k)ᵀ *ᵥ (P.selectMatrix k *ᵥ v) = v := by
  simp_rw [Matrix.mulVec_mulVec]
  rw [← sum_mulVec, P.sum_transpose_mul_selectMatrix, Matrix.one_mulVec]

/-- Block decomposition of Euclidean dot products across a `LayerPartition`. -/
theorem LayerPartition.dotProduct_eq_sum_selectMatrix {p K : ℕ}
    (P : LayerPartition p K) (u v : Fin p → ℝ) :
    dotProduct u v =
      ∑ k : Fin K, dotProduct (P.selectMatrix k *ᵥ u) (P.selectMatrix k *ᵥ v) := by
  conv_lhs => rw [← P.sum_transpose_mulVec_selectMatrix_mulVec v]
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

/-- Block decomposition of squared Euclidean norms across a `LayerPartition`. -/
theorem LayerPartition.norm_sq_eq_sum_selectMatrix {p K : ℕ}
    (P : LayerPartition p K) (v : Fin p → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 =
      ∑ k : Fin K, ‖WithLp.toLp 2 (P.selectMatrix k *ᵥ v)‖ ^ 2 := by
  have hnorm : ∀ {m : ℕ} (w : Fin m → ℝ), ‖WithLp.toLp 2 w‖ ^ 2 = dotProduct w w := by
    intro m w
    rw [PiLp.norm_sq_eq_of_L2]
    simp [dotProduct, sq]
  rw [hnorm v, P.dotProduct_eq_sum_selectMatrix v v]
  refine Finset.sum_congr rfl fun k _ ↦ (hnorm _).symm

lemma LayerPartition.ofTwo_embedding_zero (p₁ p₂ : ℕ) (r : Fin p₁) :
    (LayerPartition.ofTwo p₁ p₂).embedding 0 r = Fin.castAdd p₂ r :=
  rfl

lemma LayerPartition.ofTwo_embedding_one (p₁ p₂ : ℕ) (r : Fin p₂) :
    (LayerPartition.ofTwo p₁ p₂).embedding 1 r = Fin.natAdd p₁ r :=
  rfl

end CoordSelect

/-! ### Layer Quadratic Models, Tikhonov Surrogate, and Curvature-Adjusted Layer Gain -/

section LayerGain

@[simp, grind =]
lemma layerGrad_add {p_k p : ℕ} (E_k : Matrix (Fin p_k) (Fin p) ℝ) (g₁ g₂ : Fin p → ℝ) :
    layerGrad E_k (g₁ + g₂) = layerGrad E_k g₁ + layerGrad E_k g₂ := by
  simp [layerGrad_def, Matrix.mulVec_add]

@[simp, grind =]
lemma layerGrad_smul {p_k p : ℕ} (E_k : Matrix (Fin p_k) (Fin p) ℝ) (c : ℝ) (g : Fin p → ℝ) :
    layerGrad E_k (c • g) = c • layerGrad E_k g := by simp [layerGrad_def, Matrix.mulVec_smul]

@[simp, grind =]
lemma layerHessian_add {p_k p : ℕ} (E_k : Matrix (Fin p_k) (Fin p) ℝ)
    (H₁ H₂ : Matrix (Fin p) (Fin p) ℝ) :
    layerHessian E_k (H₁ + H₂) = layerHessian E_k H₁ + layerHessian E_k H₂ := by
  simp [layerHessian_def, Matrix.mul_add, Matrix.add_mul]

@[simp, grind =]
lemma layerHessian_smul {p_k p : ℕ} (E_k : Matrix (Fin p_k) (Fin p) ℝ) (c : ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) :
    layerHessian E_k (c • H) = c • layerHessian E_k H := by
  simp [layerHessian_def, Matrix.mul_smul, Matrix.smul_mul]

lemma transpose_layerHessian {p_k p : ℕ} (E_k : Matrix (Fin p_k) (Fin p) ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) :
    (layerHessian E_k H)ᵀ = layerHessian E_k Hᵀ := by
  simp [layerHessian_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Symmetry preservation: if `H` is symmetric (`IsHermitian`), then `layerHessian E_k H` is
symmetric. -/
theorem isHermitian_layerHessian {p_k p : ℕ} (E_k : Matrix (Fin p_k) (Fin p) ℝ)
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsHermitian) :
    (layerHessian E_k H).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_layerHessian]
  have hHt : Hᵀ = H := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
  rw [hHt]

lemma dotProduct_mulVec_layerHessian {p_k p : ℕ} (E_k : Matrix (Fin p_k) (Fin p) ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) (d : Fin p_k → ℝ) :
    dotProduct d (layerHessian E_k H *ᵥ d) = dotProduct (E_kᵀ *ᵥ d) (H *ᵥ (E_kᵀ *ᵥ d)) := by
  rw [layerHessian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Positive semidefiniteness preservation under layer restriction. -/
theorem posSemidef_layerHessian {p_k p : ℕ} (E_k : Matrix (Fin p_k) (Fin p) ℝ)
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosSemidef) :
    (layerHessian E_k H).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_layerHessian E_k hH.isHermitian, fun d ↦ ?_⟩
  simp only [star_trivial, dotProduct_mulVec_layerHessian]
  simpa using hH.dotProduct_mulVec_nonneg (E_kᵀ *ᵥ d)

/-- Positive definiteness preservation under injective coordinate selection. -/
theorem posDef_layerHessian_coordSelectMatrix {p_k p : ℕ} (ι : Fin p_k ↪ Fin p)
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.PosDef) :
    (layerHessian (coordSelectMatrix ι) H).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_layerHessian (coordSelectMatrix ι) hH.isHermitian, fun d hd ↦ ?_⟩
  simp only [star_trivial, dotProduct_mulVec_layerHessian]
  have hne : (coordSelectMatrix ι)ᵀ *ᵥ d ≠ 0 := by
    intro hz
    exact hd ((transpose_coordSelectMatrix_mulVec_inj ι) (by simpa using hz))
  simpa using hH.dotProduct_mulVec_pos hne

lemma transpose_tikhonovSurrogate {p_k : ℕ} (H_kk : Matrix (Fin p_k) (Fin p_k) ℝ) (τ : ℝ) :
    (tikhonovSurrogate H_kk τ)ᵀ = tikhonovSurrogate H_kkᵀ τ := by simp [tikhonovSurrogate_def]

/-- Symmetry preservation for the Tikhonov-regularized surrogate. -/
theorem isHermitian_tikhonovSurrogate {p_k : ℕ} {H_kk : Matrix (Fin p_k) (Fin p_k) ℝ}
    (hH : H_kk.IsHermitian) (τ : ℝ) :
    (tikhonovSurrogate H_kk τ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_tikhonovSurrogate]
  have hHt : H_kkᵀ = H_kk := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
  rw [hHt]

lemma dotProduct_mulVec_tikhonovSurrogate {p_k : ℕ} (H_kk : Matrix (Fin p_k) (Fin p_k) ℝ)
    (τ : ℝ) (d : Fin p_k → ℝ) :
    dotProduct d (tikhonovSurrogate H_kk τ *ᵥ d) =
      dotProduct d (H_kk *ᵥ d) + τ * ‖WithLp.toLp 2 d‖ ^ 2 := by
  rw [tikhonovSurrogate_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, sq]

/-- Positive definiteness of the Tikhonov surrogate `H_kk + τ • 1` whenever `H_kk` is positive
semidefinite and `τ > 0`. -/
theorem posDef_tikhonovSurrogate_of_posSemidef {p_k : ℕ}
    {H_kk : Matrix (Fin p_k) (Fin p_k) ℝ} (hH : H_kk.PosSemidef) {τ : ℝ} (hτ : 0 < τ) :
    (tikhonovSurrogate H_kk τ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_tikhonovSurrogate hH.isHermitian τ, fun d hd ↦ ?_⟩
  simp only [star_trivial, dotProduct_mulVec_tikhonovSurrogate]
  have hquad : 0 ≤ dotProduct d (H_kk *ᵥ d) := by simpa using hH.dotProduct_mulVec_nonneg d
  have hnorm_pos : 0 < ‖WithLp.toLp 2 d‖ := by
    rw [norm_pos_iff]
    intro hz
    exact hd (congrArg WithLp.ofLp hz)
  have hreg : 0 < τ * ‖WithLp.toLp 2 d‖ ^ 2 := mul_pos hτ (sq_pos_of_pos hnorm_pos)
  linarith

@[simp, grind =]
lemma layerQuadModel_zero_grad {p_k : ℕ} (H_kk : Matrix (Fin p_k) (Fin p_k) ℝ)
    (d : Fin p_k → ℝ) :
    layerQuadModel 0 H_kk d = (1 / 2 : ℝ) * dotProduct d (H_kk *ᵥ d) := by
  simp [layerQuadModel_def]

@[simp, grind =]
lemma layerQuadModel_zero_mat {p_k : ℕ} (g_k d : Fin p_k → ℝ) :
    layerQuadModel g_k 0 d = dotProduct g_k d := by simp [layerQuadModel_def]

lemma layerQuadModel_eq_trQuadModel {p_k : ℕ} (g_k : Fin p_k → ℝ)
    (H_kk : Matrix (Fin p_k) (Fin p_k) ℝ) (d : Fin p_k → ℝ) :
    layerQuadModel g_k H_kk d = Optimization.trQuadModel H_kk g_k d :=
  (Optimization.trQuadModel_def H_kk g_k d).symm

/-- Restricting the global second-order quadratic model to `Δ = E_kᵀ *ᵥ d` yields the
unregularized layer-restricted quadratic model `layerQuadModel (layerGrad E_k g)
(layerHessian E_k H) d` (Section 2.2). -/
lemma layerQuadModel_eq_global_quadratic {p_k p : ℕ}
    (E_k : Matrix (Fin p_k) (Fin p) ℝ) (g : Fin p → ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) (d : Fin p_k → ℝ) :
    dotProduct g (E_kᵀ *ᵥ d) + (1 / 2 : ℝ) * dotProduct (E_kᵀ *ᵥ d) (H *ᵥ (E_kᵀ *ᵥ d)) =
      layerQuadModel (layerGrad E_k g) (layerHessian E_k H) d := by
  rw [layerQuadModel_def, layerGrad_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, ← dotProduct_mulVec_layerHessian]

@[simp, grind =]
lemma regLayerQuadModel_zero_grad {p_k : ℕ} (H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ)
    (d : Fin p_k → ℝ) :
    regLayerQuadModel 0 H_tilde d = (1 / 2 : ℝ) * dotProduct d (H_tilde *ᵥ d) := by
  simp [regLayerQuadModel_def]

lemma regLayerQuadModel_eq_trQuadModel {p_k : ℕ} (g_k : Fin p_k → ℝ)
    (H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ) (d : Fin p_k → ℝ) :
    regLayerQuadModel g_k H_tilde d = Optimization.trQuadModel H_tilde g_k d :=
  (Optimization.trQuadModel_def H_tilde g_k d).symm

lemma regLayerQuadModel_tikhonovSurrogate {p_k : ℕ} (g_k : Fin p_k → ℝ)
    (H_kk : Matrix (Fin p_k) (Fin p_k) ℝ) (τ : ℝ) (d : Fin p_k → ℝ) :
    regLayerQuadModel g_k (tikhonovSurrogate H_kk τ) d =
      layerQuadModel g_k H_kk d + (τ / 2) * ‖WithLp.toLp 2 d‖ ^ 2 := by
  rw [regLayerQuadModel_def, dotProduct_mulVec_tikhonovSurrogate, layerQuadModel_def]
  ring

private lemma mulVec_nonsing_inv_of_posDef {p_k : ℕ}
    {H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ} (hH : H_tilde.PosDef) (v : Fin p_k → ℝ) :
    H_tilde *ᵥ (H_tilde⁻¹ *ᵥ v) = v := by
  have hdet : IsUnit H_tilde.det := hH.det_pos.ne'.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H_tilde hdet, Matrix.one_mulVec]

lemma mulVec_regLayerStep_of_posDef {p_k : ℕ}
    {H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ} (hH : H_tilde.PosDef) (g_k : Fin p_k → ℝ) :
    H_tilde *ᵥ regLayerStep H_tilde g_k = -g_k := by
  rw [regLayerStep_def, Matrix.mulVec_neg, mulVec_nonsing_inv_of_posDef hH]

lemma layerGain_eq_dotProduct_regLayerStep {p_k : ℕ}
    {H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ} (hH : H_tilde.PosDef) (g_k : Fin p_k → ℝ) :
    layerGain g_k H_tilde =
      dotProduct (regLayerStep H_tilde g_k) (H_tilde *ᵥ regLayerStep H_tilde g_k) := by
  rw [layerGain_def, regLayerStep_def, Matrix.mulVec_neg, mulVec_nonsing_inv_of_posDef hH,
    neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm]

/-- Layer-restricted optimum: when `H_tilde` is symmetric positive definite,
`d_k⋆ = regLayerStep H_tilde g_k` achieves minimum regularized quadratic value
`-(1 / 2) * layerGain g_k H_tilde`, is the unique global minimizer over `Fin p_k → ℝ`,
and `layerGain g_k H_tilde` is nonnegative (and strictly positive iff `g_k ≠ 0`). -/
theorem layer_restricted_optimum {p_k : ℕ} {H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ}
    (hH : H_tilde.PosDef) (g_k : Fin p_k → ℝ) :
    let d_star := regLayerStep H_tilde g_k
    regLayerQuadModel g_k H_tilde d_star = -(1 / 2 : ℝ) * layerGain g_k H_tilde ∧
      (∀ d : Fin p_k → ℝ,
        regLayerQuadModel g_k H_tilde d_star ≤ regLayerQuadModel g_k H_tilde d) ∧
      (∀ d : Fin p_k → ℝ, d ≠ d_star →
        regLayerQuadModel g_k H_tilde d_star < regLayerQuadModel g_k H_tilde d) ∧
      (∃! d : Fin p_k → ℝ, IsMinOn (regLayerQuadModel g_k H_tilde) Set.univ d) ∧
      0 ≤ layerGain g_k H_tilde ∧
      (0 < layerGain g_k H_tilde ↔ g_k ≠ 0) := by
  intro d_star
  have hstat : H_tilde *ᵥ d_star + g_k = 0 := by
    rw [mulVec_regLayerStep_of_posDef hH, neg_add_cancel]
  have hdiff : ∀ d : Fin p_k → ℝ,
      regLayerQuadModel g_k H_tilde d - regLayerQuadModel g_k H_tilde d_star =
        (1 / 2 : ℝ) * dotProduct (d - d_star) (H_tilde *ᵥ (d - d_star)) := by
    intro d
    rw [regLayerQuadModel_eq_trQuadModel, regLayerQuadModel_eq_trQuadModel,
      Optimization.trQuadModel_sub_eq_of_isHermitian hH.isHermitian g_k d_star d, hstat,
      zero_dotProduct, zero_add]
  have hval : regLayerQuadModel g_k H_tilde d_star = -(1 / 2 : ℝ) * layerGain g_k H_tilde := by
    have h0 := hdiff 0
    simp only [regLayerQuadModel_zero, zero_sub, Matrix.mulVec_neg, neg_dotProduct,
      dotProduct_neg, neg_neg] at h0
    rw [← layerGain_eq_dotProduct_regLayerStep hH g_k] at h0
    linarith
  have hle : ∀ d : Fin p_k → ℝ,
      regLayerQuadModel g_k H_tilde d_star ≤ regLayerQuadModel g_k H_tilde d := by
    intro d
    have hquad : 0 ≤ dotProduct (d - d_star) (H_tilde *ᵥ (d - d_star)) := by
      simpa using hH.posSemidef.dotProduct_mulVec_nonneg (d - d_star)
    linarith [hdiff d]
  have hlt : ∀ d : Fin p_k → ℝ, d ≠ d_star →
      regLayerQuadModel g_k H_tilde d_star < regLayerQuadModel g_k H_tilde d := by
    intro d hd
    have hquad : 0 < dotProduct (d - d_star) (H_tilde *ᵥ (d - d_star)) := by
      simpa using hH.dotProduct_mulVec_pos (sub_ne_zero.mpr hd)
    linarith [hdiff d]
  have huniq : ∃! d : Fin p_k → ℝ, IsMinOn (regLayerQuadModel g_k H_tilde) Set.univ d := by
    refine ⟨d_star, fun d _ ↦ hle d, fun d hd ↦ ?_⟩
    by_contra hne
    have h1 := hlt d hne
    have h2 : regLayerQuadModel g_k H_tilde d ≤ regLayerQuadModel g_k H_tilde d_star :=
      hd (Set.mem_univ d_star)
    linarith
  have hnn : 0 ≤ layerGain g_k H_tilde := by
    rw [layerGain_eq_dotProduct_regLayerStep hH g_k]
    simpa using hH.posSemidef.dotProduct_mulVec_nonneg d_star
  have hpos_iff : 0 < layerGain g_k H_tilde ↔ g_k ≠ 0 := by
    constructor
    · intro hpos hg0
      rw [hg0, layerGain_zero_grad] at hpos
      exact lt_irrefl 0 hpos
    · intro hg_ne
      have hd_ne : d_star ≠ 0 := by
        intro hd0
        have hm := mulVec_regLayerStep_of_posDef hH g_k
        change H_tilde *ᵥ d_star = -g_k at hm
        rw [hd0, Matrix.mulVec_zero] at hm
        exact hg_ne (neg_eq_zero.mp hm.symm)
      rw [layerGain_eq_dotProduct_regLayerStep hH g_k]
      simpa using hH.dotProduct_mulVec_pos hd_ne
  exact ⟨hval, hle, hlt, huniq, hnn, hpos_iff⟩

/-- Infimum formulation of Lemma 1: for symmetric positive definite
`H_tilde`, the global infimum of `regLayerQuadModel g_k H_tilde` over `Fin p_k → ℝ` equals
`-(1 / 2) * layerGain g_k H_tilde`. -/
theorem iInf_regLayerQuadModel_eq {p_k : ℕ} {H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ}
    (hH : H_tilde.PosDef) (g_k : Fin p_k → ℝ) :
    ⨅ d : Fin p_k → ℝ, regLayerQuadModel g_k H_tilde d =
      -(1 / 2 : ℝ) * layerGain g_k H_tilde := by
  obtain ⟨hval, hle, _⟩ := layer_restricted_optimum hH g_k
  refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun d ↦ hval ▸ hle d) fun w hw ↦ ?_
  exact ⟨regLayerStep H_tilde g_k, hval ▸ hw⟩

/-- Spectral lower bound `‖g_k‖₂² / λ_max(H_tilde) ≤ ζ_k²` (Section 2.2). -/
theorem norm_grad_sq_div_maxEigenvalue_le_layerGain {p_k : ℕ} [NeZero p_k]
    {H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ} (hH : H_tilde.PosDef) (g_k : Fin p_k → ℝ) :
    ‖WithLp.toLp 2 g_k‖ ^ 2 / hH.isHermitian.maxEigenvalue ≤ layerGain g_k H_tilde := by
  have h := hH.inv.isHermitian.minEigenvalue_mul_dotProduct_le g_k
  have hnorm : ‖WithLp.toLp 2 g_k‖ ^ 2 = g_k ⬝ᵥ g_k := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
  rwa [hH.minEigenvalue_inv, inv_mul_eq_div, ← hnorm, ← layerGain_def] at h

/-- Spectral upper bound `ζ_k² ≤ ‖g_k‖₂² / λ_min(H_tilde)` (Section 2.2). -/
theorem layerGain_le_norm_grad_sq_div_minEigenvalue {p_k : ℕ} [NeZero p_k]
    {H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ} (hH : H_tilde.PosDef) (g_k : Fin p_k → ℝ) :
    layerGain g_k H_tilde ≤ ‖WithLp.toLp 2 g_k‖ ^ 2 / hH.isHermitian.minEigenvalue := by
  have h := hH.inv.isHermitian.dotProduct_le_maxEigenvalue_mul g_k
  have hnorm : ‖WithLp.toLp 2 g_k‖ ^ 2 = g_k ⬝ᵥ g_k := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
  rwa [hH.maxEigenvalue_inv, inv_mul_eq_div, ← hnorm, ← layerGain_def] at h

end LayerGain

/-! ### Appendix B.3: Validity Under Surrogate Regularization -/

section SurrogateValidity

/-- Matrix representation of a continuous linear operator `T` on `EuclideanSpace ℝ (Fin p)`
in the standard orthonormal basis via `Matrix.toEuclideanLin.symm`. -/
@[expose]
noncomputable def hessianMatrix {p : ℕ}
    (T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin p) (n := Fin p)).symm
    (T : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p))

lemma hessianMatrix_def {p : ℕ}
    (T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
    hessianMatrix T =
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin p) (n := Fin p)).symm
        (T : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) := rfl

@[simp, grind =]
lemma hessianMatrix_toContinuousLinearMap {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    hessianMatrix (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) = A := by
  rw [hessianMatrix_def]
  exact Matrix.toEuclideanLin.symm_apply_apply A

lemma hessianMatrix_apply {p : ℕ}
    (T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    hessianMatrix T i j = (T (EuclideanSpace.single j 1)) i := by
  have h := DFunLike.congr_fun
    (Matrix.toEuclideanLin.apply_symm_apply
      (T : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)))
    (EuclideanSpace.single j 1)
  have hi := congrArg (fun w : EuclideanSpace ℝ (Fin p) ↦ w i) h
  simpa only [hessianMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply,
    PiLp.ofLp_single, Matrix.mulVec_single, op_smul_eq_smul, one_smul,
    Matrix.col_apply, ContinuousLinearMap.coe_coe] using hi

lemma mulVec_hessianMatrix {p : ℕ}
    (T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) (v : Fin p → ℝ) :
    hessianMatrix T *ᵥ v = WithLp.ofLp (T (WithLp.toLp 2 v)) := by
  have h := DFunLike.congr_fun
    (Matrix.toEuclideanLin.apply_symm_apply
      (T : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)))
    (WithLp.toLp 2 v)
  have h' := congrArg WithLp.ofLp h
  simpa only [hessianMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    ContinuousLinearMap.coe_coe] using h'

lemma inner_eq_dotProduct_hessianMatrix {p : ℕ}
    (T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, T v⟫_ℝ = dotProduct (WithLp.ofLp u) (hessianMatrix T *ᵥ WithLp.ofLp v) := by
  have hv : WithLp.toLp 2 (WithLp.ofLp v) = v := rfl
  rw [mulVec_hessianMatrix, hv, PiLp.inner_apply]
  simp [dotProduct, mul_comm]

private lemma inner_gradient_eq_dotProduct {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ Δ : EuclideanSpace ℝ (Fin p)) :
    ⟪gradient L θ, Δ⟫_ℝ = dotProduct (WithLp.ofLp (gradient L θ)) (WithLp.ofLp Δ) := by
  rw [PiLp.inner_apply]
  simp [dotProduct, mul_comm]

/-- Symmetry of the matrix representation of a symmetric continuous linear operator on
`EuclideanSpace ℝ (Fin p)`. -/
theorem isHermitian_hessianMatrix {p : ℕ}
    {T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hT : (T : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).IsSymmetric) :
    (hessianMatrix T).IsHermitian := by
  rw [hessianMatrix_def, ← Matrix.isSymmetric_toEuclideanLin_iff,
    Matrix.toEuclideanLin.apply_symm_apply]
  exact hT

/-- Layer-restricted gradient `E_k *ᵥ gradient L θ` at `θ`. -/
noncomputable abbrev layerGradAt {p_k p : ℕ} (ι : Fin p_k ↪ Fin p)
    (L : EuclideanSpace ℝ (Fin p) → ℝ) (θ : EuclideanSpace ℝ (Fin p)) : Fin p_k → ℝ :=
  layerGrad (coordSelectMatrix ι) (WithLp.ofLp (gradient L θ))

/-- Layer-restricted Tikhonov Hessian surrogate `E_k * H(θ) * E_kᵀ + τ • 1` at `θ`. -/
noncomputable abbrev layerSurrogateAt {p_k p : ℕ} (ι : Fin p_k ↪ Fin p)
    (L : EuclideanSpace ℝ (Fin p) → ℝ) (θ : EuclideanSpace ℝ (Fin p)) (τ : ℝ) :
    Matrix (Fin p_k) (Fin p_k) ℝ :=
  tikhonovSurrogate
    (layerHessian (coordSelectMatrix ι) (hessianMatrix (Optimization.gradHessian L θ))) τ

/-- Lifted regularized layer step `Δ_k⋆ = E_kᵀ *ᵥ regLayerStep (H_tilde_k(θ)) (g_k(θ))`
in `EuclideanSpace ℝ (Fin p)`. -/
noncomputable abbrev layerStepAt {p_k p : ℕ} (ι : Fin p_k ↪ Fin p)
    (L : EuclideanSpace ℝ (Fin p) → ℝ) (θ : EuclideanSpace ℝ (Fin p)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 ((coordSelectMatrix ι)ᵀ *ᵥ
    regLayerStep (layerSurrogateAt ι L θ τ) (layerGradAt ι L θ))

/-- Exact second-order quadratic decomposition along the lifted regularized layer step
`Δ_k⋆ = E_kᵀ *ᵥ d_k⋆`. -/
theorem surrogate_quadratic_decomposition {p_k p : ℕ} (ι : Fin p_k ↪ Fin p)
    (g : Fin p → ℝ) (H : Matrix (Fin p) (Fin p) ℝ) (τ : ℝ)
    (hH : (tikhonovSurrogate (layerHessian (coordSelectMatrix ι) H) τ).PosDef) :
    dotProduct g ((coordSelectMatrix ι)ᵀ *ᵥ
        regLayerStep (tikhonovSurrogate (layerHessian (coordSelectMatrix ι) H) τ)
          (layerGrad (coordSelectMatrix ι) g)) +
      (1 / 2 : ℝ) * dotProduct
        ((coordSelectMatrix ι)ᵀ *ᵥ
          regLayerStep (tikhonovSurrogate (layerHessian (coordSelectMatrix ι) H) τ)
            (layerGrad (coordSelectMatrix ι) g))
        (H *ᵥ ((coordSelectMatrix ι)ᵀ *ᵥ
          regLayerStep (tikhonovSurrogate (layerHessian (coordSelectMatrix ι) H) τ)
            (layerGrad (coordSelectMatrix ι) g))) =
      -(1 / 2 : ℝ) * layerGain (layerGrad (coordSelectMatrix ι) g)
          (tikhonovSurrogate (layerHessian (coordSelectMatrix ι) H) τ) -
        (τ / 2) * ‖WithLp.toLp 2 ((coordSelectMatrix ι)ᵀ *ᵥ
          regLayerStep (tikhonovSurrogate (layerHessian (coordSelectMatrix ι) H) τ)
            (layerGrad (coordSelectMatrix ι) g))‖ ^ 2 := by
  set E_k := coordSelectMatrix ι
  set g_k := layerGrad E_k g
  set H_kk := layerHessian E_k H
  set H_tilde := tikhonovSurrogate H_kk τ
  set d_star := regLayerStep H_tilde g_k
  have hg : dotProduct g (E_kᵀ *ᵥ d_star) = dotProduct g_k d_star := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      ← layerGrad_def]
  have hquad : dotProduct (E_kᵀ *ᵥ d_star) (H *ᵥ (E_kᵀ *ᵥ d_star)) =
      dotProduct d_star (H_kk *ᵥ d_star) :=
    (dotProduct_mulVec_layerHessian E_k H d_star).symm
  have hopt := (layer_restricted_optimum hH g_k).1
  change regLayerQuadModel g_k H_tilde d_star = -(1 / 2 : ℝ) * layerGain g_k H_tilde at hopt
  rw [regLayerQuadModel_tikhonovSurrogate, layerQuadModel_def] at hopt
  rw [hg, hquad, norm_transpose_mulVec_coordSelectMatrix]
  linarith

/-- Second-order Taylor expansion along the lifted regularized layer step `Δ_k⋆` with cubic
remainder bound `(M / 6) * ‖Δ_k⋆‖ ^ 3`. -/
theorem surrogate_true_decrease_taylor {p_k p : ℕ} (ι : Fin p_k ↪ Fin p)
    {Ω : Set (EuclideanSpace ℝ (Fin p))} {L : EuclideanSpace ℝ (Fin p) → ℝ}
    {θ : EuclideanSpace ℝ (Fin p)} {τ M : ℝ}
    (hΩ : Convex ℝ Ω) (hθ : θ ∈ Ω)
    (hH : (layerSurrogateAt ι L θ τ).PosDef)
    (hθΔ : θ + layerStepAt ι L θ τ ∈ Ω)
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ L (θ + t • layerStepAt ι L θ τ))
    (hgrad : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (gradient L) (θ + t • layerStepAt ι L θ τ))
    (hLip : ∀ y ∈ Ω, ∀ z ∈ Ω,
      ‖Optimization.gradHessian L y - Optimization.gradHessian L z‖ ≤ M * ‖y - z‖) :
    |L (θ + layerStepAt ι L θ τ) - L θ -
        (-(1 / 2 : ℝ) * layerGain (layerGradAt ι L θ) (layerSurrogateAt ι L θ τ) -
          (τ / 2) * ‖layerStepAt ι L θ τ‖ ^ 2)| ≤
      (M / 6) * ‖layerStepAt ι L θ τ‖ ^ 3 := by
  have htay := taylor_second_order_cubic_remainder hΩ hθ hθΔ hL hgrad hLip
  rw [inner_gradient_eq_dotProduct, inner_eq_dotProduct_hessianMatrix] at htay
  have hdec := surrogate_quadratic_decomposition ι (WithLp.ofLp (gradient L θ))
    (hessianMatrix (Optimization.gradHessian L θ)) τ hH
  change dotProduct (WithLp.ofLp (gradient L θ)) (WithLp.ofLp (layerStepAt ι L θ τ)) +
      (1 / 2 : ℝ) * dotProduct (WithLp.ofLp (layerStepAt ι L θ τ))
        (hessianMatrix (Optimization.gradHessian L θ) *ᵥ WithLp.ofLp (layerStepAt ι L θ τ)) =
    -(1 / 2 : ℝ) * layerGain (layerGradAt ι L θ) (layerSurrogateAt ι L θ τ) -
      (τ / 2) * ‖layerStepAt ι L θ τ‖ ^ 2 at hdec
  have hsub : L (θ + layerStepAt ι L θ τ) - L θ -
      (-(1 / 2 : ℝ) * layerGain (layerGradAt ι L θ) (layerSurrogateAt ι L θ τ) -
        (τ / 2) * ‖layerStepAt ι L θ τ‖ ^ 2) =
      L (θ + layerStepAt ι L θ τ) - L θ -
        dotProduct (WithLp.ofLp (gradient L θ)) (WithLp.ofLp (layerStepAt ι L θ τ)) -
        (1 / 2 : ℝ) * dotProduct (WithLp.ofLp (layerStepAt ι L θ τ))
          (hessianMatrix (Optimization.gradHessian L θ) *ᵥ
            WithLp.ofLp (layerStepAt ι L θ τ)) := by
    linarith
  rwa [hsub]

private lemma spectral_real_of_isHermitian {p_k : ℕ}
    {B : Matrix (Fin p_k) (Fin p_k) ℝ} (hB : B.IsHermitian) :
    (hB.eigenvectorUnitary : Matrix (Fin p_k) (Fin p_k) ℝ)ᵀ * hB.eigenvectorUnitary = 1 ∧
      B = hB.eigenvectorUnitary * Matrix.diagonal hB.eigenvalues *
        (hB.eigenvectorUnitary : Matrix (Fin p_k) (Fin p_k) ℝ)ᵀ := by
  let U : Matrix (Fin p_k) (Fin p_k) ℝ := hB.eigenvectorUnitary
  have hstar : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨?_, ?_⟩
  · have hmem := Unitary.coe_star_mul_self hB.eigenvectorUnitary
    simpa [U, hstar] using hmem
  · have hspec := hB.spectral_theorem
    simpa [U, hstar, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hspec

private lemma nonsing_inv_eq_spectral_of_posDef {p_k : ℕ}
    {H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ} (hH : H_tilde.PosDef) :
    H_tilde⁻¹ = (hH.isHermitian.eigenvectorUnitary : Matrix (Fin p_k) (Fin p_k) ℝ) *
      Matrix.diagonal (fun i ↦ (hH.isHermitian.eigenvalues i)⁻¹) *
      (hH.isHermitian.eigenvectorUnitary : Matrix (Fin p_k) (Fin p_k) ℝ)ᵀ := by
  let U : Matrix (Fin p_k) (Fin p_k) ℝ := hH.isHermitian.eigenvectorUnitary
  let β : Fin p_k → ℝ := hH.isHermitian.eigenvalues
  obtain ⟨hU, hspec⟩ := spectral_real_of_isHermitian hH.isHermitian
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hβ : ∀ i, 0 < β i := hH.eigenvalues_pos
  let H_inv : Matrix (Fin p_k) (Fin p_k) ℝ := U * Matrix.diagonal (fun i ↦ (β i)⁻¹) * Uᵀ
  have hmul : H_tilde * H_inv = 1 := by
    calc H_tilde * H_inv
        = (U * Matrix.diagonal β * Uᵀ) * (U * Matrix.diagonal (fun i ↦ (β i)⁻¹) * Uᵀ) := by
          rw [← hspec]
      _ = U * (Matrix.diagonal β * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (β i)⁻¹)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal β * Matrix.diagonal (fun i ↦ (β i)⁻¹)) * Uᵀ := by
          rw [hU, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i ↦ β i * (β i)⁻¹) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
      _ = U * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ := by
          congr 1; congr 2; ext i; exact mul_inv_cancel₀ (ne_of_gt (hβ i))
      _ = U * Uᵀ := by simp
      _ = 1 := hU'
  exact Matrix.inv_eq_right_inv hmul

/-- Spectral norm bound on the regularized layer step: if `H_tilde` is symmetric positive
definite and `0 < lam_min` bounds all eigenvalues of `H_tilde` from below, then
`‖WithLp.toLp 2 (regLayerStep H_tilde g_k)‖ ^ 2 ≤ (1 / lam_min) * layerGain g_k H_tilde`. -/
theorem norm_regLayerStep_sq_le_div_layerGain {p_k : ℕ}
    {H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ} (hH : H_tilde.PosDef)
    (g_k : Fin p_k → ℝ) {lam_min : ℝ} (hlam_pos : 0 < lam_min)
    (hlam_le : ∀ i : Fin p_k, lam_min ≤ hH.isHermitian.eigenvalues i) :
    ‖WithLp.toLp 2 (regLayerStep H_tilde g_k)‖ ^ 2 ≤
      (1 / lam_min) * layerGain g_k H_tilde := by
  obtain ⟨hU, _⟩ := spectral_real_of_isHermitian hH.isHermitian
  let U : Matrix (Fin p_k) (Fin p_k) ℝ := hH.isHermitian.eigenvectorUnitary
  let β : Fin p_k → ℝ := hH.isHermitian.eigenvalues
  let a : Fin p_k → ℝ := Uᵀ *ᵥ g_k
  have hinv : H_tilde⁻¹ = U * Matrix.diagonal (fun i ↦ (β i)⁻¹) * Uᵀ :=
    nonsing_inv_eq_spectral_of_posDef hH
  have hstep_eq : regLayerStep H_tilde g_k = Optimization.spectralTrStep U β a 0 := by
    rw [regLayerStep_def, Optimization.spectralTrStep_def, hinv, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    congr 2; ext i; rw [Matrix.mulVec_diagonal, add_zero, div_eq_inv_mul]
  have hnorm_sq : ‖WithLp.toLp 2 (regLayerStep H_tilde g_k)‖ ^ 2 =
      ∑ i : Fin p_k, (a i) ^ 2 / (β i) ^ 2 := by
    rw [hstep_eq, Optimization.norm_spectralTrStep_sq hU]; simp
  have hgain_eq : layerGain g_k H_tilde = ∑ i : Fin p_k, (a i) ^ 2 / β i := by
    rw [layerGain_def, hinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change dotProduct a (Matrix.diagonal (fun i ↦ (β i)⁻¹) *ᵥ a) = _
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hnorm_sq, hgain_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hβi : lam_min ≤ β i := hlam_le i
  have hβi_pos : 0 < β i := lt_of_lt_of_le hlam_pos hβi
  have hinv_le : 1 / β i ≤ 1 / lam_min := one_div_le_one_div_of_le hlam_pos hβi
  have hterm_nn : 0 ≤ (a i) ^ 2 / β i := div_nonneg (sq_nonneg _) (le_of_lt hβi_pos)
  calc (a i) ^ 2 / (β i) ^ 2
      = (1 / β i) * ((a i) ^ 2 / β i) := by ring
    _ ≤ (1 / lam_min) * ((a i) ^ 2 / β i) := mul_le_mul_of_nonneg_right hinv_le hterm_nn

/-- Spectral norm bound on the lifted regularized layer step `Δ_k⋆ = E_kᵀ *ᵥ d_k⋆`. -/
theorem norm_liftedRegLayerStep_sq_le_div_layerGain {p_k p : ℕ} (ι : Fin p_k ↪ Fin p)
    {H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ} (hH : H_tilde.PosDef)
    (g_k : Fin p_k → ℝ) {lam_min : ℝ} (hlam_pos : 0 < lam_min)
    (hlam_le : ∀ i : Fin p_k, lam_min ≤ hH.isHermitian.eigenvalues i) :
    ‖WithLp.toLp 2 ((coordSelectMatrix ι)ᵀ *ᵥ regLayerStep H_tilde g_k)‖ ^ 2 ≤
      (1 / lam_min) * layerGain g_k H_tilde := by
  rw [norm_transpose_mulVec_coordSelectMatrix]
  exact norm_regLayerStep_sq_le_div_layerGain hH g_k hlam_pos hlam_le

/-- Regularization bias bound: for `Δ_k⋆ = E_kᵀ *ᵥ regLayerStep H_tilde g_k` with `0 ≤ τ` and
`0 < lam_min` bounding all eigenvalues of `H_tilde` from below,
`(τ / 2) * ‖Δ_k⋆‖ ^ 2 ≤ (τ / (2 * lam_min)) * layerGain g_k H_tilde`. -/
theorem surrogate_bias_bound {p_k p : ℕ} (ι : Fin p_k ↪ Fin p)
    {H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ} (hH : H_tilde.PosDef)
    (g_k : Fin p_k → ℝ) {τ lam_min : ℝ} (hτ : 0 ≤ τ) (hlam_pos : 0 < lam_min)
    (hlam_le : ∀ i : Fin p_k, lam_min ≤ hH.isHermitian.eigenvalues i) :
    (τ / 2) * ‖WithLp.toLp 2 ((coordSelectMatrix ι)ᵀ *ᵥ regLayerStep H_tilde g_k)‖ ^ 2 ≤
      (τ / (2 * lam_min)) * layerGain g_k H_tilde := by
  have hstep := norm_liftedRegLayerStep_sq_le_div_layerGain ι hH g_k hlam_pos hlam_le
  have hmul := mul_le_mul_of_nonneg_left hstep (div_nonneg hτ zero_le_two)
  exact hmul.trans_eq (by ring)

/-- Lower bound on true objective change under Tikhonov regularization: `-(1 / 2) *
(1 + τ / lam_min) * layerGain g_k H_tilde - (M / 6) * ‖Δ_k⋆‖ ^ 3 ≤ L (θ + Δ_k⋆) - L θ`. -/
theorem surrogate_true_decrease_lower_bound {p_k p : ℕ} (ι : Fin p_k ↪ Fin p)
    {Ω : Set (EuclideanSpace ℝ (Fin p))} {L : EuclideanSpace ℝ (Fin p) → ℝ}
    {θ : EuclideanSpace ℝ (Fin p)} {τ M lam_min : ℝ}
    (hΩ : Convex ℝ Ω) (hθ : θ ∈ Ω) (hτ : 0 ≤ τ) (hlam_pos : 0 < lam_min)
    (hH : (layerSurrogateAt ι L θ τ).PosDef)
    (hlam_le : ∀ i : Fin p_k, lam_min ≤ hH.isHermitian.eigenvalues i)
    (hθΔ : θ + layerStepAt ι L θ τ ∈ Ω)
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ L (θ + t • layerStepAt ι L θ τ))
    (hgrad : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (gradient L) (θ + t • layerStepAt ι L θ τ))
    (hLip : ∀ y ∈ Ω, ∀ z ∈ Ω,
      ‖Optimization.gradHessian L y - Optimization.gradHessian L z‖ ≤ M * ‖y - z‖) :
    -(1 / 2 : ℝ) * (1 + τ / lam_min) * layerGain (layerGradAt ι L θ) (layerSurrogateAt ι L θ τ) -
      (M / 6) * ‖layerStepAt ι L θ τ‖ ^ 3 ≤ L (θ + layerStepAt ι L θ τ) - L θ := by
  have htay := (abs_sub_le_iff.mp
    (surrogate_true_decrease_taylor ι hΩ hθ hH hθΔ hL hgrad hLip)).2
  have hbias := surrogate_bias_bound ι hH (layerGradAt ι L θ) hτ hlam_pos hlam_le
  have hid : -(1 / 2 : ℝ) * (1 + τ / lam_min) *
      layerGain (layerGradAt ι L θ) (layerSurrogateAt ι L θ τ) =
      -(1 / 2 : ℝ) * layerGain (layerGradAt ι L θ) (layerSurrogateAt ι L θ τ) -
      (τ / (2 * lam_min)) * layerGain (layerGradAt ι L θ) (layerSurrogateAt ι L θ τ) := by
    ring
  linarith

/-- Upper bound on true objective change under Tikhonov regularization:
`L (θ + Δ_k⋆) - L θ ≤ -(1 / 2) * layerGain g_k H_tilde + (M / 6) * ‖Δ_k⋆‖ ^ 3`. -/
theorem surrogate_true_decrease_upper_bound {p_k p : ℕ} (ι : Fin p_k ↪ Fin p)
    {Ω : Set (EuclideanSpace ℝ (Fin p))} {L : EuclideanSpace ℝ (Fin p) → ℝ}
    {θ : EuclideanSpace ℝ (Fin p)} {τ M : ℝ}
    (hΩ : Convex ℝ Ω) (hθ : θ ∈ Ω) (hτ : 0 ≤ τ)
    (hH : (layerSurrogateAt ι L θ τ).PosDef)
    (hθΔ : θ + layerStepAt ι L θ τ ∈ Ω)
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ L (θ + t • layerStepAt ι L θ τ))
    (hgrad : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (gradient L) (θ + t • layerStepAt ι L θ τ))
    (hLip : ∀ y ∈ Ω, ∀ z ∈ Ω,
      ‖Optimization.gradHessian L y - Optimization.gradHessian L z‖ ≤ M * ‖y - z‖) :
    L (θ + layerStepAt ι L θ τ) - L θ ≤
      -(1 / 2 : ℝ) * layerGain (layerGradAt ι L θ) (layerSurrogateAt ι L θ τ) +
      (M / 6) * ‖layerStepAt ι L θ τ‖ ^ 3 := by
  have htay := (abs_sub_le_iff.mp
    (surrogate_true_decrease_taylor ι hΩ hθ hH hθΔ hL hgrad hLip)).1
  have hreg_nn : 0 ≤ (τ / 2) * ‖layerStepAt ι L θ τ‖ ^ 2 :=
    mul_nonneg (div_nonneg hτ zero_le_two) (sq_nonneg _)
  linarith

/-- Eigenvalue lower bound for Tikhonov surrogates: when `H_kk` is positive semidefinite, every
eigenvalue of `tikhonovSurrogate H_kk τ = H_kk + τ • 1` is at least `τ`. -/
theorem eigenvalue_tikhonovSurrogate_ge {p_k : ℕ}
    {H_kk : Matrix (Fin p_k) (Fin p_k) ℝ} (hH : H_kk.PosSemidef) (τ : ℝ) (i : Fin p_k) :
    τ ≤ (isHermitian_tikhonovSurrogate hH.isHermitian τ).eigenvalues i := by
  have hHerm := isHermitian_tikhonovSurrogate hH.isHermitian τ
  obtain ⟨hU, hspec⟩ := spectral_real_of_isHermitian hHerm
  let U : Matrix (Fin p_k) (Fin p_k) ℝ := hHerm.eigenvectorUnitary
  let v : Fin p_k → ℝ := U *ᵥ Pi.single i (1 : ℝ)
  have hUtv : Uᵀ *ᵥ v = Pi.single i (1 : ℝ) := by
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hvv : dotProduct v v = 1 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUtv]; simp
  have hspec_v : dotProduct v (tikhonovSurrogate H_kk τ *ᵥ v) = hHerm.eigenvalues i := by
    calc dotProduct v (tikhonovSurrogate H_kk τ *ᵥ v)
        = dotProduct v ((U * Matrix.diagonal hHerm.eigenvalues * Uᵀ) *ᵥ v) := by
          conv_lhs => rw [hspec]
      _ = dotProduct v (U *ᵥ (Matrix.diagonal hHerm.eigenvalues *ᵥ (Uᵀ *ᵥ v))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct (Uᵀ *ᵥ v) (Matrix.diagonal hHerm.eigenvalues *ᵥ (Uᵀ *ᵥ v)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct (Pi.single i (1 : ℝ))
            (Matrix.diagonal hHerm.eigenvalues *ᵥ Pi.single i (1 : ℝ)) := by
          rw [hUtv]
      _ = hHerm.eigenvalues i := by simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
  have hsurr_v : dotProduct v (tikhonovSurrogate H_kk τ *ᵥ v) =
      dotProduct v (H_kk *ᵥ v) + τ := by
    rw [tikhonovSurrogate_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hvv, mul_one]
  have hquad : 0 ≤ dotProduct v (H_kk *ᵥ v) := by simpa using hH.dotProduct_mulVec_nonneg v
  linarith

/-- Relative regularization ratio `τ / λ_i ≤ 1` for every eigenvalue `λ_i` of
`tikhonovSurrogate H_kk τ` when `H_kk` is positive semidefinite and `τ > 0`. -/
theorem div_eigenvalue_tikhonovSurrogate_le_one {p_k : ℕ}
    {H_kk : Matrix (Fin p_k) (Fin p_k) ℝ} (hH : H_kk.PosSemidef) {τ : ℝ} (hτ : 0 < τ)
    (i : Fin p_k) :
    τ / (isHermitian_tikhonovSurrogate hH.isHermitian τ).eigenvalues i ≤ 1 := by
  have hge := eigenvalue_tikhonovSurrogate_ge hH τ i
  exact div_le_one_of_le₀ hge (le_trans (le_of_lt hτ) hge)

/-- Minimum eigenvalue bound `τ ≤ λ_min(H_kk + τ • 1)` for positive semidefinite `H_kk`. -/
theorem minEigenvalue_tikhonovSurrogate_ge {p_k : ℕ} [NeZero p_k]
    {H_kk : Matrix (Fin p_k) (Fin p_k) ℝ} (hH : H_kk.PosSemidef) (τ : ℝ) :
    τ ≤ (isHermitian_tikhonovSurrogate hH.isHermitian τ).minEigenvalue := by
  obtain ⟨i, hi⟩ :=
    (isHermitian_tikhonovSurrogate hH.isHermitian τ).isLeast_range_eigenvalues_minEigenvalue.1
  rw [← hi]
  exact eigenvalue_tikhonovSurrogate_ge hH τ i

/-- Relative regularization ratio bound `τ / λ_min(H_kk + τ • 1) ≤ 1` for positive
semidefinite `H_kk` and `τ > 0`. -/
theorem div_minEigenvalue_tikhonovSurrogate_le_one {p_k : ℕ} [NeZero p_k]
    {H_kk : Matrix (Fin p_k) (Fin p_k) ℝ} (hH : H_kk.PosSemidef) {τ : ℝ} (hτ : 0 < τ) :
    τ / (isHermitian_tikhonovSurrogate hH.isHermitian τ).minEigenvalue ≤ 1 := by
  have hge := minEigenvalue_tikhonovSurrogate_ge hH τ
  exact div_le_one_of_le₀ hge (le_trans (le_of_lt hτ) hge)

/-- Relative regularization ratio membership `τ / λ_min(H_kk + τ • 1) ∈ (0, 1]` for positive
semidefinite `H_kk` and `τ > 0` (Appendix B.3). -/
theorem div_minEigenvalue_tikhonovSurrogate_mem_Ioc {p_k : ℕ} [NeZero p_k]
    {H_kk : Matrix (Fin p_k) (Fin p_k) ℝ} (hH : H_kk.PosSemidef) {τ : ℝ} (hτ : 0 < τ) :
    τ / (isHermitian_tikhonovSurrogate hH.isHermitian τ).minEigenvalue ∈ Set.Ioc 0 1 :=
  ⟨div_pos hτ (lt_of_lt_of_le hτ (minEigenvalue_tikhonovSurrogate_ge hH τ)),
    div_minEigenvalue_tikhonovSurrogate_le_one hH hτ⟩

/-- Preservation of layer ranking under Tikhonov regularization: if layer `j` has strictly
larger curvature gain than `(1 + ε)` times layer `k`'s gain plus the cubic Taylor remainder
margin (where `τ / lam_min ≤ ε` on layer `k`), then updating layer `j` achieves strictly lower
objective value than updating layer `k`. -/
theorem surrogate_ranking_preserved {p_j p_k p : ℕ}
    (ι_j : Fin p_j ↪ Fin p) (ι_k : Fin p_k ↪ Fin p)
    {Ω : Set (EuclideanSpace ℝ (Fin p))} {L : EuclideanSpace ℝ (Fin p) → ℝ}
    {θ : EuclideanSpace ℝ (Fin p)} {τ M lam_min ε : ℝ}
    (hΩ : Convex ℝ Ω) (hθ : θ ∈ Ω)
    (hLip : ∀ y ∈ Ω, ∀ z ∈ Ω,
      ‖Optimization.gradHessian L y - Optimization.gradHessian L z‖ ≤ M * ‖y - z‖)
    (hτ : 0 ≤ τ) (hlam_pos : 0 < lam_min) (hε : τ / lam_min ≤ ε)
    (hHj : (layerSurrogateAt ι_j L θ τ).PosDef)
    (hHk : (layerSurrogateAt ι_k L θ τ).PosDef)
    (hlam_le : ∀ i : Fin p_k, lam_min ≤ hHk.isHermitian.eigenvalues i)
    (hθΔj : θ + layerStepAt ι_j L θ τ ∈ Ω)
    (hθΔk : θ + layerStepAt ι_k L θ τ ∈ Ω)
    (hLj : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ L (θ + t • layerStepAt ι_j L θ τ))
    (hgradj : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (gradient L) (θ + t • layerStepAt ι_j L θ τ))
    (hLk : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ L (θ + t • layerStepAt ι_k L θ τ))
    (hgradk : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (gradient L) (θ + t • layerStepAt ι_k L θ τ))
    (hgap : (1 + ε) * layerGain (layerGradAt ι_k L θ) (layerSurrogateAt ι_k L θ τ) +
      (M / 3) * (‖layerStepAt ι_j L θ τ‖ ^ 3 + ‖layerStepAt ι_k L θ τ‖ ^ 3) <
      layerGain (layerGradAt ι_j L θ) (layerSurrogateAt ι_j L θ τ)) :
    L (θ + layerStepAt ι_j L θ τ) < L (θ + layerStepAt ι_k L θ τ) := by
  have hub := surrogate_true_decrease_upper_bound ι_j hΩ hθ hτ hHj hθΔj hLj hgradj hLip
  have hlb := surrogate_true_decrease_lower_bound ι_k hΩ hθ hτ hlam_pos hHk hlam_le hθΔk hLk
    hgradk hLip
  have hgain_nn : 0 ≤ layerGain (layerGradAt ι_k L θ) (layerSurrogateAt ι_k L θ τ) :=
    (layer_restricted_optimum hHk (layerGradAt ι_k L θ)).2.2.2.2.1
  have htau_le : (1 + τ / lam_min) * layerGain (layerGradAt ι_k L θ) (layerSurrogateAt ι_k L θ τ) ≤
      (1 + ε) * layerGain (layerGradAt ι_k L θ) (layerSurrogateAt ι_k L θ τ) :=
    mul_le_mul_of_nonneg_right (by linarith) hgain_nn
  linarith

/-- Specialization of `surrogate_ranking_preserved` instantiating `lam_min` to the minimum
eigenvalue `hHk.isHermitian.minEigenvalue` when `0 < p_k` (Appendix B.3). -/
theorem surrogate_ranking_preserved_of_minEigenvalue {p_j p_k p : ℕ} [NeZero p_k]
    (ι_j : Fin p_j ↪ Fin p) (ι_k : Fin p_k ↪ Fin p)
    {Ω : Set (EuclideanSpace ℝ (Fin p))} {L : EuclideanSpace ℝ (Fin p) → ℝ}
    {θ : EuclideanSpace ℝ (Fin p)} {τ M ε : ℝ}
    (hΩ : Convex ℝ Ω) (hθ : θ ∈ Ω)
    (hLip : ∀ y ∈ Ω, ∀ z ∈ Ω,
      ‖Optimization.gradHessian L y - Optimization.gradHessian L z‖ ≤ M * ‖y - z‖)
    (hτ : 0 ≤ τ)
    (hHj : (layerSurrogateAt ι_j L θ τ).PosDef)
    (hHk : (layerSurrogateAt ι_k L θ τ).PosDef)
    (hε : τ / hHk.isHermitian.minEigenvalue ≤ ε)
    (hθΔj : θ + layerStepAt ι_j L θ τ ∈ Ω)
    (hθΔk : θ + layerStepAt ι_k L θ τ ∈ Ω)
    (hLj : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ L (θ + t • layerStepAt ι_j L θ τ))
    (hgradj : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (gradient L) (θ + t • layerStepAt ι_j L θ τ))
    (hLk : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ L (θ + t • layerStepAt ι_k L θ τ))
    (hgradk : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (gradient L) (θ + t • layerStepAt ι_k L θ τ))
    (hgap : (1 + ε) * layerGain (layerGradAt ι_k L θ) (layerSurrogateAt ι_k L θ τ) +
      (M / 3) * (‖layerStepAt ι_j L θ τ‖ ^ 3 + ‖layerStepAt ι_k L θ τ‖ ^ 3) <
      layerGain (layerGradAt ι_j L θ) (layerSurrogateAt ι_j L θ τ)) :
    L (θ + layerStepAt ι_j L θ τ) < L (θ + layerStepAt ι_k L θ τ) :=
  surrogate_ranking_preserved ι_j ι_k hΩ hθ hLip hτ hHk.minEigenvalue_pos hε hHj hHk
    hHk.isHermitian.minEigenvalue_le_eigenvalues hθΔj hθΔk hLj hgradj hLk hgradk hgap

/-- Ranking preservation for positive semidefinite layer Hessians under positive Tikhonov
damping `0 < τ`: derives positive definiteness of both layer surrogates and instantiates
`lam_min` to `(isHermitian_tikhonovSurrogate hHk.isHermitian τ).minEigenvalue` (Appendix B.3). -/
theorem surrogate_ranking_preserved_of_posSemidef {p_j p_k p : ℕ} [NeZero p_k]
    (ι_j : Fin p_j ↪ Fin p) (ι_k : Fin p_k ↪ Fin p)
    {Ω : Set (EuclideanSpace ℝ (Fin p))} {L : EuclideanSpace ℝ (Fin p) → ℝ}
    {θ : EuclideanSpace ℝ (Fin p)} {τ M ε : ℝ}
    (hΩ : Convex ℝ Ω) (hθ : θ ∈ Ω)
    (hLip : ∀ y ∈ Ω, ∀ z ∈ Ω,
      ‖Optimization.gradHessian L y - Optimization.gradHessian L z‖ ≤ M * ‖y - z‖)
    (hτ : 0 < τ)
    (hHj : (layerHessian (coordSelectMatrix ι_j)
      (hessianMatrix (Optimization.gradHessian L θ))).PosSemidef)
    (hHk : (layerHessian (coordSelectMatrix ι_k)
      (hessianMatrix (Optimization.gradHessian L θ))).PosSemidef)
    (hε : τ / (isHermitian_tikhonovSurrogate hHk.isHermitian τ).minEigenvalue ≤ ε)
    (hθΔj : θ + layerStepAt ι_j L θ τ ∈ Ω)
    (hθΔk : θ + layerStepAt ι_k L θ τ ∈ Ω)
    (hLj : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ L (θ + t • layerStepAt ι_j L θ τ))
    (hgradj : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (gradient L) (θ + t • layerStepAt ι_j L θ τ))
    (hLk : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ L (θ + t • layerStepAt ι_k L θ τ))
    (hgradk : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (gradient L) (θ + t • layerStepAt ι_k L θ τ))
    (hgap : (1 + ε) * layerGain (layerGradAt ι_k L θ) (layerSurrogateAt ι_k L θ τ) +
      (M / 3) * (‖layerStepAt ι_j L θ τ‖ ^ 3 + ‖layerStepAt ι_k L θ τ‖ ^ 3) <
      layerGain (layerGradAt ι_j L θ) (layerSurrogateAt ι_j L θ τ)) :
    L (θ + layerStepAt ι_j L θ τ) < L (θ + layerStepAt ι_k L θ τ) := by
  have hHj_pd : (layerSurrogateAt ι_j L θ τ).PosDef :=
    posDef_tikhonovSurrogate_of_posSemidef hHj hτ
  have hHk_pd : (layerSurrogateAt ι_k L θ τ).PosDef :=
    posDef_tikhonovSurrogate_of_posSemidef hHk hτ
  have hε' : τ / hHk_pd.isHermitian.minEigenvalue ≤ ε := by
    simpa only [Matrix.IsHermitian.minEigenvalue_congr rfl hHk_pd.isHermitian
      (isHermitian_tikhonovSurrogate hHk.isHermitian τ)] using hε
  exact surrogate_ranking_preserved_of_minEigenvalue ι_j ι_k hΩ hθ hLip hτ.le hHj_pd hHk_pd hε'
    hθΔj hθΔk hLj hgradj hLk hgradk hgap

/-- Taylor-plus-damping error margin `(τ / 2) * ‖d‖ ^ 2 + (M / 6) * ‖d‖ ^ 3` (`Appendix B.3`). -/
@[expose]
noncomputable def surrogateErrorMargin {E : Type*} [NormedAddCommGroup E] (τ M : ℝ) (d : E) : ℝ :=
  (τ / 2) * ‖d‖ ^ 2 + (M / 6) * ‖d‖ ^ 3

lemma surrogateErrorMargin_def {E : Type*} [NormedAddCommGroup E] (τ M : ℝ) (d : E) :
    surrogateErrorMargin τ M d = (τ / 2) * ‖d‖ ^ 2 + (M / 6) * ‖d‖ ^ 3 := rfl

section

variable {p_j p_k p : ℕ} (ι_j : Fin p_j ↪ Fin p) (ι_k : Fin p_k ↪ Fin p)
  {Ω : Set (EuclideanSpace ℝ (Fin p))} {L : EuclideanSpace ℝ (Fin p) → ℝ}
  {θ : EuclideanSpace ℝ (Fin p)} {τ M : ℝ} (hΩ : Convex ℝ Ω) (hθ : θ ∈ Ω) (hLip : ∀ y ∈ Ω,
    ∀ z ∈ Ω, ‖Optimization.gradHessian L y - Optimization.gradHessian L z‖ ≤ M * ‖y - z‖)
  (hτ : 0 ≤ τ) (hHj : (layerSurrogateAt ι_j L θ τ).PosDef)
  (hHk : (layerSurrogateAt ι_k L θ τ).PosDef) (hθΔj : θ + layerStepAt ι_j L θ τ ∈ Ω)
  (hθΔk : θ + layerStepAt ι_k L θ τ ∈ Ω) (hLj : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ L
    (θ + t • layerStepAt ι_j L θ τ)) (hgradj : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ
    (gradient L) (θ + t • layerStepAt ι_j L θ τ)) (hLk : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    DifferentiableAt ℝ L (θ + t • layerStepAt ι_k L θ τ)) (hgradk : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    DifferentiableAt ℝ (gradient L) (θ + t • layerStepAt ι_k L θ τ))
include p_j p_k p ι_j ι_k Ω L θ τ M hΩ hθ hLip hτ hHj hHk hθΔj hθΔk hLj hgradj hLk hgradk

/-- Direct ranking preservation when `(1 / 2) * (ζ_j² - ζ_k²) > ε_j + ε_k` (`Appendix B.3`). -/
theorem surrogate_ranking_preserved_of_errorMargin
    (hgap : surrogateErrorMargin τ M
        (WithLp.toLp 2 (regLayerStep (layerSurrogateAt ι_j L θ τ) (layerGradAt ι_j L θ))) +
      surrogateErrorMargin τ M
        (WithLp.toLp 2 (regLayerStep (layerSurrogateAt ι_k L θ τ) (layerGradAt ι_k L θ))) <
      (1 / 2 : ℝ) * (layerGain (layerGradAt ι_j L θ) (layerSurrogateAt ι_j L θ τ) -
        layerGain (layerGradAt ι_k L θ) (layerSurrogateAt ι_k L θ τ))) :
    L (θ + layerStepAt ι_j L θ τ) < L (θ + layerStepAt ι_k L θ τ) := by
  have hj := surrogate_true_decrease_upper_bound ι_j hΩ hθ hτ hHj hθΔj hLj hgradj hLip
  have hk := (abs_sub_le_iff.mp (surrogate_true_decrease_taylor ι_k hΩ hθ hHk hθΔk hLk
    hgradk hLip)).2
  have hreg : 0 ≤ (τ / 2) * ‖layerStepAt ι_j L θ τ‖ ^ 2 := by positivity
  simp only [surrogateErrorMargin] at hgap
  rw [← norm_transpose_mulVec_coordSelectMatrix ι_j,
    ← norm_transpose_mulVec_coordSelectMatrix ι_k] at hgap
  linarith

/-- Symmetric ranking certification from `ε_j + ε_k < (1 / 2) * |ζ_j² - ζ_k²|` (`Appendix B.3`). -/
theorem surrogate_ranking_certified_of_abs_diff
    (hgap : surrogateErrorMargin τ M
        (WithLp.toLp 2 (regLayerStep (layerSurrogateAt ι_j L θ τ) (layerGradAt ι_j L θ))) +
      surrogateErrorMargin τ M
        (WithLp.toLp 2 (regLayerStep (layerSurrogateAt ι_k L θ τ) (layerGradAt ι_k L θ))) <
      (1 / 2 : ℝ) * |layerGain (layerGradAt ι_j L θ) (layerSurrogateAt ι_j L θ τ) -
        layerGain (layerGradAt ι_k L θ) (layerSurrogateAt ι_k L θ τ)|) :
    (layerGain (layerGradAt ι_k L θ) (layerSurrogateAt ι_k L θ τ) <
        layerGain (layerGradAt ι_j L θ) (layerSurrogateAt ι_j L θ τ) →
      L (θ + layerStepAt ι_j L θ τ) < L (θ + layerStepAt ι_k L θ τ)) ∧
    (layerGain (layerGradAt ι_j L θ) (layerSurrogateAt ι_j L θ τ) <
        layerGain (layerGradAt ι_k L θ) (layerSurrogateAt ι_k L θ τ) →
      L (θ + layerStepAt ι_k L θ τ) < L (θ + layerStepAt ι_j L θ τ)) :=
  ⟨fun h ↦ surrogate_ranking_preserved_of_errorMargin ι_j ι_k hΩ hθ hLip hτ hHj hHk hθΔj hθΔk
      hLj hgradj hLk hgradk (by rwa [abs_of_pos (sub_pos.mpr h)] at hgap),
    fun h ↦ surrogate_ranking_preserved_of_errorMargin ι_k ι_j hΩ hθ hLip hτ hHk hHj hθΔk hθΔj
      hLk hgradk hLj hgradj (by rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr h), add_comm] at hgap)⟩

end

end SurrogateValidity

/-! ### Layer Influence Scores -/

section LayerInfluence

/-- Global influence score `I(x_i) = -∑ j ∈ sVal, gVal j ⬝ᵥ (H⁻¹ *ᵥ gTrain i)` of training
sample `i` on the validation set `sVal`. -/
@[expose]
noncomputable def sampleInfluence {ι ι' : Type*} {p : ℕ}
    (gVal : ι' → Fin p → ℝ) (gTrain : ι → Fin p → ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) (sVal : Finset ι') (i : ι) : ℝ :=
  -∑ j ∈ sVal, dotProduct (gVal j) (H⁻¹ *ᵥ gTrain i)

lemma sampleInfluence_def {ι ι' : Type*} {p : ℕ}
    (gVal : ι' → Fin p → ℝ) (gTrain : ι → Fin p → ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) (sVal : Finset ι') (i : ι) :
    sampleInfluence gVal gTrain H sVal i =
      -∑ j ∈ sVal, dotProduct (gVal j) (H⁻¹ *ᵥ gTrain i) := rfl

@[simp, grind =]
lemma sampleInfluence_empty_val {ι ι' : Type*} {p : ℕ}
    (gVal : ι' → Fin p → ℝ) (gTrain : ι → Fin p → ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) (i : ι) :
    sampleInfluence gVal gTrain H ∅ i = 0 := by simp [sampleInfluence]

@[simp, grind =]
lemma sampleInfluence_singleton_val {ι ι' : Type*} {p : ℕ}
    (gVal : ι' → Fin p → ℝ) (gTrain : ι → Fin p → ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) (j : ι') (i : ι) :
    sampleInfluence gVal gTrain H {j} i = -dotProduct (gVal j) (H⁻¹ *ᵥ gTrain i) := by
  simp [sampleInfluence]

/-- Layer-restricted influence score `I^(k)(x_i) = -∑ j ∈ sVal, gVal_k j ⬝ᵥ (H_k⁻¹ *ᵥ gTrain_k i)`
of training sample `i` on the validation set `sVal`. -/
@[expose]
noncomputable def layerInfluence {ι ι' : Type*} {p_k : ℕ}
    (gVal : ι' → Fin p_k → ℝ) (gTrain : ι → Fin p_k → ℝ)
    (H_k : Matrix (Fin p_k) (Fin p_k) ℝ) (sVal : Finset ι') (i : ι) : ℝ :=
  -∑ j ∈ sVal, dotProduct (gVal j) (H_k⁻¹ *ᵥ gTrain i)

lemma layerInfluence_def {ι ι' : Type*} {p_k : ℕ}
    (gVal : ι' → Fin p_k → ℝ) (gTrain : ι → Fin p_k → ℝ)
    (H_k : Matrix (Fin p_k) (Fin p_k) ℝ) (sVal : Finset ι') (i : ι) :
    layerInfluence gVal gTrain H_k sVal i =
      -∑ j ∈ sVal, dotProduct (gVal j) (H_k⁻¹ *ᵥ gTrain i) := rfl

@[simp, grind =]
lemma layerInfluence_empty_val {ι ι' : Type*} {p_k : ℕ}
    (gVal : ι' → Fin p_k → ℝ) (gTrain : ι → Fin p_k → ℝ)
    (H_k : Matrix (Fin p_k) (Fin p_k) ℝ) (i : ι) :
    layerInfluence gVal gTrain H_k ∅ i = 0 := by simp [layerInfluence]

@[simp, grind =]
lemma layerInfluence_singleton_val {ι ι' : Type*} {p_k : ℕ}
    (gVal : ι' → Fin p_k → ℝ) (gTrain : ι → Fin p_k → ℝ)
    (H_k : Matrix (Fin p_k) (Fin p_k) ℝ) (j : ι') (i : ι) :
    layerInfluence gVal gTrain H_k {j} i = -dotProduct (gVal j) (H_k⁻¹ *ᵥ gTrain i) := by
  simp [layerInfluence]

private lemma sum_eq_card_smul_avg {ι : Type*} {m : ℕ} (s : Finset ι) (f : ι → Fin m → ℝ) :
    ∑ i ∈ s, f i = (s.card : ℝ) • ((1 / (s.card : ℝ)) • ∑ i ∈ s, f i) := by
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]; simp
  · have hne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
    rw [smul_smul, mul_one_div_cancel hne, one_smul]

/-- Summing layer influence scores over a training set `sTrain` connects the empirical
validation and training layer gradient averages to `layerGain`: when both averages equal `g_k`,
`∑ i ∈ sTrain, layerInfluence gVal gTrain H_tilde sVal i` equals
`-(sVal.card * sTrain.card) * layerGain g_k H_tilde`. -/
theorem sum_layerInfluence_eq_neg_mul_layerGain {ι ι' : Type*} {p_k : ℕ}
    (gVal : ι' → Fin p_k → ℝ) (gTrain : ι → Fin p_k → ℝ)
    (H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ) (sVal : Finset ι') (sTrain : Finset ι)
    {g_k : Fin p_k → ℝ}
    (hVal : (1 / (sVal.card : ℝ)) • ∑ j ∈ sVal, gVal j = g_k)
    (hTrain : (1 / (sTrain.card : ℝ)) • ∑ i ∈ sTrain, gTrain i = g_k) :
    ∑ i ∈ sTrain, layerInfluence gVal gTrain H_tilde sVal i =
      -((sVal.card : ℝ) * (sTrain.card : ℝ)) * layerGain g_k H_tilde := by
  have hsum_val : ∑ j ∈ sVal, gVal j = (sVal.card : ℝ) • g_k := by
    rw [sum_eq_card_smul_avg sVal gVal, hVal]
  have hsum_train : ∑ i ∈ sTrain, gTrain i = (sTrain.card : ℝ) • g_k := by
    rw [sum_eq_card_smul_avg sTrain gTrain, hTrain]
  calc ∑ i ∈ sTrain, layerInfluence gVal gTrain H_tilde sVal i
      = -∑ i ∈ sTrain, ∑ j ∈ sVal, dotProduct (gVal j) (H_tilde⁻¹ *ᵥ gTrain i) := by
        simp only [layerInfluence_def, Finset.sum_neg_distrib]
    _ = -∑ i ∈ sTrain, dotProduct (∑ j ∈ sVal, gVal j) (H_tilde⁻¹ *ᵥ gTrain i) := by
        simp only [sum_dotProduct]
    _ = -dotProduct (∑ j ∈ sVal, gVal j) (H_tilde⁻¹ *ᵥ ∑ i ∈ sTrain, gTrain i) := by
        rw [← dotProduct_sum, ← Matrix.mulVec_sum]
    _ = -((sVal.card : ℝ) * (sTrain.card : ℝ)) * layerGain g_k H_tilde := by
        rw [hsum_val, hsum_train, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, ← layerGain_def]
        ring

/-- When validation and training sets and per-sample layer gradients coincide (`sVal = s`,
`gVal = gTrain`), the total layer influence over `s` equals
`-(s.card : ℝ) ^ 2 * layerGain g_k H_tilde` for the empirical average gradient `g_k`. -/
theorem sum_layerInfluence_self_eq_neg_sq_mul_layerGain {ι : Type*} {p_k : ℕ}
    (gSample : ι → Fin p_k → ℝ) (H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ) (s : Finset ι) :
    ∑ i ∈ s, layerInfluence gSample gSample H_tilde s i =
      -((s.card : ℝ) ^ 2) *
        layerGain ((1 / (s.card : ℝ)) • ∑ i ∈ s, gSample i) H_tilde := by
  have h := sum_layerInfluence_eq_neg_mul_layerGain gSample gSample H_tilde s s rfl rfl
  simpa only [sq] using h

/-- Empirical-risk layer influence identity: for differentiable per-sample losses `loss i` on
`EuclideanSpace ℝ (Fin p)`, summing the layer influence of per-sample gradients over `s` equals
`-(s.card : ℝ) ^ 2` times the layer gain of the empirical risk gradient. -/
theorem sum_layerInfluence_empiricalRisk_eq {ι : Type*} {p_k p : ℕ}
    (E_k : Matrix (Fin p_k) (Fin p) ℝ) (loss : ι → EuclideanSpace ℝ (Fin p) → ℝ)
    (H_tilde : Matrix (Fin p_k) (Fin p_k) ℝ) (s : Finset ι) (θ : EuclideanSpace ℝ (Fin p))
    (hdiff : ∀ i ∈ s, DifferentiableAt ℝ (loss i) θ) :
    ∑ i ∈ s, layerInfluence
        (fun j ↦ layerGrad E_k (WithLp.ofLp (gradient (loss j) θ)))
        (fun i ↦ layerGrad E_k (WithLp.ofLp (gradient (loss i) θ)))
        H_tilde s i =
      -((s.card : ℝ) ^ 2) *
        layerGain (layerGrad E_k (WithLp.ofLp (gradient (empiricalRisk loss s) θ))) H_tilde := by
  have hsum_ofLp : WithLp.ofLp (∑ i ∈ s, gradient (loss i) θ) =
      ∑ i ∈ s, WithLp.ofLp (gradient (loss i) θ) := by ext r; simp [Finset.sum_apply]
  have havg : (1 / (s.card : ℝ)) • ∑ i ∈ s, layerGrad E_k (WithLp.ofLp (gradient (loss i) θ)) =
      layerGrad E_k (WithLp.ofLp (gradient (empiricalRisk loss s) θ)) := by
    simp only [gradient_empiricalRisk hdiff, layerGrad_def, WithLp.ofLp_smul, hsum_ofLp,
      Matrix.mulVec_smul, Matrix.mulVec_sum]
  exact (sum_layerInfluence_eq_neg_mul_layerGain _ _ H_tilde s s havg havg).trans (by rw [sq])

/-- Block-diagonal Hessian inverse decomposition of sample influence: when `H⁻¹` decomposes as
`∑ k : Fin K, (P.selectMatrix k)ᵀ * (H_block k)⁻¹ * P.selectMatrix k` across a `LayerPartition`,
the global sample influence equals the sum of the layer-restricted influence scores
(Section 2, `\label{eq:IF}` and `\label{eq:layerIF}`). -/
theorem sampleInfluence_eq_sum_layerInfluence_of_blockDiag {ι ι' : Type*} {p K : ℕ}
    (P : LayerPartition p K)
    (gVal : ι' → Fin p → ℝ) (gTrain : ι → Fin p → ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ)
    (H_block : ∀ k : Fin K, Matrix (Fin (P.blockDim k)) (Fin (P.blockDim k)) ℝ)
    (sVal : Finset ι') (i : ι)
    (hHinv : H⁻¹ = ∑ k : Fin K, (P.selectMatrix k)ᵀ * (H_block k)⁻¹ * P.selectMatrix k) :
    sampleInfluence gVal gTrain H sVal i =
      ∑ k : Fin K, layerInfluence
        (fun j ↦ layerGrad (P.selectMatrix k) (gVal j))
        (fun m ↦ layerGrad (P.selectMatrix k) (gTrain m))
        (H_block k) sVal i := by
  have hterm : ∀ j : ι',
      dotProduct (gVal j) (H⁻¹ *ᵥ gTrain i) =
        ∑ k : Fin K, dotProduct (layerGrad (P.selectMatrix k) (gVal j))
          ((H_block k)⁻¹ *ᵥ layerGrad (P.selectMatrix k) (gTrain i)) := by
    intro j
    rw [hHinv, sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      ← layerGrad_def (P.selectMatrix k) (gVal j),
      ← layerGrad_def (P.selectMatrix k) (gTrain i)]
  simp only [sampleInfluence_def, layerInfluence_def, hterm]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]

end LayerInfluence

/-! ### Non-Vacuity Benchmark Witness -/

section Witnesses

private lemma posDef_two_smul_one : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
  simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul, Fin.sum_univ_two]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]

private lemma witness_surrogate_entry_zero :
    tikhonovSurrogate
      (layerHessian ((LayerPartition.ofTwo 1 1).selectMatrix 0) ((2 : ℝ) • 1)) 1 =
      Matrix.of ![![(3 : ℝ)]] := by
  ext i j; fin_cases i; fin_cases j
  simp [tikhonovSurrogate_def, layerHessian_def, LayerPartition.selectMatrix_def]
  norm_num

private lemma witness_surrogate_entry_one :
    tikhonovSurrogate
      (layerHessian ((LayerPartition.ofTwo 1 1).selectMatrix 1) ((2 : ℝ) • 1)) 1 =
      Matrix.of ![![(3 : ℝ)]] := by
  ext i j; fin_cases i; fin_cases j
  simp [tikhonovSurrogate_def, layerHessian_def, LayerPartition.selectMatrix_def]
  norm_num

/-- Concrete two-layer benchmark witness on `Fin 2` (`p = 2`, `K = 2`, block dimensions `1` and
`1`, `g = ![4, 1]`, `H = 2 • 1`, `τ = 1`): verifies partition completeness, surrogate positive
definiteness, and exact layer gains `ζ_0² = 16 / 3 > 1 / 3 = ζ_1²`. -/
theorem two_layer_curvature_gain_witness :
    (∑ k : Fin 2, (LayerPartition.ofTwo 1 1).blockDim k = 2) ∧
      (tikhonovSurrogate
        (layerHessian ((LayerPartition.ofTwo 1 1).selectMatrix 0) ((2 : ℝ) • 1)) 1).PosDef ∧
      (tikhonovSurrogate
        (layerHessian ((LayerPartition.ofTwo 1 1).selectMatrix 1) ((2 : ℝ) • 1)) 1).PosDef ∧
      layerGain (layerGrad ((LayerPartition.ofTwo 1 1).selectMatrix 0) ![4, 1])
        (tikhonovSurrogate
          (layerHessian ((LayerPartition.ofTwo 1 1).selectMatrix 0) ((2 : ℝ) • 1)) 1) =
        16 / 3 ∧
      layerGain (layerGrad ((LayerPartition.ofTwo 1 1).selectMatrix 1) ![4, 1])
        (tikhonovSurrogate
          (layerHessian ((LayerPartition.ofTwo 1 1).selectMatrix 1) ((2 : ℝ) • 1)) 1) =
        1 / 3 := by
  have hH0_pd := posDef_tikhonovSurrogate_of_posSemidef
    (posSemidef_layerHessian ((LayerPartition.ofTwo 1 1).selectMatrix 0)
      posDef_two_smul_one.posSemidef) zero_lt_one
  have hH1_pd := posDef_tikhonovSurrogate_of_posSemidef
    (posSemidef_layerHessian ((LayerPartition.ofTwo 1 1).selectMatrix 1)
      posDef_two_smul_one.posSemidef) zero_lt_one
  have hinv_three : (Matrix.of ![![(3 : ℝ)]])⁻¹ = Matrix.of ![![(1 / 3 : ℝ)]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have he0 : ((LayerPartition.ofTwo 1 1).embedding 0) 0 = 0 := by
    change ((LayerPartition.ofTwo 1 1).embedding 0) (0 : Fin 1) = 0
    rw [LayerPartition.ofTwo_embedding_zero]; rfl
  have he1 : ((LayerPartition.ofTwo 1 1).embedding 1) 0 = 1 := by
    change ((LayerPartition.ofTwo 1 1).embedding 1) (0 : Fin 1) = 1
    rw [LayerPartition.ofTwo_embedding_one]; rfl
  refine ⟨(LayerPartition.ofTwo 1 1).sum_blockDim, hH0_pd, hH1_pd, ?_, ?_⟩
  · rw [layerGain_def, witness_surrogate_entry_zero, hinv_three]
    simp [LayerPartition.selectMatrix_def, dotProduct, Matrix.mulVec, he0]
    norm_num
  · rw [layerGain_def, witness_surrogate_entry_one, hinv_three]
    simp [LayerPartition.selectMatrix_def, dotProduct, Matrix.mulVec, he1]

end Witnesses

end Papers.arxiv_2603_00910
