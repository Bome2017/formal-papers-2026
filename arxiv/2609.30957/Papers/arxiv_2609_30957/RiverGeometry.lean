module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Zeyu Bian, Kaiyue Wen, Beining Wu,
   Siyu Chen, Tianhao Wang, Zhiyuan Li, "Towards Understanding Momentum Acceleration in
   River-Valley Loss Landscape", arXiv:2609.30957 (v1), https://arxiv.org/abs/2609.30957.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30957.RiverFlow
public import PaperLib.Analysis.Calculus.SecondOrderTaylor
public import PaperLib.Geometry.Manifold.Transversality.Basic
public import TauCeti.Geometry.Manifold.Flow.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# River Geometry, Tangent Projections, and Global Reference Flow

This module establishes the geometric properties of the river submanifold $\mathcal{M}$, the
variation of flat/sharp projections and the river projection $\Phi$, the global reference
gradient flow $x(t)$ on $\mathcal{M}$, and the reparametrization $S(t)$ satisfying
$x(S(t)) = \Phi(w_{\lfloor t \rfloor, t - \lfloor t \rfloor})$ for arXiv:2609.30957v1.

## Main declarations

- `Papers.arxiv_2609_30957.lem_change_of_projection_to_river`: $5\kappa\Vert u\Vert_2$ Jacobian
  approximation for $\nabla \Phi(w)$.
- `Papers.arxiv_2609_30957.norm_flatProj_sub_le_of_segment`,
  `Papers.arxiv_2609_30957.norm_sharpProj_sub_le_of_segment`,
  `Papers.arxiv_2609_30957.lem_change_sharp`,
  `Papers.arxiv_2609_30957.lem_change_sharp_of_grad_le`,
  `Papers.arxiv_2609_30957.lem_change_sharp_gd`: segment variation of $\mathbf{P}_{\mathrm{f}}$
  and $\mathbf{P}_{\mathrm{s}}$ along GD and GD-M interpolation intervals.
- `Papers.arxiv_2609_30957.isClosed_M`,
  `Papers.arxiv_2609_30957.sharpProj_tangent_norm_le`,
  `Papers.arxiv_2609_30957.norm_riverTangentProj_grad_ge`,
  `Papers.arxiv_2609_30957.lem_tangent_direction`: closedness of $\mathcal{M}$ and alignment
  of $\mathbf{P}_{\mathcal{M}}(w)\nabla L(w)$ with $\nabla L(w)$.
- `Papers.arxiv_2609_30957.lem_auxiliary_2`: Lipschitz bound on
  $\mathbf{P}_{\mathrm{f}}(w)\nabla L(w) - \nabla L(\Phi(w))$.
- `Papers.arxiv_2609_30957.refFlow`, `Papers.arxiv_2609_30957.exists_reparam_refFlow`,
  `Papers.arxiv_2609_30957.lem_tangent_vector_flat_direction`: global reference flow on
  $\mathcal{M}$, time reparametrization $S(t)$, and tangent velocity approximation.

## Source correspondence

- `tex/preliminaries.tex:73-82` (`eq: manifold parametrization`, reference flow $x(t)$)
- `tex/proof.tex:36-39` (`eq: x S t phi`, absolute reference-flow time coordinate $S(t)$)
- `tex/appendix/technical.tex:396-504` (`lem: change sharp`, `lem: tangent direction`,
  `lem: auxiliary 2`, `lem: tangent vector flat direction`,
  `lem: change of projection to the river`)

## Formalization Notes

- `lem: change of projection to the river` (`tex/appendix/technical.tex:497`) uses the repaired
  upper bound $5\kappa\Vert u\Vert_2$ (`Papers/arxiv_2609_30957/RiverFlow.lean`).
-/

public section

namespace Papers.arxiv_2609_30957

open Filter Function Manifold Metric Set TopologicalSpace
open scoped ContDiff Manifold NNReal RealInnerProductSpace Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Jacobian and Segment Variation of Projections -/

section ProjectionVariation

/-- Repaired `lem: change of projection to the river` (`tex/appendix/technical.tex:494-499`):
for `w` with `B(w, 2 g_max / γ) ⊆ U` and `‖P_s(w) ∇L(w)‖ < g_max`, the differential of
`riverProj R` at `w` approximates `flatProj R.v_d w` within `5 * κ * ‖u‖`. -/
theorem lem_change_of_projection_to_river {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U)
    (hws : ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (riverProj R) w u - flatProj R.v_d w u‖ ≤ 5 * R.κ * ‖u‖ :=
  norm_fderiv_riverProj_sub_flatProj_le R hwB hws u

/-- Segment variation bound for `flatProj R.v_d` on any segment contained in `R.U`. -/
theorem norm_flatProj_sub_le_of_segment {d : ℕ} (R : RiverValleyLandscape d)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (hseg : segment ℝ w₁ w₂ ⊆ R.U) :
    ‖flatProj R.v_d w₁ - flatProj R.v_d w₂‖ ≤ (R.κ * R.γ / (2 * R.g_max)) * ‖w₁ - w₂‖ :=
  (convex_segment w₁ w₂).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hx ↦ R.differentiableAt_flatProj (hseg hx))
    (fun _ hx ↦ R.norm_fderiv_flatProj_le (hseg hx))
    (right_mem_segment ℝ w₁ w₂) (left_mem_segment ℝ w₁ w₂)

/-- Segment variation bound for `flatProj R.v_d` in terms of `R.γ * R.κ / R.g_max`. -/
theorem norm_flatProj_sub_le_of_segment' {d : ℕ} (R : RiverValleyLandscape d)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (hseg : segment ℝ w₁ w₂ ⊆ R.U) :
    ‖flatProj R.v_d w₁ - flatProj R.v_d w₂‖ ≤ (R.γ * R.κ / R.g_max) * ‖w₁ - w₂‖ :=
  (norm_flatProj_sub_le_of_segment R hseg).trans (mul_le_mul_of_nonneg_right
    ((show R.κ * R.γ / (2 * R.g_max) = (R.γ * R.κ / R.g_max) / 2 by ring).trans_le
      (half_le_self (div_nonneg (mul_nonneg R.γ_pos.le R.κ_nonneg) R.g_max_pos.le)))
    (norm_nonneg _))

/-- Segment variation bound for `sharpProj R.v_d` on any segment contained in `R.U`. -/
theorem norm_sharpProj_sub_le_of_segment {d : ℕ} (R : RiverValleyLandscape d)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (hseg : segment ℝ w₁ w₂ ⊆ R.U) :
    ‖sharpProj R.v_d w₁ - sharpProj R.v_d w₂‖ ≤ (R.κ * R.γ / (2 * R.g_max)) * ‖w₁ - w₂‖ :=
  (convex_segment w₁ w₂).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hx ↦ R.differentiableAt_sharpProj (hseg hx))
    (fun _ hx ↦ R.norm_fderiv_sharpProj_le (hseg hx))
    (right_mem_segment ℝ w₁ w₂) (left_mem_segment ℝ w₁ w₂)

/-- Segment variation bound for `sharpProj R.v_d` in terms of `R.γ * R.κ / R.g_max`. -/
theorem norm_sharpProj_sub_le_of_segment' {d : ℕ} (R : RiverValleyLandscape d)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (hseg : segment ℝ w₁ w₂ ⊆ R.U) :
    ‖sharpProj R.v_d w₁ - sharpProj R.v_d w₂‖ ≤ (R.γ * R.κ / R.g_max) * ‖w₁ - w₂‖ :=
  (norm_sharpProj_sub_le_of_segment R hseg).trans (mul_le_mul_of_nonneg_right
    ((show R.κ * R.γ / (2 * R.g_max) = (R.γ * R.κ / R.g_max) / 2 by ring).trans_le
      (half_le_self (div_nonneg (mul_nonneg R.γ_pos.le R.κ_nonneg) R.g_max_pos.le)))
    (norm_nonneg _))

private lemma segment_sub_smul_subset {d : ℕ} {U : Set (Euc d)} {base dir : Euc d} {η : ℝ}
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, base - (s * η) • dir ∈ U)
    {τ τ' : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hτ' : τ' ∈ Set.Icc (0 : ℝ) 1) :
    segment ℝ (base - (τ * η) • dir) (base - (τ' * η) • dir) ⊆ U := by
  rintro x ⟨a, b, ha, hb, hab, rfl⟩
  convert hseg (a * τ + b * τ')
    ⟨add_nonneg (mul_nonneg ha hτ.1) (mul_nonneg hb hτ'.1), by nlinarith [hτ.2, hτ'.2]⟩ using 1
  calc a • (base - (τ * η) • dir) + b • (base - (τ' * η) • dir)
      = (a + b) • base - ((a * τ + b * τ') * η) • dir := by module
    _ = base - ((a * τ + b * τ') * η) • dir := by rw [hab, one_smul]

/-- Change of projection matrices along a GD-M linear-interpolation segment (`lem: change sharp`,
`tex/appendix/technical.tex:396-416`), assuming `‖m_{k+1}‖ ≤ g_max`. -/
theorem lem_change_sharp {d : ℕ} (R : RiverValleyLandscape d) (η β : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hη : 0 ≤ η)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, gdmInterp R.L η β w₀ 0 k s ∈ R.U)
    (hm : ‖gdmM R.L η β w₀ 0 (k + 1)‖ ≤ R.g_max)
    {τ τ' : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hτ' : τ' ∈ Set.Icc (0 : ℝ) 1) :
    ‖sharpProj R.v_d (gdmInterp R.L η β w₀ 0 k τ) -
        sharpProj R.v_d (gdmInterp R.L η β w₀ 0 k τ')‖ ≤ η * R.γ * R.κ ∧
      ‖flatProj R.v_d (gdmInterp R.L η β w₀ 0 k τ) -
        flatProj R.v_d (gdmInterp R.L η β w₀ 0 k τ')‖ ≤ η * R.γ * R.κ := by
  have hsub : segment ℝ (gdmInterp R.L η β w₀ 0 k τ) (gdmInterp R.L η β w₀ 0 k τ') ⊆ R.U := by
    simp only [gdmInterp_def] at hseg ⊢; exact segment_sub_smul_subset hseg hτ hτ'
  have hdiff : gdmInterp R.L η β w₀ 0 k τ - gdmInterp R.L η β w₀ 0 k τ' =
      ((τ' - τ) * η) • gdmM R.L η β w₀ 0 (k + 1) := by simp only [gdmInterp_def]; module
  have habs : |τ' - τ| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.2, hτ'.1], by linarith [hτ.1, hτ'.2]⟩
  have hdist : ‖gdmInterp R.L η β w₀ 0 k τ - gdmInterp R.L η β w₀ 0 k τ'‖ ≤ η * R.g_max := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hη]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right habs hη) hm (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hbd : (R.γ * R.κ / R.g_max) *
      ‖gdmInterp R.L η β w₀ 0 k τ - gdmInterp R.L η β w₀ 0 k τ'‖ ≤ η * R.γ * R.κ :=
    (mul_le_mul_of_nonneg_left hdist
      (div_nonneg (mul_nonneg R.γ_pos.le R.κ_nonneg) R.g_max_pos.le)).trans_eq
      (by field_simp [R.g_max_pos.ne'])
  exact ⟨(norm_sharpProj_sub_le_of_segment' R hsub).trans hbd,
    (norm_flatProj_sub_le_of_segment' R hsub).trans hbd⟩

/-- Variant of `lem_change_sharp` deriving `‖m_{k+1}‖ ≤ g_max` by induction from `0 ≤ β < 1`,
`m₀ = 0`, and gradient bounds along the prefix `w₀, ..., w_k`. -/
theorem lem_change_sharp_of_grad_le {d : ℕ} (R : RiverValleyLandscape d) (η β : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hη : 0 ≤ η) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, gdmInterp R.L η β w₀ 0 k s ∈ R.U)
    (hgrad : ∀ j ≤ k, ‖gradient R.L (gdmW R.L η β w₀ 0 j)‖ ≤ R.g_max)
    {τ τ' : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hτ' : τ' ∈ Set.Icc (0 : ℝ) 1) :
    ‖sharpProj R.v_d (gdmInterp R.L η β w₀ 0 k τ) -
        sharpProj R.v_d (gdmInterp R.L η β w₀ 0 k τ')‖ ≤ η * R.γ * R.κ ∧
      ‖flatProj R.v_d (gdmInterp R.L η β w₀ 0 k τ) -
        flatProj R.v_d (gdmInterp R.L η β w₀ 0 k τ')‖ ≤ η * R.γ * R.κ := by
  have hm_all : ∀ j ≤ k + 1, ‖gdmM R.L η β w₀ 0 j‖ ≤ R.g_max := by
    intro j; induction j with
    | zero => intro _; simp [R.g_max_pos.le]
    | succ j ih =>
      intro hj; have hj_le := Nat.le_of_succ_le_succ hj; rw [gdmM_succ]
      have h1 : ‖β • gdmM R.L η β w₀ 0 j‖ ≤ β * R.g_max := by
        rw [norm_smul, Real.norm_of_nonneg hβ₀]
        exact mul_le_mul_of_nonneg_left (ih (hj_le.trans (Nat.le_succ k))) hβ₀
      have h2 : ‖(1 - β) • gradient R.L (gdmW R.L η β w₀ 0 j)‖ ≤ (1 - β) * R.g_max := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hβ₁.le)]
        exact mul_le_mul_of_nonneg_left (hgrad j hj_le) (sub_nonneg.mpr hβ₁.le)
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  exact lem_change_sharp R η β w₀ k hη hseg (hm_all (k + 1) le_rfl) hτ hτ'

/-- Change of projection matrices along a vanilla GD linear-interpolation segment. -/
theorem lem_change_sharp_gd {d : ℕ} (R : RiverValleyLandscape d) (η : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hη : 0 ≤ η)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, gdInterp R.L η w₀ k s ∈ R.U)
    {τ τ' : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hτ' : τ' ∈ Set.Icc (0 : ℝ) 1) :
    ‖sharpProj R.v_d (gdInterp R.L η w₀ k τ) -
        sharpProj R.v_d (gdInterp R.L η w₀ k τ')‖ ≤
        (R.γ * R.κ / R.g_max) * η * |τ - τ'| * ‖gradient R.L (gdIter R.L η w₀ k)‖ ∧
      ‖flatProj R.v_d (gdInterp R.L η w₀ k τ) -
        flatProj R.v_d (gdInterp R.L η w₀ k τ')‖ ≤
        (R.γ * R.κ / R.g_max) * η * |τ - τ'| * ‖gradient R.L (gdIter R.L η w₀ k)‖ := by
  have hsub : segment ℝ (gdInterp R.L η w₀ k τ) (gdInterp R.L η w₀ k τ') ⊆ R.U := by
    simp only [gdInterp_def] at hseg ⊢; exact segment_sub_smul_subset hseg hτ hτ'
  have hdiff : gdInterp R.L η w₀ k τ - gdInterp R.L η w₀ k τ' =
      ((τ' - τ) * η) • gradient R.L (gdIter R.L η w₀ k) := by simp only [gdInterp_def]; module
  have hdist : ‖gdInterp R.L η w₀ k τ - gdInterp R.L η w₀ k τ'‖ =
      η * |τ - τ'| * ‖gradient R.L (gdIter R.L η w₀ k)‖ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hη, abs_sub_comm,
      mul_comm |τ - τ'| η]
  have hmul : (R.γ * R.κ / R.g_max) * ‖gdInterp R.L η w₀ k τ - gdInterp R.L η w₀ k τ'‖ =
      (R.γ * R.κ / R.g_max) * η * |τ - τ'| * ‖gradient R.L (gdIter R.L η w₀ k)‖ := by
    rw [hdist]; ring
  exact ⟨(norm_sharpProj_sub_le_of_segment' R hsub).trans_eq hmul,
    (norm_flatProj_sub_le_of_segment' R hsub).trans_eq hmul⟩

/-- Corollary of `lem_change_sharp_gd` under `‖gradient R.L (gdIter R.L η w₀ k)‖ ≤ R.g_max`. -/
theorem lem_change_sharp_gd_of_grad_le {d : ℕ} (R : RiverValleyLandscape d) (η : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hη : 0 ≤ η)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, gdInterp R.L η w₀ k s ∈ R.U)
    (hgrad : ‖gradient R.L (gdIter R.L η w₀ k)‖ ≤ R.g_max)
    {τ τ' : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hτ' : τ' ∈ Set.Icc (0 : ℝ) 1) :
    ‖sharpProj R.v_d (gdInterp R.L η w₀ k τ) -
        sharpProj R.v_d (gdInterp R.L η w₀ k τ')‖ ≤ η * R.γ * R.κ ∧
      ‖flatProj R.v_d (gdInterp R.L η w₀ k τ) -
        flatProj R.v_d (gdInterp R.L η w₀ k τ')‖ ≤ η * R.γ * R.κ := by
  have h := lem_change_sharp_gd R η w₀ k hη hseg hτ hτ'
  have habs : |τ - τ'| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.1, hτ'.2], by linarith [hτ.2, hτ'.1]⟩
  have hbd : (R.γ * R.κ / R.g_max) * η * |τ - τ'| * ‖gradient R.L (gdIter R.L η w₀ k)‖ ≤
      η * R.γ * R.κ := by
    have := R.γ_pos.le; have := R.κ_nonneg; have := R.g_max_pos.le
    exact (by gcongr : (R.γ * R.κ / R.g_max) * η * |τ - τ'| * ‖gradient R.L (gdIter R.L η w₀ k)‖ ≤
      (R.γ * R.κ / R.g_max) * η * 1 * R.g_max).trans_eq (by field_simp [R.g_max_pos.ne'])
  exact ⟨h.1.trans hbd, h.2.trans hbd⟩

end ProjectionVariation

/-! ### 2. Closedness of `R.M`, Tangent Direction (`lem: tangent direction`),
and `lem: auxiliary 2` -/

section TangentAndAuxiliary

private lemma gradient_contDiff_two {d : ℕ} (R : RiverValleyLandscape d) :
    ContDiff ℝ 2 (gradient R.L) :=
  ((InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv
    |>.toContinuousLinearMap.contDiff).comp
    (contDiff_succ_iff_fderiv.mp (R.L_contDiff_three : ContDiff ℝ ((2 : ℕ) + 1) R.L)).2.2

private lemma gradient_contDiff_infty {d : ℕ} (R : RiverValleyLandscape d) :
    ContDiff ℝ ∞ (gradient R.L) :=
  ((InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv
    |>.toContinuousLinearMap.contDiff).comp (contDiff_succ_iff_fderiv.mp
    (by simpa using R.L_smooth : ContDiff ℝ ((⊤ : ℕ∞) + 1 : ℕ∞ω) R.L)).2.2

/-- The river submanifold `R.M` is closed in ambient Euclidean space `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_M {d : ℕ} (R : RiverValleyLandscape d) : IsClosed R.M := by
  rw [← closure_subset_iff_isClosed]; intro p hp
  obtain ⟨x, hxM, hxdist⟩ := Metric.mem_closure_iff.mp hp (6 * R.g_max / R.γ)
    (div_pos (mul_pos (by norm_num) R.g_max_pos) R.γ_pos)
  have hpU : p ∈ R.U := R.item1_ball x hxM (by simpa [Metric.mem_ball, dist_comm] using hxdist)
  have hg_cont : ContinuousAt (fun y ↦ sharpProj R.v_d y (gradient R.L y)) p :=
    ((R.contDiffOn_sharpProj.continuousOn.clm_apply
      (gradient_contDiff_two R).continuous.continuousOn).continuousAt (R.U_open.mem_nhds hpU))
  have hp0 : sharpProj R.v_d p (gradient R.L p) = 0 := by
    by_contra hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_compl_singleton _ hne
    obtain ⟨y, hyB, hyM⟩ := mem_closure_iff_nhds.mp hp _
      (hg_cont.preimage_mem_nhds (Metric.ball_mem_nhds _ hε))
    exact hball hyB (R.sharpProj_gradient_eq_zero_of_mem hyM)
  have hgrad : gradient R.L p = ⟪R.v_d p, gradient R.L p⟫ • R.v_d p :=
    eq_of_sub_eq_zero ((sharpProj_apply_of_norm_eq_one (R.v_d_unit p hpU) _).symm.trans hp0)
  by_contra hp_nM; exact R.item4_unique p ⟨hpU, hp_nM⟩ ⟨_, hgrad⟩

private lemma exists_unit_mem_riverTangentSubspace {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hw : w ∈ R.M) :
    let T := (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Euc d) R.M w).map
      (NormedSpace.fromTangentSpace w).toLinearMap
    ∃ u : Euc d, u ∈ T ∧ ‖u‖ = 1 ∧ T = Submodule.span ℝ {u} := by
  intro T
  have hfin_T : Module.finrank ℝ T = 1 := by
    dsimp only [T]
    rw [LinearEquiv.finrank_map_eq (NormedSpace.fromTangentSpace w).toLinearEquiv,
      R.M_submanifold.finrank_submanifoldTangentSubspace (by simp) hw]
  have hnt : Nontrivial T := Module.finrank_pos_iff.mp (by rw [hfin_T]; exact zero_lt_one)
  obtain ⟨⟨v, hvT⟩, hv0⟩ := exists_ne (0 : T)
  let u : Euc d := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm (fun h ↦ hv0 (Subtype.ext h))
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  exact ⟨u, T.smul_mem _ hvT, hu_norm, (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem u T).mpr (T.smul_mem _ hvT))
    (by rw [finrank_span_singleton hu_ne, hfin_T])).symm⟩

private lemma starProjection_eq_inner_smul {d : ℕ} {T : Submodule ℝ (Euc d)}
    {u g : Euc d} (hu : u ∈ T) (hun : ‖u‖ = 1) (hspan : T = Submodule.span ℝ {u}) :
    T.starProjection g = ⟪u, g⟫ • u := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (T.smul_mem _ hu) fun w hw ↦ ?_
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hw)
  rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hun, one_pow, mul_one, real_inner_comm g u]; ring

/-- Any tangent vector `v` to `R.M` at `w ∈ R.M` satisfies
`‖sharpProj R.v_d w v‖ ≤ (R.κ / 6) * ‖v‖`. -/
theorem sharpProj_tangent_norm_le {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.M) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ (Manifold.submanifoldTangentSubspace
      𝓘(ℝ, EuclideanSpace ℝ (Fin d)) R.M w).map
      (NormedSpace.fromTangentSpace w).toLinearMap) :
    ‖sharpProj R.v_d w v‖ ≤ (R.κ / 6) * ‖v‖ := by
  have hwU : w ∈ R.U := R.M_subset_U hw
  obtain ⟨e, hws, hslice, he_md, hesymm_md⟩ :=
    ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).1 R.M_submanifold).2 w hw
  let F := Fin 1 → ℝ; let G := Fin (Module.finrank ℝ (Euc d) - 1) → ℝ
  have he_cd : ContDiffOn ℝ ∞ e e.source := contMDiffOn_iff_contDiffOn.mp he_md
  have hesymm_cd : ContDiffOn ℝ ∞ e.symm e.target := contMDiffOn_iff_contDiffOn.mp hesymm_md
  let dvec : F × G := (fun _ ↦ 1, 0)
  let c : ℝ → Euc d := fun s ↦ e.symm (e w + s • dvec)
  have hc0 : c 0 = w := by simp [c, e.left_inv hws]
  have hline : HasDerivAt (fun s : ℝ ↦ e w + s • dvec) dvec 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const dvec).const_add (e w)
  have hc_deriv : HasDerivAt c (fderiv ℝ e.symm (e w) dvec) 0 := by
    have hfd := (hesymm_cd.contDiffAt
      (e.open_target.mem_nhds (e.map_source hws))).differentiableAt (by simp) |>.hasFDerivAt
    exact (show HasFDerivAt (fun x ↦ e.symm x) (fderiv ℝ e.symm (e w)) (e w + (0 : ℝ) • dvec)
      from by simpa only [zero_smul, add_zero] using hfd).comp_hasDerivAt 0 hline
  let v₀ : Euc d := fderiv ℝ e.symm (e w) dvec
  have hev_target : ∀ᶠ s : ℝ in 𝓝 0, e w + s • dvec ∈ e.target :=
    hline.continuousAt.preimage_mem_nhds (by
      simpa only [zero_smul, add_zero] using e.open_target.mem_nhds (e.map_source hws))
  have hfe_v0 : fderiv ℝ e w v₀ = dvec := by
    have he_d := (he_cd.contDiffAt (e.open_source.mem_nhds hws)).differentiableAt (by simp)
    exact ((show HasFDerivAt (fun x ↦ e x) (fderiv ℝ e w) (c 0) from by
      simpa only [hc0] using he_d.hasFDerivAt).comp_hasDerivAt 0 hc_deriv).unique
      (hline.congr_of_eventuallyEq (hev_target.mono fun s hs ↦ e.right_inv hs))
  have hv0_ne : v₀ ≠ 0 := fun h0 ↦ by
    have h1 : dvec = 0 := hfe_v0.symm.trans (by rw [h0, map_zero])
    have h2 := congrFun (congrArg Prod.fst h1) 0; norm_num [dvec] at h2
  have hv0_sub : v₀ ∈ (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Euc d) R.M w).map
      (NormedSpace.fromTangentSpace w).toLinearMap := by
    have hker := Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv (I := 𝓘(ℝ, Euc d))
      (r := ∞) (by simp) hws hw hslice he_md hesymm_md
    refine ⟨(NormedSpace.fromTangentSpace w).symm v₀, ?_, by simp⟩; rw [hker]
    change (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, F × G) e w ((NormedSpace.fromTangentSpace w).symm v₀)).2 = 0
    rw [← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
      NormedSpace.fromTangentSpace_symm_apply, hfe_v0]
  have hc_mem_M : ∀ᶠ s : ℝ in 𝓝 0, c s ∈ R.M := by
    filter_upwards [hev_target] with s hs
    refine (hslice.mem_iff (e.map_target hs)).2 ?_
    have hew2 : (e w).2 = 0 := by
      simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using (hslice.mem_iff hws).1 hw
    rw [e.right_inv hs]; simp [mem_prod, hew2, dvec]
  have hderiv0 : sharpProj R.v_d w (hessianOp R.L w v₀) +
      (fderiv ℝ (sharpProj R.v_d) w v₀) (gradient R.L w) = 0 := by
    have hg_diff : HasFDerivAt (gradient R.L) (hessianOp R.L w) w := by
      rw [hessianOp_def]
      exact ((gradient_contDiff_two R).differentiable (by norm_num) w).hasFDerivAt
    have hgs_c0 : HasFDerivAt (fun y ↦ sharpProj R.v_d y (gradient R.L y))
        ((sharpProj R.v_d w).comp (hessianOp R.L w) +
          (fderiv ℝ (sharpProj R.v_d) w).flip (gradient R.L w)) (c 0) := by
      rw [hc0]; exact (R.differentiableAt_sharpProj hwU).hasFDerivAt.clm_apply hg_diff
    exact (hgs_c0.comp_hasDerivAt 0 hc_deriv).unique
      ((hasDerivAt_const 0 (0 : Euc d)).congr_of_eventuallyEq
        (hc_mem_M.mono fun s hs ↦ R.sharpProj_gradient_eq_zero_of_mem hs))
  let u₀ : Euc d := ‖v₀‖⁻¹ • v₀
  have hu₀_norm : ‖u₀‖ = 1 := norm_smul_inv_norm hv0_ne
  have hderiv_u0 : sharpProj R.v_d w (hessianOp R.L w u₀) =
      -((fderiv ℝ (sharpProj R.v_d) w u₀) (gradient R.L w)) :=
    eq_neg_of_add_eq_zero_left
      (by simp only [u₀, map_smul, smul_apply, ← smul_add, hderiv0, smul_zero])
  have hinner_ge : (R.γ + 4 * R.γ_flat) * ‖sharpProj R.v_d w u₀‖ ^ 2 ≤
      ⟪sharpProj R.v_d w u₀, sharpProj R.v_d w (hessianOp R.L w u₀)⟫ :=
    (R.hessianOp_sharpProj_comm hwU u₀) ▸ R.sharpProj_inner_hessianOp_ge hwU u₀
  have hinner_le : ⟪sharpProj R.v_d w u₀, sharpProj R.v_d w (hessianOp R.L w u₀)⟫ ≤
      (R.κ * R.γ / 6) * ‖sharpProj R.v_d w u₀‖ := by
    rw [hderiv_u0, inner_neg_right]
    have hcs := real_inner_le_norm (sharpProj R.v_d w u₀)
      (-((fderiv ℝ (sharpProj R.v_d) w u₀) (gradient R.L w)))
    rw [inner_neg_right, norm_neg] at hcs
    have := R.κ_nonneg; have := R.γ_pos.le; have := R.g_max_pos.le
    have hfd_bd : ‖fderiv ℝ (sharpProj R.v_d) w u₀‖ ≤ R.κ * R.γ / (2 * R.g_max) := by
      simpa [hu₀_norm] using (ContinuousLinearMap.le_opNorm _ u₀).trans
        (mul_le_mul_of_nonneg_right (R.norm_fderiv_sharpProj_le hwU) (norm_nonneg _))
    have hop : ‖(fderiv ℝ (sharpProj R.v_d) w u₀) (gradient R.L w)‖ ≤ R.κ * R.γ / 6 :=
      (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul hfd_bd (R.grad_norm_le_of_mem_M hw)
        (norm_nonneg _) (by positivity)).trans_eq (by field_simp [R.g_max_pos.ne']; ring))
    exact hcs.trans ((mul_le_mul_of_nonneg_left hop (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hu₀_bd : ‖sharpProj R.v_d w u₀‖ ≤ R.κ / 6 := by
    by_cases h0 : ‖sharpProj R.v_d w u₀‖ = 0
    · rw [h0]; have := R.κ_nonneg; positivity
    · have hpos : 0 < ‖sharpProj R.v_d w u₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hle : R.γ * ‖sharpProj R.v_d w u₀‖ ^ 2 ≤ (R.κ * R.γ / 6) * ‖sharpProj R.v_d w u₀‖ :=
        (mul_le_mul_of_nonneg_right (by linarith [R.γ_flat_nonneg]) (sq_nonneg _)).trans
          (hinner_ge.trans hinner_le)
      rw [sq, ← mul_assoc] at hle
      nlinarith [R.γ_pos, le_of_mul_le_mul_right hle hpos]
  obtain ⟨u, _, hu_norm, hT_span⟩ := exists_unit_mem_riverTangentSubspace R hw
  obtain ⟨a, ha_eq⟩ := Submodule.mem_span_singleton.mp (hT_span ▸ hv0_sub)
  have ha_ne : a ≠ 0 := fun h ↦ hv0_ne (by rw [← ha_eq, h, zero_smul])
  obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.mp (hT_span ▸ hv)
  have hu_bd : ‖sharpProj R.v_d w u‖ ≤ R.κ / 6 := by
    rwa [show ‖sharpProj R.v_d w u‖ = ‖sharpProj R.v_d w u₀‖ by
      dsimp only [u₀]
      rw [← ha_eq, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, map_smul, map_smul,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_abs, ← mul_assoc,
        inv_mul_cancel₀ (abs_ne_zero.mpr ha_ne), one_mul]]
  rw [map_smul, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hu_bd (abs_nonneg c')).trans_eq
    (by rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs, mul_comm])

private lemma riverTangentProj_grad_norm_eq {d : ℕ} (R : RiverValleyLandscape d)
    {w : Euc d} (hw : w ∈ R.M) :
    ∃ u : Euc d, ‖u‖ = 1 ∧ ‖sharpProj R.v_d w u‖ ≤ R.κ / 6 ∧
      1 = ⟪R.v_d w, u⟫ ^ 2 + ‖sharpProj R.v_d w u‖ ^ 2 ∧
      ‖riverTangentProj R.M w (gradient R.L w)‖ = ‖gradient R.L w‖ * |⟪R.v_d w, u⟫| := by
  obtain ⟨u, huT, hu_norm, hT_span⟩ := exists_unit_mem_riverTangentSubspace R hw
  have hsharp_u : ‖sharpProj R.v_d w u‖ ≤ R.κ / 6 := by
    simpa only [hu_norm, mul_one] using sharpProj_tangent_norm_le R hw huT
  have hvu : ‖R.v_d w‖ = 1 := R.v_d_unit w (R.M_subset_U hw)
  have hflat_norm : ‖flatProj R.v_d w u‖ = |⟪R.v_d w, u⟫| := by
    rw [flatProj_apply_of_norm_eq_one hvu u, norm_smul, hvu, mul_one, Real.norm_eq_abs]
  have hunit_sq : 1 = ⟪R.v_d w, u⟫ ^ 2 + ‖sharpProj R.v_d w u‖ ^ 2 := by
    have hsq := norm_sq_eq_flatProj_add_sharpProj R.v_d w u
    rwa [hu_norm, one_pow, hflat_norm, sq_abs] at hsq
  have hproj : riverTangentProj R.M w (gradient R.L w) = ⟪u, gradient R.L w⟫ • u := by
    rw [riverTangentProj_def]; exact starProjection_eq_inner_smul huT hu_norm hT_span
  obtain ⟨hg0, halign⟩ := R.exists_align w hw
  have hg_eq : gradient R.L w = ‖gradient R.L w‖ • R.v_d w := by
    calc gradient R.L w = ‖gradient R.L w‖ • (‖gradient R.L w‖⁻¹ • gradient R.L w) := by
          rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg0), one_smul]
      _ = ‖gradient R.L w‖ • R.v_d w := by rw [halign]
  refine ⟨u, hu_norm, hsharp_u, hunit_sq, ?_⟩
  rw [hproj, norm_smul, hu_norm, mul_one, Real.norm_eq_abs]
  nth_rw 1 [hg_eq]
  rw [inner_smul_right, abs_mul, abs_of_nonneg (norm_nonneg _), real_inner_comm]

/-- On `w ∈ R.M`, the tangential projection `riverTangentProj R.M w (gradient R.L w)` retains
at least half of the Euclidean norm of `gradient R.L w`. -/
theorem norm_riverTangentProj_grad_ge {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.M) :
    (1 / 2 : ℝ) * ‖gradient R.L w‖ ≤ ‖riverTangentProj R.M w (gradient R.L w)‖ := by
  obtain ⟨u, _, hsharp_u, hunit_sq, hp_norm⟩ := riverTangentProj_grad_norm_eq R hw
  have hκ1 : R.κ ≤ 1 := R.κ_le_one (R.M_subset_U hw)
  have hsharp_sq : ‖sharpProj R.v_d w u‖ ^ 2 ≤ (1 / 6 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hsharp_u.trans (by linarith)) 2
  have hcos_ge : (1 / 2 : ℝ) ≤ |⟪R.v_d w, u⟫| :=
    le_of_sq_le_sq (by rw [sq_abs]; linarith) (abs_nonneg _)
  rw [hp_norm, mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hcos_ge (norm_nonneg _)

/-- On `w ∈ R.M`, the tangential projection `riverTangentProj R.M w (gradient R.L w)` is nonzero. -/
theorem riverTangentProj_grad_ne_zero {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.M) :
    riverTangentProj R.M w (gradient R.L w) ≠ 0 := fun h0 ↦ by
  have hg_pos : 0 < ‖gradient R.L w‖ := norm_pos_iff.mpr (R.exists_align w hw).1
  have hge := norm_riverTangentProj_grad_ge R hw
  rw [h0, norm_zero] at hge; linarith

/-- Alignment of the tangent projection and the full gradient along `R.M`
(`lem: tangent direction`, `tex/appendix/technical.tex:419-424`). -/
theorem lem_tangent_direction {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.M) :
    ‖riverTangentProj R.M w (gradient R.L w) - gradient R.L w‖ ≤
      4 * R.κ * ‖riverTangentProj R.M w (gradient R.L w)‖ := by
  obtain ⟨u, _, hsharp_u, hunit_sq, hp_norm⟩ := riverTangentProj_grad_norm_eq R hw
  let T := (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Euc d) R.M w).map
    (NormedSpace.fromTangentSpace w).toLinearMap
  have hpyth : ‖gradient R.L w‖ ^ 2 =
      ‖riverTangentProj R.M w (gradient R.L w)‖ ^ 2 +
        ‖riverTangentProj R.M w (gradient R.L w) - gradient R.L w‖ ^ 2 := by
    have h1 := T.norm_sq_eq_add_norm_sq_starProjection (gradient R.L w)
    have h2 : Tᗮ.starProjection (gradient R.L w) =
        -(T.starProjection (gradient R.L w) - gradient R.L w) := by
      rw [eq_sub_of_add_eq' (T.starProjection_add_starProjection_orthogonal (gradient R.L w))]; abel
    rw [h2, norm_neg] at h1; dsimp only [T] at h1; rwa [← riverTangentProj_def] at h1
  have hdiff_sq : ‖riverTangentProj R.M w (gradient R.L w) - gradient R.L w‖ ^ 2 =
      (‖gradient R.L w‖ * ‖sharpProj R.v_d w u‖) ^ 2 := by
    have hp_sq : ‖riverTangentProj R.M w (gradient R.L w)‖ ^ 2 =
        ‖gradient R.L w‖ ^ 2 * ⟪R.v_d w, u⟫ ^ 2 := by rw [hp_norm, mul_pow, sq_abs]
    nlinarith [hpyth, hp_sq, hunit_sq]
  have hdiff_eq : ‖riverTangentProj R.M w (gradient R.L w) - gradient R.L w‖ =
      ‖gradient R.L w‖ * ‖sharpProj R.v_d w u‖ :=
    le_antisymm (le_of_sq_le_sq hdiff_sq.le (by positivity))
      (le_of_sq_le_sq hdiff_sq.symm.le (norm_nonneg _))
  calc ‖riverTangentProj R.M w (gradient R.L w) - gradient R.L w‖
      = ‖gradient R.L w‖ * ‖sharpProj R.v_d w u‖ := hdiff_eq
    _ ≤ (2 * ‖riverTangentProj R.M w (gradient R.L w)‖) * (R.κ / 6) :=
        mul_le_mul (by linarith [norm_riverTangentProj_grad_ge R hw]) hsharp_u (norm_nonneg _)
          (by positivity)
    _ ≤ 4 * R.κ * ‖riverTangentProj R.M w (gradient R.L w)‖ := by
        nlinarith [R.κ_nonneg, norm_nonneg (riverTangentProj R.M w (gradient R.L w))]

private lemma differentiableAt_hessianOp {d : ℕ} (R : RiverValleyLandscape d) (z : Euc d) :
    DifferentiableAt ℝ (hessianOp R.L) z := by
  rw [show hessianOp R.L = fderiv ℝ (gradient R.L) from funext (hessianOp_def R.L)]
  exact ((gradient_contDiff_two R).fderiv_right (m := 1) (by norm_num)).differentiable
    one_ne_zero z

private lemma norm_fderiv_hessianOp_apply_le {d : ℕ} (R : RiverValleyLandscape d)
    {z : Euc d} (hz : z ∈ R.U) (u v : Euc d) :
    ‖fderiv ℝ (hessianOp R.L) z u v‖ ≤ (R.κ * R.γ ^ 2 / (2 * R.g_max)) * ‖u‖ * ‖v‖ := by
  let X : Euc d := fderiv ℝ (hessianOp R.L) z u v
  by_cases hX : X = 0
  · rw [show fderiv ℝ (hessianOp R.L) z u v = X from rfl, hX, norm_zero]
    have := R.κ_nonneg; have := R.γ_pos.le; have := R.g_max_pos.le; positivity
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hd_fderiv : Differentiable ℝ (fderiv ℝ R.L) :=
    ((contDiff_succ_iff_fderiv.mp
      (R.L_contDiff_two : ContDiff ℝ ((1 : ℕ) + 1) R.L)).2.2).differentiable one_ne_zero
  let toDualSymm : StrongDual ℝ (Euc d) →L[ℝ] Euc d :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h1 : ∀ y : Euc d, ⟪hessianOp R.L y v, X⟫ = iteratedFDeriv ℝ 2 R.L y ![v, X] := fun y ↦ by
    have hfg : fderiv ℝ (gradient R.L) y = toDualSymm.comp (fderiv ℝ (fderiv ℝ R.L) y) :=
      (toDualSymm.hasFDerivAt.comp y (hd_fderiv y).hasFDerivAt).fderiv
    rw [hessianOp_def, hfg, ContinuousLinearMap.comp_apply]
    change ⟪(InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ (fderiv ℝ R.L) y v), X⟫ = _
    rw [InnerProductSpace.toDual_symm_apply, iteratedFDeriv_two_apply]; rfl
  have h2_diff : Differentiable ℝ (iteratedFDeriv ℝ 2 R.L) :=
    R.L_contDiff_three.differentiable_iteratedFDeriv (m := 2) (by norm_num)
  have hinner_d1 : HasFDerivAt (fun y ↦ ⟪hessianOp R.L y v, X⟫)
      ((innerSL ℝ X).comp ((ContinuousLinearMap.apply ℝ (Euc d) v).comp
        (fderiv ℝ (hessianOp R.L) z))) z :=
    (((innerSL ℝ X).hasFDerivAt.comp z ((ContinuousLinearMap.apply ℝ (Euc d) v).hasFDerivAt.comp
      z (differentiableAt_hessianOp R z).hasFDerivAt))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [real_inner_comm])
  have hinner_d2 : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ 2 R.L y ![v, X])
      (fderiv ℝ (fun y ↦ iteratedFDeriv ℝ 2 R.L y ![v, X]) z) z :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc d) ℝ ![v, X]).differentiableAt.comp
      z (h2_diff z)).hasFDerivAt
  have huniq := congrArg (fun L : Euc d →L[ℝ] ℝ ↦ L u)
    (((funext h1 : (fun y ↦ ⟪hessianOp R.L y v, X⟫) = _) ▸ hinner_d1).unique hinner_d2)
  have hsq : ‖X‖ ^ 2 = iteratedFDeriv ℝ 3 R.L z (Fin.cons u ![v, X]) := by
    rw [← real_inner_self_eq_norm_sq]
    have hX_eq : ⟪X, X⟫ = fderiv ℝ (fun y ↦ iteratedFDeriv ℝ 2 R.L y ![v, X]) z u := by
      simpa only [X, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        innerSL_apply_apply, real_inner_comm] using huniq
    rw [hX_eq, (h2_diff z).iteratedFDeriv_succ_apply_left']; rfl
  have hbd3 : |iteratedFDeriv ℝ 3 R.L z (Fin.cons u ![v, X])| ≤
      ‖iteratedFDeriv ℝ 3 R.L z‖ * (‖u‖ * ‖v‖ * ‖X‖) := by
    have hop := (iteratedFDeriv ℝ 3 R.L z).le_opNorm (Fin.cons u ![v, X])
    rw [Fin.prod_univ_three] at hop; simpa [Real.norm_eq_abs, mul_assoc] using hop
  have hsq_le : ‖X‖ ^ 2 ≤ (R.κ * R.γ ^ 2 / (2 * R.g_max)) * ‖u‖ * ‖v‖ * ‖X‖ :=
    (hsq ▸ (le_abs_self _).trans (hbd3.trans ((mul_le_mul_of_nonneg_right
      (R.item3_spin z hz).2 (by positivity)).trans_eq (by ring))))
  nlinarith

/-- Lipschitz bound on `flatProj R.v_d w (gradient R.L w) - gradient R.L (riverProj R w)`
(`lem: auxiliary 2`, `tex/appendix/technical.tex:432-443`). -/
theorem lem_auxiliary_2 {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)}
    (hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U)
    (hws : ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max) :
    ‖flatProj R.v_d w (gradient R.L w) - gradient R.L (riverProj R w)‖ ≤
      (R.γ_flat + R.γ * R.κ) * ‖w - riverProj R w‖ := by
  have ⟨⟨_, hΦM⟩, ⟨_, hΦB⟩, _⟩ := lem_existence_of_projection_1_2_3 R hwB hws
  have hrad_pos : 0 < 2 * R.g_max / R.γ := div_pos (mul_pos two_pos R.g_max_pos) R.γ_pos
  have hwU : w ∈ R.U := hwB (Metric.mem_ball_self hrad_pos)
  let h : Euc d := riverProj R w - w
  let z : ℝ → Euc d := fun s ↦ w + s • h
  have hz_mem_U : ∀ s ∈ Set.Icc (0 : ℝ) 1, z s ∈ R.U := fun s hs ↦ hwB
    ((convex_ball w (2 * R.g_max / R.γ)).segment_subset (Metric.mem_ball_self hrad_pos) hΦB
      ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, sub_add_cancel 1 s, by dsimp [z, h]; module⟩)
  have hh_norm : ‖h‖ ≤ 2 * R.g_max / R.γ := by simpa [h, dist_eq_norm] using hΦB.le
  have hz_d : ∀ t : ℝ, HasDerivAt z h t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const h).const_add w
  let g : ℝ → Euc d := fun s ↦ gradient R.L (z s)
  have hg_cd : ContDiff ℝ 2 g :=
    (gradient_contDiff_two R).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hg_dd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ g) s‖ ≤ 2 * R.κ * R.g_max := fun s hs ↦ by
    have hg1 : fderiv ℝ g = fun t ↦
        (ContinuousLinearMap.id ℝ ℝ).smulRight (hessianOp R.L (z t) h) := by
      funext t
      have hfd := ((gradient_contDiff_two R).differentiable (by norm_num) (z t)).hasFDerivAt.comp
        t (hz_d t).hasFDerivAt
      rw [show g = gradient R.L ∘ z from rfl, hfd.fderiv]; ext a; simp [hessianOp_apply]
    have hg2 : HasDerivAt (fun t ↦ hessianOp R.L (z t) h)
        (fderiv ℝ (hessianOp R.L) (z s) h h) s :=
      (ContinuousLinearMap.apply ℝ (Euc d) h).hasFDerivAt.comp_hasDerivAt s
        ((differentiableAt_hessianOp R (z s)).hasFDerivAt.comp_hasDerivAt s (hz_d s))
    have hfd2 : fderiv ℝ (fderiv ℝ g) s = (ContinuousLinearMap.id ℝ ℝ).smulRight
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (fderiv ℝ (hessianOp R.L) (z s) h h)) := by
      have hderiv : HasDerivAt (fun t ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight
          (hessianOp R.L (z t) h)) ((ContinuousLinearMap.id ℝ ℝ).smulRight
          (fderiv ℝ (hessianOp R.L) (z s) h h)) s :=
        ((ContinuousLinearMap.smulRightL ℝ ℝ (Euc d) (ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt
          |>.comp_hasDerivAt s hg2)
      rw [hg1, hderiv.hasFDerivAt.fderiv]
      refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ ?_; simp
    have hκ_nn := R.κ_nonneg; have hg_pos := R.g_max_pos
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
    rw [hfd2]; simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      smul_apply, norm_smul, Real.norm_eq_abs]
    have hbd2 : ‖fderiv ℝ (hessianOp R.L) (z s) h h‖ ≤ 2 * R.κ * R.g_max := by
      have := R.γ_pos
      have h2 : (R.κ * R.γ ^ 2 / (2 * R.g_max)) * ‖h‖ * ‖h‖ ≤
          (R.κ * R.γ ^ 2 / (2 * R.g_max)) * (2 * R.g_max / R.γ) * (2 * R.g_max / R.γ) := by gcongr
      exact (norm_fderiv_hessianOp_apply_le R (hz_mem_U s hs) h h).trans
        (h2.trans_eq (by field_simp [R.γ_pos.ne', R.g_max_pos.ne']))
    exact (by gcongr : |a| * (|b| * ‖fderiv ℝ (hessianOp R.L) (z s) h h‖) ≤
      |a| * (|b| * (2 * R.κ * R.g_max))).trans_eq (by ring)
  have hg_norm_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖g s‖ ≤ (3 / 2 : ℝ) * R.g_max := fun s hs ↦ by
    have hrem : ∀ u : ℝ, s + u ∈ Set.Icc (0 : ℝ) 1 →
        ‖ContDiff.taylorRemainder2 g s u‖ ≤ (2 * R.κ * R.g_max) * u ^ 2 := fun u hu ↦ by
      have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖fderiv ℝ (fderiv ℝ g) (s + t • u) - fderiv ℝ (fderiv ℝ g) s‖ ≤ 4 * R.κ * R.g_max :=
        fun t ht ↦ by
          have ht_mem : s + t • u ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1).segment_subset hs hu
            ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by simp; ring⟩
          exact (norm_sub_le (fderiv ℝ (fderiv ℝ g) (s + t • u)) (fderiv ℝ (fderiv ℝ g) s)).trans
            (by linarith [hg_dd (s + t • u) ht_mem, hg_dd s hs])
      exact (ContDiff.norm_taylorRemainder2_le_of_norm_fderiv_two_sub_le hg_cd hM (x := s)
        (h := u)).trans_eq (by rw [Real.norm_eq_abs, sq_abs]; ring)
    have hlin1 : ∀ t : ℝ, fderiv ℝ g s t = t • fderiv ℝ g s 1 := fun t ↦ by
      simpa only [smul_eq_mul, mul_one] using (fderiv ℝ g s).map_smul t 1
    have hlin2 : ∀ t₁ t₂ : ℝ, fderiv ℝ (fderiv ℝ g) s t₁ t₂ =
        (t₁ * t₂) • fderiv ℝ (fderiv ℝ g) s 1 1 := fun t₁ t₂ ↦ by
      nth_rw 1 [show t₁ = t₁ • (1 : ℝ) by simp, show t₂ = t₂ • (1 : ℝ) by simp]
      simp only [map_smul, smul_apply, smul_smul]; rw [mul_comm t₂ t₁]
    have hid : g s - ((1 - s) • g 0 + s • g 1) =
        -(((1 / 2 : ℝ) * s * (1 - s)) • fderiv ℝ (fderiv ℝ g) s 1 1 +
          ((1 - s) • ContDiff.taylorRemainder2 g s (-s) +
            s • ContDiff.taylorRemainder2 g s (1 - s))) := by
      have he0 := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2 g s (-s)
      have he1 := ContDiff.eq_add_fderiv_add_half_fderiv_two_add_taylorRemainder2 g s (1 - s)
      rw [show s + -s = 0 by ring] at he0; rw [show s + (1 - s) = 1 by ring] at he1
      rw [he0, he1, hlin1 (-s), hlin1 (1 - s), hlin2 (-s) (-s), hlin2 (1 - s) (1 - s)]
      simp only [smul_smul]; module
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hdd11 : ‖fderiv ℝ (fderiv ℝ g) s 1 1‖ ≤ 2 * R.κ * R.g_max :=
      ((ContinuousLinearMap.le_opNorm _ 1).trans (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ 1).trans
          (by simpa only [norm_one, mul_one] using hg_dd s hs)) (norm_nonneg _))).trans_eq
        (by simp)
    have hlin_err : ‖g s - ((1 - s) • g 0 + s • g 1)‖ ≤ (3 / 4 : ℝ) * R.κ * R.g_max := by
      rw [hid, norm_neg]; have := R.κ_nonneg; have := R.g_max_pos.le
      have hmid : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
      have ht1 : ‖((1 / 2 : ℝ) * s * (1 - s)) • fderiv ℝ (fderiv ℝ g) s 1 1‖ ≤
          (1 / 4 : ℝ) * R.κ * R.g_max := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs.1) h1s)]
        calc (1 / 2 : ℝ) * s * (1 - s) * ‖fderiv ℝ (fderiv ℝ g) s 1 1‖
            ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) * (2 * R.κ * R.g_max) := by
              rw [mul_assoc (1 / 2 : ℝ) s]; gcongr
          _ = (1 / 4 : ℝ) * R.κ * R.g_max := by ring
      have ht2 : ‖(1 - s) • ContDiff.taylorRemainder2 g s (-s) +
            s • ContDiff.taylorRemainder2 g s (1 - s)‖ ≤ (1 / 2 : ℝ) * R.κ * R.g_max := by
        have htri : ‖(1 - s) • ContDiff.taylorRemainder2 g s (-s) +
              s • ContDiff.taylorRemainder2 g s (1 - s)‖ ≤
            (1 - s) * ‖ContDiff.taylorRemainder2 g s (-s)‖ +
              s * ‖ContDiff.taylorRemainder2 g s (1 - s)‖ :=
          (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_of_nonneg h1s])
            (by rw [norm_smul, Real.norm_of_nonneg hs.1]))
        have hbd_rem : (1 - s) * ‖ContDiff.taylorRemainder2 g s (-s)‖ +
              s * ‖ContDiff.taylorRemainder2 g s (1 - s)‖ ≤
            (2 * R.κ * R.g_max) * (s * (1 - s)) :=
          (add_le_add (mul_le_mul_of_nonneg_left (hrem (-s) (by simp)) h1s)
            (mul_le_mul_of_nonneg_left (hrem (1 - s) (by simp)) hs.1)).trans_eq (by ring)
        exact htri.trans (hbd_rem.trans
          ((mul_le_mul_of_nonneg_left hmid (by positivity)).trans_eq (by ring)))
      exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    have hg0_norm : ‖g 0‖ ≤ (4 / 3 : ℝ) * R.g_max := by
      rw [show g 0 = gradient R.L w by simp [g, z]]
      exact ((norm_le_flatProj_add_sharpProj R.v_d w _).trans
        (add_le_add (R.item1_flatGrad w hwU) hws.le)).trans_eq (by ring)
    have hg1_norm : ‖g 1‖ ≤ R.g_max / 3 := by
      rw [show g 1 = gradient R.L (riverProj R w) by simp [g, z, h]]
      exact R.grad_norm_le_of_mem_M hΦM
    have hκ_le : R.κ ≤ 1 / 200 := (R.κ_le_inv_200_pow_32 hwU).trans (by norm_num)
    have hconv_bd : ‖(1 - s) • g 0 + s • g 1‖ ≤ (4 / 3 : ℝ) * R.g_max := by
      have := hs.1; have := R.g_max_pos
      have htri : ‖(1 - s) • g 0 + s • g 1‖ ≤ (1 - s) * ‖g 0‖ + s * ‖g 1‖ :=
        (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_of_nonneg h1s])
          (by rw [norm_smul, Real.norm_of_nonneg hs.1]))
      exact htri.trans (by nlinarith)
    have := R.g_max_pos.le
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add hlin_err hconv_bd).trans (by
      have : (3 / 4 : ℝ) * R.κ * R.g_max ≤ (3 / 4 : ℝ) * (1 / 200) * R.g_max := by gcongr
      linarith [R.g_max_pos]))
  let F : ℝ → Euc d := fun s ↦ flatProj R.v_d (z s) (gradient R.L (z s))
  let F' : ℝ → Euc d := fun s ↦
    (fderiv ℝ (flatProj R.v_d) (z s) h) (gradient R.L (z s)) +
      flatProj R.v_d (z s) (hessianOp R.L (z s) h)
  have hF_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (F' s) s := fun s hs ↦ by
    have hf_d := (R.differentiableAt_flatProj (hz_mem_U s hs)).hasFDerivAt.comp_hasDerivAt s
      (hz_d s)
    have hg_d : HasDerivAt (fun t ↦ gradient R.L (z t)) (hessianOp R.L (z s) h) s := by
      rw [hessianOp_apply]
      exact ((gradient_contDiff_two R).differentiable (by norm_num) (z s)).hasFDerivAt
        |>.comp_hasDerivAt s (hz_d s)
    exact hf_d.clm_apply hg_d
  have hF'_bd : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖F' s‖ ≤ (R.γ_flat + R.γ * R.κ) * ‖h‖ := fun s hs ↦ by
    have hz_sU : z s ∈ R.U := hz_mem_U s (Set.Ico_subset_Icc_self hs)
    have ht1 : ‖(fderiv ℝ (flatProj R.v_d) (z s) h) (gradient R.L (z s))‖ ≤ R.γ * R.κ * ‖h‖ := by
      have := R.κ_nonneg; have := R.γ_pos.le; have := R.g_max_pos.le
      have hfd := (ContinuousLinearMap.le_opNorm (fderiv ℝ (flatProj R.v_d) (z s)) h).trans
        (mul_le_mul_of_nonneg_right (R.norm_fderiv_flatProj_le hz_sU) (norm_nonneg _))
      have h1 := (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hfd (hg_norm_le s (Set.Ico_subset_Icc_self hs)) (norm_nonneg _) (by positivity))
      have h2 : (R.κ * R.γ / (2 * R.g_max)) * ‖h‖ * ((3 / 2 : ℝ) * R.g_max) =
          (3 / 4 : ℝ) * R.γ * R.κ * ‖h‖ := by field_simp [R.g_max_pos.ne']; ring
      have h3 : 0 ≤ R.γ * R.κ * ‖h‖ := by positivity
      exact (h1.trans_eq h2).trans (by linarith)
    have ht2 : ‖flatProj R.v_d (z s) (hessianOp R.L (z s) h)‖ ≤ R.γ_flat * ‖h‖ := by
      have hvu := R.v_d_unit (z s) hz_sU
      rw [flatProj_apply_of_norm_eq_one hvu, norm_smul, hvu, mul_one, Real.norm_eq_abs]
      have hs_eq : ⟪R.v_d (z s), hessianOp R.L (z s) h⟫ =
          ⟪hessianOp R.L (z s) (R.v_d (z s)), h⟫ :=
        (hessianOp_isSymmetric R.L_contDiff_two (z s) (R.v_d (z s)) h).symm
      rw [hs_eq, R.v_d_eig (z s) hz_sU, inner_smul_left, RCLike.conj_to_real, abs_mul]
      exact mul_le_mul (R.item2_eigs (z s) hz_sU).2.2.le
        (by simpa [hvu] using abs_real_inner_le_norm (R.v_d (z s)) h) (abs_nonneg _)
        R.γ_flat_nonneg
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s hs ↦ (hF_deriv s hs).hasDerivWithinAt) hF'_bd
  have hF0 : F 0 = flatProj R.v_d w (gradient R.L w) := by simp [F, z]
  have hF1 : F 1 = gradient R.L (riverProj R w) := by
    have hadd := flatProj_add_sharpProj R.v_d (riverProj R w) (gradient R.L (riverProj R w))
    rw [R.sharpProj_gradient_eq_zero_of_mem hΦM, add_zero] at hadd
    simpa [F, z, h] using hadd
  rw [hF1, hF0, norm_sub_rev] at hmvt
  simpa only [h, norm_sub_rev] using hmvt

end TangentAndAuxiliary

/-! ### 3. Global Reference Flow `refFlow`, Reparametrization `S(t)`,
and `lem: tangent vector flat direction` -/

section ReferenceFlow

private noncomputable def riverManifoldData {d : ℕ} (R : RiverValleyLandscape d) :
    { C : ChartedSpace (Fin 1 → ℝ) R.M //
      let _ := C
      IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ R.M ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Euc d) ∞ (Subtype.val : R.M → Euc d) } :=
  let h := R.M_submanifold.exists_inducedManifold_isSmoothEmbedding (by simp : (1 : ℕ∞ω) ≤ ∞)
  ⟨h.choose, h.choose_spec⟩

private lemma exists_refMVec_unique {d : ℕ} (R : RiverValleyLandscape d)
    [ChartedSpace (Fin 1 → ℝ) R.M]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Euc d) ∞ (Subtype.val : R.M → Euc d))
    (x : R.M) :
    ∃! v : TangentSpace 𝓘(ℝ, Fin 1 → ℝ) x,
      mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Euc d) (Subtype.val : R.M → Euc d) x v =
        -riverTangentProj R.M x.1 (gradient R.L x.1) := by
  have hrange := Manifold.range_mfderiv_subtypeVal_eq_submanifoldTangentSubspace
    (I := 𝓘(ℝ, Euc d)) (r := ∞) (by simp) R.M_submanifold hEmb (by simp) x
  have hmem_sub : -riverTangentProj R.M x.1 (gradient R.L x.1) ∈
      (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Euc d) R.M x.1).map
        (NormedSpace.fromTangentSpace x.1).toLinearMap := by
    rw [riverTangentProj_def]; exact Submodule.neg_mem _ (Submodule.starProjection_apply_mem _ _)
  obtain ⟨w, hw_sub, hw_eq⟩ := hmem_sub
  rw [← hrange] at hw_sub; obtain ⟨v, hv⟩ := hw_sub
  have hv_eq : mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Euc d) (Subtype.val : R.M → Euc d) x v =
      -riverTangentProj R.M x.1 (gradient R.L x.1) := by
    have := congrArg (NormedSpace.fromTangentSpace x.1) hv
    rw [NormedSpace.fromTangentSpace_apply] at this; exact this.trans hw_eq
  exact ⟨v, hv_eq, fun v' hv' ↦
    hEmb.isImmersion.mfderiv_injective (by simp) x (hv'.trans hv_eq.symm)⟩

private noncomputable def refMVecField {d : ℕ} (R : RiverValleyLandscape d)
    [ChartedSpace (Fin 1 → ℝ) R.M]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Euc d) ∞ (Subtype.val : R.M → Euc d)) :
    (x : R.M) → TangentSpace 𝓘(ℝ, Fin 1 → ℝ) x :=
  fun x ↦ (exists_refMVec_unique R hEmb x).choose

private lemma mfderiv_subtypeVal_refMVecField {d : ℕ} (R : RiverValleyLandscape d)
    [ChartedSpace (Fin 1 → ℝ) R.M]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Euc d) ∞ (Subtype.val : R.M → Euc d))
    (x : R.M) :
    mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Euc d) (Subtype.val : R.M → Euc d) x (refMVecField R hEmb x) =
      -riverTangentProj R.M x.1 (gradient R.L x.1) :=
  (exists_refMVec_unique R hEmb x).choose_spec.1

private lemma refMVecField_ne_zero {d : ℕ} (R : RiverValleyLandscape d)
    [ChartedSpace (Fin 1 → ℝ) R.M]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Euc d) ∞ (Subtype.val : R.M → Euc d))
    (x : R.M) : refMVecField R hEmb x ≠ 0 := fun h0 ↦ by
  have heq := mfderiv_subtypeVal_refMVecField R hEmb x
  rw [h0, map_zero] at heq
  change (0 : Euc d) = -riverTangentProj R.M x.1 (gradient R.L x.1) at heq
  rw [zero_eq_neg] at heq; exact riverTangentProj_grad_ne_zero R x.2 heq

private lemma contMDiff_riverTangentProj_grad_near {d : ℕ} (R : RiverValleyLandscape d)
    [ChartedSpace (Fin 1 → ℝ) R.M]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Euc d) ∞ (Subtype.val : R.M → Euc d))
    (x : R.M) :
    ContMDiffAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Euc d) ∞
      (fun y : R.M ↦ -riverTangentProj R.M y.1 (gradient R.L y.1)) x := by
  obtain ⟨e, hxs, hslice, he_md, hesymm_md⟩ :=
    ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).1 R.M_submanifold).2 x.1 x.2
  let F := Fin 1 → ℝ; let G := Fin (Module.finrank ℝ (Euc d) - 1) → ℝ
  have he_cd : ContDiffOn ℝ ∞ e e.source := contMDiffOn_iff_contDiffOn.mp he_md
  have hesymm_cd : ContDiffOn ℝ ∞ e.symm e.target := contMDiffOn_iff_contDiffOn.mp hesymm_md
  let N_x : Set (Euc d) := e.source ∩ (fun z : Euc d ↦ ((e z).1, (0 : G))) ⁻¹' e.target
  have hNx_open : IsOpen N_x :=
    ((continuous_fst.comp_continuousOn e.continuousOn).prodMk
      continuousOn_const).isOpen_inter_preimage e.open_source e.open_target
  have hx_mem_Nx : x.1 ∈ N_x := ⟨hxs, by
    have hx2 : (e x.1).2 = 0 := by
      simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using (hslice.mem_iff hxs).1 x.2
    rw [mem_preimage, (Prod.ext rfl hx2.symm : ((e x.1).1, (0 : G)) = e x.1)]
    exact e.map_source hxs⟩
  let e₁ : F := fun _ ↦ 1; let ψ : F → Euc d := fun s ↦ e.symm (s, (0 : G))
  let S_tgt : Set F := {s : F | (s, (0 : G)) ∈ e.target}
  have hS_open : IsOpen S_tgt := e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hψ_cd : ContDiffOn ℝ ∞ ψ S_tgt :=
    hesymm_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hs ↦ hs
  let X_loc : Euc d → Euc d := fun z ↦ fderiv ℝ ψ (e z).1 e₁
  have hX_cd : ContDiffOn ℝ ∞ X_loc N_x := by
    have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ ψ) S_tgt := fun s hs ↦
      ((hψ_cd.contDiffAt (hS_open.mem_nhds hs)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
    exact (ContinuousLinearMap.apply ℝ (Euc d) e₁).contDiff.comp_contDiffOn
      (hfd_cd.comp ((contDiff_fst.comp_contDiffOn he_cd).mono inter_subset_left) fun _ hz ↦ hz.2)
  have hX_ne : ∀ z ∈ N_x, X_loc z ≠ 0 := fun z hz h0 ↦ by
    have hz_S : (e z).1 ∈ S_tgt := hz.2
    have hψ_diff := (hψ_cd.contDiffAt (hS_open.mem_nhds hz_S)).differentiableAt (by simp)
    have hp_diff : DifferentiableAt ℝ (fun w : Euc d ↦ (e w).1) (ψ (e z).1) :=
      differentiableAt_fst.comp _ ((he_cd.contDiffAt
        (e.open_source.mem_nhds (e.map_target hz.2))).differentiableAt (by simp))
    have hev_id : (fun s : F ↦ (e (ψ s)).1) =ᶠ[𝓝 (e z).1] id := by
      filter_upwards [hS_open.mem_nhds hz_S] with s hs; simp [ψ, e.right_inv hs]
    have hcomp : fderiv ℝ (fun w : Euc d ↦ (e w).1) (ψ (e z).1) (X_loc z) = e₁ := by
      have h1 := hp_diff.hasFDerivAt.comp (e z).1 hψ_diff.hasFDerivAt
      have h2 := congrArg (fun L : F →L[ℝ] F ↦ L e₁)
        (h1.fderiv.symm.trans (hev_id.fderiv_eq.trans (hasFDerivAt_id _).fderiv))
      dsimp only [F] at h2; simpa [X_loc] using h2
    rw [h0, map_zero] at hcomp; have h00 := congrFun hcomp.symm 0; norm_num [e₁] at h00
  let g_loc : Euc d → Euc d := fun z ↦
    -(⟪‖X_loc z‖⁻¹ • X_loc z, gradient R.L z⟫ • (‖X_loc z‖⁻¹ • X_loc z))
  have hg_loc_cd : ContDiffOn ℝ ∞ g_loc N_x := fun z hz ↦ by
    have hXz := hX_cd.contDiffAt (hNx_open.mem_nhds hz)
    have hu_cd := ((hXz.norm ℝ (hX_ne z hz)).inv (norm_ne_zero_iff.mpr (hX_ne z hz))).smul hXz
    exact ((hu_cd.inner ℝ (gradient_contDiff_infty R).contDiffAt).smul hu_cd).neg.contDiffWithinAt
  have heq_ev : (fun y : R.M ↦ -riverTangentProj R.M y.1 (gradient R.L y.1)) =ᶠ[𝓝 x]
      fun y : R.M ↦ g_loc y.1 := by
    filter_upwards [hEmb.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (hNx_open.mem_nhds hx_mem_Nx)] with y hy
    have hys : y.1 ∈ e.source := hy.1; have hy_S : (e y.1).1 ∈ S_tgt := hy.2
    have hy2 : (e y.1).2 = 0 := by
      simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using (hslice.mem_iff hys).1 y.2
    have hψ_self : ψ (e y.1).1 = y.1 := by
      dsimp [ψ]; rw [(Prod.ext rfl hy2.symm : ((e y.1).1, (0 : G)) = e y.1), e.left_inv hys]
    have hX_mem : X_loc y.1 ∈ (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Euc d) R.M y.1).map
        (NormedSpace.fromTangentSpace y.1).toLinearMap := by
      have hker := Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv (I := 𝓘(ℝ, Euc d))
        (r := ∞) (by simp) hys y.2 hslice he_md hesymm_md
      have he_diff := (he_cd.contDiffAt (e.open_source.mem_nhds hys)).differentiableAt (by simp)
      have hψ_diff := (hψ_cd.contDiffAt (hS_open.mem_nhds hy_S)).differentiableAt (by simp)
      have hev_id : (fun s : F ↦ (e (ψ s)).2) =ᶠ[𝓝 (e y.1).1] fun _ ↦ (0 : G) := by
        filter_upwards [hS_open.mem_nhds hy_S] with s hs; simp [ψ, e.right_inv hs]
      have hsnd0 : (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, F × G) e y.1
          ((NormedSpace.fromTangentSpace y.1).symm (X_loc y.1))).2 = 0 := by
        rw [← hψ_self] at he_diff
        have hcomp := ((ContinuousLinearMap.snd ℝ F G).hasFDerivAt.comp _
          he_diff.hasFDerivAt).comp (e y.1).1 hψ_diff.hasFDerivAt
        have h2 := congrArg (fun L : F →L[ℝ] G ↦ L e₁)
          (hcomp.fderiv.symm.trans (hev_id.fderiv_eq.trans (hasFDerivAt_const _ _).fderiv))
        rw [← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply,
          NormedSpace.fromTangentSpace_symm_apply]
        dsimp only [F, G] at h2 ⊢; simpa [X_loc, hψ_self] using h2
      refine ⟨(NormedSpace.fromTangentSpace y.1).symm (X_loc y.1), ?_, by simp⟩
      rw [hker]; exact hsnd0
    let u := ‖X_loc y.1‖⁻¹ • X_loc y.1
    have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm (hX_ne y.1 hy)
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
    let T := (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Euc d) R.M y.1).map
      (NormedSpace.fromTangentSpace y.1).toLinearMap
    have hfin_T : Module.finrank ℝ T = 1 := by
      dsimp only [T]
      rw [LinearEquiv.finrank_map_eq (NormedSpace.fromTangentSpace y.1).toLinearEquiv,
        R.M_submanifold.finrank_submanifoldTangentSubspace (by simp) y.2]
    have hT_span : T = Submodule.span ℝ {u} :=
      (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem u T).mpr
        (T.smul_mem _ hX_mem)) (by rw [finrank_span_singleton hu_ne, hfin_T])).symm
    rw [riverTangentProj_def]
    exact congrArg Neg.neg (starProjection_eq_inner_smul (T.smul_mem _ hX_mem) hu_norm hT_span)
  exact ((hg_loc_cd.contDiffAt (hNx_open.mem_nhds hx_mem_Nx)).contMDiffAt.comp x
    (hEmb.contMDiff x)).congr_of_eventuallyEq heq_ev

private lemma mvfderiv_extChartAt_eq_trivializationAt {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (x y : M) (w : TangentSpace I y) (hy : y ∈ (chartAt H x).source) :
    mvfderiv I (extChartAt I x) y w =
      (trivializationAt E (TangentSpace I) x ⟨y, w⟩).2 := by
  have h1 : (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y w =
      (trivializationAt E (TangentSpace I) x ⟨y, w⟩).2 :=
    (trivializationAt E (TangentSpace I) x).continuousLinearMapAt_apply_of_mem (R := ℝ)
      (by simpa using hy) w
  have h2 : (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y w =
      mfderiv I 𝓘(ℝ, E) (extChartAt I x) y w :=
    DFunLike.congr_fun (TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hy) w
  exact (mvfderiv_apply_eq_mfderiv_apply (extChartAt I x) y w).trans (h2.symm.trans h1)

private lemma exists_localDiffeo_slice_proj {d : ℕ} (R : RiverValleyLandscape d)
    [ChartedSpace (Fin 1 → ℝ) R.M] [IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ R.M]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Euc d) ∞ (Subtype.val : R.M → Euc d))
    (x : R.M) :
    ∃ (U_x : Set (Euc d)) (p : Euc d → (Fin 1 → ℝ)),
      IsOpen U_x ∧ x.1 ∈ U_x ∧ ContDiffOn ℝ ∞ p U_x ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) ∞ (p ∘ Subtype.val) x := by
  obtain ⟨e, hxs, hslice, he_md, hesymm_md⟩ :=
    ((Manifold.isEmbeddedSubmanifold_def _ _ _ _).1 R.M_submanifold).2 x.1 x.2
  let G := Fin (Module.finrank ℝ (Euc d) - 1) → ℝ
  have he_cd : ContDiffOn ℝ ∞ e e.source := contMDiffOn_iff_contDiffOn.mp he_md
  have hesymm_cd : ContDiffOn ℝ ∞ e.symm e.target := contMDiffOn_iff_contDiffOn.mp hesymm_md
  let p : Euc d → (Fin 1 → ℝ) := fun z ↦ (e z).1
  have hp_cd : ContDiffOn ℝ ∞ p e.source := contDiff_fst.comp_contDiffOn he_cd
  have hf_cd : ContMDiffOn 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) ∞ (p ∘ Subtype.val)
      (Subtype.val ⁻¹' e.source) :=
    hp_cd.contMDiffOn.comp hEmb.contMDiff.contMDiffOn fun _ hy ↦ hy
  have hf_inj : Function.Injective (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ)
      (p ∘ Subtype.val) x) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have he_d := (he_cd.contDiffAt (e.open_source.mem_nhds hxs)).differentiableAt (by simp)
    have hes_d := (hesymm_cd.contDiffAt
      (e.open_target.mem_nhds (e.map_source hxs))).differentiableAt (by simp)
    let w : Euc d := mvfderiv 𝓘(ℝ, Fin 1 → ℝ) (Subtype.val : R.M → Euc d) x v
    have hv_fst : (fderiv ℝ e x.1 w).1 = 0 := by
      have hp_d : DifferentiableAt ℝ p x.1 :=
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) G).differentiableAt.comp _ he_d
      have hmf := TauCeti.mvfderiv_comp_apply_of_differentiableAt hp_d
        ((hEmb.contMDiff x).mdifferentiableAt (by simp)) v
      have hfp : fderiv ℝ p x.1 =
          (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) G).comp (fderiv ℝ e x.1) :=
        ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) G).hasFDerivAt.comp x.1
          he_d.hasFDerivAt).fderiv
      rw [mvfderiv_apply_eq_mfderiv_apply, hv] at hmf
      change (0 : Fin 1 → ℝ) = fderiv ℝ p x.1 w at hmf
      rw [hfp, ContinuousLinearMap.comp_apply] at hmf; exact hmf.symm
    have hv_snd : (fderiv ℝ e x.1 w).2 = 0 := by
      have hrange := Manifold.range_mfderiv_subtypeVal_eq_submanifoldTangentSubspace
        (I := 𝓘(ℝ, Euc d)) (r := ∞) (by simp) R.M_submanifold hEmb (by simp) x
      have hker := Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv (I := 𝓘(ℝ, Euc d))
        (r := ∞) (by simp) hxs x.2 hslice he_md hesymm_md
      have hw_mem : mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Euc d) (Subtype.val : R.M → Euc d) x v ∈
          LinearMap.ker ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) G).comp
            (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, (Fin 1 → ℝ) × G) e x.1)).toLinearMap := by
        rw [← hker, ← hrange]; exact ⟨v, rfl⟩
      let vE : TangentSpace 𝓘(ℝ, Euc d) x.1 :=
        mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Euc d) (Subtype.val : R.M → Euc d) x v
      have hw_mem' : (mfderiv 𝓘(ℝ, Euc d) 𝓘(ℝ, (Fin 1 → ℝ) × G) e x.1 vE).2 = 0 := hw_mem
      rw [← mvfderiv_apply_eq_mfderiv_apply e x.1 vE, TauCeti.mvfderiv_eq_fderiv_apply] at hw_mem'
      exact (congrArg (fun u : Euc d ↦ (fderiv ℝ e x.1 u).2)
        (mvfderiv_apply_eq_mfderiv_apply (Subtype.val : R.M → Euc d) x v)).trans hw_mem'
    have hid : (fderiv ℝ e.symm (e x.1)).comp (fderiv ℝ e x.1) =
        ContinuousLinearMap.id ℝ (Euc d) := by
      have hev : e.symm ∘ e =ᶠ[𝓝 x.1] id := by
        filter_upwards [e.open_source.mem_nhds hxs] with z hz; exact e.left_inv hz
      exact (hes_d.hasFDerivAt.comp x.1 he_d.hasFDerivAt).fderiv.symm.trans
        (hev.fderiv_eq.trans (hasFDerivAt_id x.1).fderiv)
    have hw0 : w = 0 := by
      have hp0 : fderiv ℝ e x.1 w = (0, 0) := Prod.ext hv_fst hv_snd
      simpa [← ContinuousLinearMap.comp_apply, hid, Prod.mk_zero_zero] using
        congrArg (fderiv ℝ e.symm (e x.1)) hp0
    have hw0' : mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Euc d) (Subtype.val : R.M → Euc d) x v = 0 := by
      rw [← mvfderiv_apply_eq_mfderiv_apply]; exact hw0
    exact hEmb.isImmersion.mfderiv_injective (by simp) x (hw0'.trans (map_zero _).symm)
  exact ⟨e.source, p, e.open_source, hxs, hp_cd,
    TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hf_cd (e.open_source.preimage
      continuous_subtype_val) hxs
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, Fin 1 → ℝ)) (x := x))
      (by simp) hf_inj rfl⟩

private lemma contMDiff_refMVecField {d : ℕ} (R : RiverValleyLandscape d)
    [ChartedSpace (Fin 1 → ℝ) R.M] [IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ R.M]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Euc d) ∞ (Subtype.val : R.M → Euc d)) :
    ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ).tangent ∞
      (fun x : R.M ↦ (⟨x, refMVecField R hEmb x⟩ : TangentBundle 𝓘(ℝ, Fin 1 → ℝ) R.M)) := by
  have _ : IsManifold 𝓘(ℝ, Fin 1 → ℝ) 1 R.M := IsManifold.of_le (n := ∞) (by simp)
  intro x; rw [Bundle.contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_id, ?_⟩
  obtain ⟨U_x, p, hUx_open, hxUx, hp_cd, hf_ld⟩ := exists_localDiffeo_slice_proj R hEmb x
  let f : R.M → (Fin 1 → ℝ) := p ∘ Subtype.val
  let U₁ : Set R.M := Subtype.val ⁻¹' U_x
  have hU₁_open : IsOpen U₁ := hUx_open.preimage continuous_subtype_val
  have hf_cd : ContMDiffOn 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) ∞ f U₁ :=
    hp_cd.contMDiffOn.comp hEmb.contMDiff.contMDiffOn fun _ hy ↦ hy
  let h : (Fin 1 → ℝ) → (Fin 1 → ℝ) := extChartAt 𝓘(ℝ, Fin 1 → ℝ) x ∘ hf_ld.localInverse
  have hh_cd : ContDiffAt ℝ ∞ h (f x) := by
    have h_ext : ContMDiffAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin 1 → ℝ) ∞
        (extChartAt 𝓘(ℝ, Fin 1 → ℝ) x) (hf_ld.localInverse (f x)) := by
      rw [show f x = (p ∘ Subtype.val) x from rfl,
        hf_ld.localInverse_left_inv hf_ld.localInverse_mem_target]
      exact contMDiffAt_extChartAt (I := 𝓘(ℝ, Fin 1 → ℝ)) (x := x)
    exact contMDiffAt_iff_contDiffAt.mp (h_ext.comp (f x) hf_ld.contMDiffAt_localInverse)
  have hcomp_ev : h ∘ f =ᶠ[𝓝 x] extChartAt 𝓘(ℝ, Fin 1 → ℝ) x := by
    filter_upwards [hf_ld.localInverse_eventuallyEq_left] with y hy
    simp only [h, f, Function.comp_apply, id_eq] at hy ⊢; rw [hy]
  have htriv_ev : (fun y : R.M ↦
      (trivializationAt (Fin 1 → ℝ) (TangentSpace 𝓘(ℝ, Fin 1 → ℝ)) x
        ⟨y, refMVecField R hEmb y⟩).2) =ᶠ[𝓝 x]
      fun y : R.M ↦ fderiv ℝ h (f y)
        (fderiv ℝ p y.1 (-riverTangentProj R.M y.1 (gradient R.L y.1))) := by
    obtain ⟨U₃, hU₃_eq, hU₃_open, hxU₃⟩ := _root_.eventually_nhds_iff.mp hcomp_ev
    have hf_cont_x : ContinuousAt f x := hf_cd.continuousOn.continuousAt (hU₁_open.mem_nhds hxUx)
    have hD_h_nhds : ∀ᶠ s : (Fin 1 → ℝ) in 𝓝 (f x), DifferentiableAt ℝ h s :=
      ((hh_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
        fun _ hs ↦ hs.differentiableAt (by simp)
    filter_upwards [(chart_source_mem_nhds (Fin 1 → ℝ) x), (hU₁_open.mem_nhds hxUx),
      (hU₃_open.mem_nhds hxU₃), hf_cont_x.preimage_mem_nhds hD_h_nhds] with
      y hy_chart hy_U₁ hy_U₃ hy_Dh
    have h_germ : extChartAt 𝓘(ℝ, Fin 1 → ℝ) x =ᶠ[𝓝 y] h ∘ f := by
      filter_upwards [hU₃_open.mem_nhds hy_U₃] with z hz; exact (hU₃_eq z hz).symm
    rw [← mvfderiv_extChartAt_eq_trivializationAt x y (refMVecField R hEmb y) hy_chart,
      h_germ.mvfderiv_eq]
    have hf_md := (hf_cd.contMDiffAt (hU₁_open.mem_nhds hy_U₁)).mdifferentiableAt (by simp)
    have hp_d := (hp_cd.contDiffAt (hUx_open.mem_nhds hy_U₁)).differentiableAt (by simp)
    rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hy_Dh hf_md,
      show f = p ∘ Subtype.val from rfl,
      TauCeti.mvfderiv_comp_apply_of_differentiableAt hp_d
        ((hEmb.contMDiff y).mdifferentiableAt (by simp)),
      mvfderiv_apply_eq_mfderiv_apply, mfderiv_subtypeVal_refMVecField]
  have hDh_at := (hh_cd.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp x
    (hf_cd.contMDiffAt (hU₁_open.mem_nhds hxUx))
  have hDp_at := ((hp_cd.contDiffAt (hUx_open.mem_nhds hxUx)).fderiv_right (m := ∞)
    (by simp)).contMDiffAt.comp x (hEmb.contMDiff x)
  exact (hDh_at.clm_apply (hDp_at.clm_apply
    (contMDiff_riverTangentProj_grad_near R hEmb x))).congr_of_eventuallyEq htriv_ev

/-- Global reference gradient flow $x(t)$ on $\mathcal{M}$ (`eq: manifold parametrization`,
`tex/preliminaries.tex:73-82`), solving $\frac{\mathrm{d}}{\mathrm{d}t} x(t) =
-\mathbf{P}_{\mathcal{M}}(x(t)) \nabla L(x(t))$ with $x(0) = x_0 \in \mathcal{M}$ (and
constant $x_0$ for $x_0 \notin \mathcal{M}$). -/
noncomputable def refFlow {d : ℕ} (R : RiverValleyLandscape d)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  let _ := Classical.propDecidable
  let _ := (riverManifoldData R).1
  have _ := (riverManifoldData R).2.1
  if hx : x₀ ∈ R.M then
    (TauCeti.flowOf (I := 𝓘(ℝ, Fin 1 → ℝ)) (M := R.M)
      (refMVecField R (riverManifoldData R).2.2) t ⟨x₀, hx⟩ : EuclideanSpace ℝ (Fin d))
  else x₀

private lemma refFlow_eq_flowOf {d : ℕ} (R : RiverValleyLandscape d)
    {x₀ : Euc d} (hx : x₀ ∈ R.M) (t : ℝ) :
    let _ := (riverManifoldData R).1
    have _ := (riverManifoldData R).2.1
    refFlow R x₀ t = (TauCeti.flowOf (I := 𝓘(ℝ, Fin 1 → ℝ)) (M := R.M)
      (refMVecField R (riverManifoldData R).2.2) t ⟨x₀, hx⟩ : Euc d) := by
  dsimp only [refFlow]; exact dite_eq_left hx

/-- At time `t = 0`, `refFlow R x₀ 0 = x₀`. -/
@[simp]
theorem refFlow_zero {d : ℕ} (R : RiverValleyLandscape d)
    (x₀ : EuclideanSpace ℝ (Fin d)) : refFlow R x₀ 0 = x₀ := by
  classical
  by_cases hx : x₀ ∈ R.M
  · let _ := (riverManifoldData R).1; have _ := (riverManifoldData R).2.1
    rw [refFlow_eq_flowOf R hx 0, TauCeti.flowOf_zero]
  · simp [refFlow, hx]

/-- When `x₀ ∈ R.M`, `refFlow R x₀ t` remains on `R.M` for every real time `t : ℝ`. -/
theorem refFlow_mem_M {d : ℕ} (R : RiverValleyLandscape d)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ R.M) (t : ℝ) :
    refFlow R x₀ t ∈ R.M := by
  let _ := (riverManifoldData R).1; have _ := (riverManifoldData R).2.1
  rw [refFlow_eq_flowOf R hx₀ t]
  exact (TauCeti.flowOf (I := 𝓘(ℝ, Fin 1 → ℝ)) (M := R.M)
    (refMVecField R (riverManifoldData R).2.2) t ⟨x₀, hx₀⟩).2

private lemma isCompact_preimage_M_inter_closedBall {d : ℕ} (R : RiverValleyLandscape d)
    (x₀ : Euc d) (r : ℝ) :
    IsCompact ((Subtype.val : R.M → Euc d) ⁻¹' (R.M ∩ Metric.closedBall x₀ r)) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  convert (isCompact_closedBall x₀ r).inter_left (isClosed_M R) using 1
  ext z; exact ⟨fun ⟨w, hw, hzw⟩ ↦ hzw ▸ hw, fun hz ↦ ⟨⟨z, hz.1⟩, hz, rfl⟩⟩

private lemma maximalIntegralCurveInterval_refMVecField_eq_univ {d : ℕ}
    (R : RiverValleyLandscape d) [ChartedSpace (Fin 1 → ℝ) R.M]
    [IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ R.M]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Euc d) ∞ (Subtype.val : R.M → Euc d))
    (x₀ : R.M) :
    maximalIntegralCurveInterval (I := 𝓘(ℝ, Fin 1 → ℝ)) (refMVecField R hEmb) x₀ = Set.univ := by
  have _ : IsManifold 𝓘(ℝ, Fin 1 → ℝ) 1 R.M := IsManifold.of_le (n := ∞) (by simp)
  have hvM := (contMDiff_refMVecField R hEmb).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let γM := maximalIntegralCurve (I := 𝓘(ℝ, Fin 1 → ℝ)) (refMVecField R hEmb) x₀
  let J := maximalIntegralCurveInterval (I := 𝓘(ℝ, Fin 1 → ℝ)) (refMVecField R hEmb) x₀
  have hJ_open : IsOpen J := isOpen_maximalIntegralCurveInterval
  have hJ_ord : J.OrdConnected := ordConnected_maximalIntegralCurveInterval
  have h0J : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hvM.contMDiffAt
  have hγ_ic := isMIntegralCurveOn_maximalIntegralCurve hvM (x := x₀)
  have hγ_deriv : ∀ t ∈ J, HasDerivAt (fun r ↦ (γM r : EuclideanSpace ℝ (Fin d)))
      (-riverTangentProj R.M (γM t).1 (gradient R.L (γM t).1)) t := fun t ht ↦ by
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve
      ((hEmb.contMDiff (γM t)).mdifferentiableAt (by simp))
      ((hγ_ic t ht).hasMFDerivAt (hJ_open.mem_nhds ht))
    rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_subtypeVal_refMVecField] at hd; exact hd
  have hspeed : ∀ t ∈ J, ‖-riverTangentProj R.M (γM t).1 (gradient R.L (γM t).1)‖ ≤
      R.g_max / 3 := fun t _ ↦ by
    rw [norm_neg, riverTangentProj_def]
    exact (Submodule.norm_starProjection_apply_le _ _).trans (R.grad_norm_le_of_mem_M (γM t).2)
  have hbd_γ : ∀ t ∈ J, ‖(γM t : Euc d) - x₀.1‖ ≤ (R.g_max / 3) * |t| := fun t ht ↦ by
    have hseg : segment ℝ (0 : ℝ) t ⊆ J := fun s hs ↦ by
      rcases le_total 0 t with ht0 | ht0
      · rw [segment_eq_Icc ht0] at hs; exact hJ_ord.out h0J ht hs
      · rw [segment_symm, segment_eq_Icc ht0] at hs; exact hJ_ord.out ht h0J hs
    have hmvt := (convex_segment (0 : ℝ) t).norm_image_sub_le_of_norm_deriv_le
      (fun s hs ↦ (hγ_deriv s (hseg hs)).differentiableAt)
      (fun s hs ↦ by rw [(hγ_deriv s (hseg hs)).deriv]; exact hspeed s (hseg hs))
      (left_mem_segment ℝ 0 t) (right_mem_segment ℝ 0 t)
    have hγ0 : (γM 0 : Euc d) = x₀.1 := by simp [γM, maximalIntegralCurve_zero]
    simpa only [hγ0, sub_zero, Real.norm_eq_abs] using hmvt
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  have hnot_up : ¬ BddAbove J := fun hbdd ↦ by
    have hlub := isLUB_csSup ⟨0, h0J⟩ hbdd
    have hb_pos : 0 < sSup J :=
      lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
    obtain ⟨t, ht_Ioo, ht_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos)
      (eventually_notMem_nhdsLT_maximalIntegralCurve hvM hlub
        (isCompact_preimage_M_inter_closedBall R x₀.1 ((R.g_max / 3) * sSup J)))).exists
    obtain ⟨r, hr, htr, -⟩ := hlub.exists_between ht_Ioo.2
    refine ht_notK ⟨(γM t).2, (hbd_γ t (hJ_ord.out h0J hr ⟨ht_Ioo.1.le, htr.le⟩)).trans ?_⟩
    rw [abs_of_pos ht_Ioo.1]
    exact mul_le_mul_of_nonneg_left ht_Ioo.2.le (div_nonneg R.g_max_pos.le (by norm_num))
  have hnot_low : ¬ BddBelow J := fun hbdd ↦ by
    have hglb := isGLB_csInf ⟨0, h0J⟩ hbdd
    have ha_neg : sInf J < 0 :=
      lt_of_le_of_lt (hglb.1 (hball ⟨by linarith, by linarith⟩)) (neg_lt_zero.mpr (half_pos hε))
    obtain ⟨t, ht_Ioo, ht_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT ha_neg)
      (eventually_notMem_nhdsGT_maximalIntegralCurve hvM hglb
        (isCompact_preimage_M_inter_closedBall R x₀.1 ((R.g_max / 3) * |sInf J|)))).exists
    obtain ⟨r, hr, -, hrt⟩ := hglb.exists_between ht_Ioo.1
    refine ht_notK ⟨(γM t).2, (hbd_γ t (hJ_ord.out hr h0J ⟨hrt.le, ht_Ioo.2.le⟩)).trans ?_⟩
    rw [abs_of_neg ht_Ioo.2, abs_of_neg ha_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [ht_Ioo.1])
      (div_nonneg R.g_max_pos.le (by norm_num))
  exact maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow hnot_up hnot_low

private lemma mem_flowDomain_refMVecField {d : ℕ} (R : RiverValleyLandscape d)
    [ChartedSpace (Fin 1 → ℝ) R.M] [IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ R.M]
    (hEmb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Euc d) ∞ (Subtype.val : R.M → Euc d))
    (t : ℝ) (x : R.M) :
    (t, x) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, Fin 1 → ℝ)) (refMVecField R hEmb) := by
  rw [TauCeti.mem_flowDomain, maximalIntegralCurveInterval_refMVecField_eq_univ]; trivial

/-- For any `x₀ ∈ R.M` and `t : ℝ`, `refFlow R x₀` satisfies the reference gradient flow ODE
`HasDerivAt (refFlow R x₀)
  (-riverTangentProj R.M (refFlow R x₀ t) (gradient R.L (refFlow R x₀ t))) t`. -/
theorem hasDerivAt_refFlow {d : ℕ} (R : RiverValleyLandscape d)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ R.M) (t : ℝ) :
    HasDerivAt (refFlow R x₀)
      (-riverTangentProj R.M (refFlow R x₀ t) (gradient R.L (refFlow R x₀ t))) t := by
  let _ := (riverManifoldData R).1; have _ := (riverManifoldData R).2.1
  have _ : IsManifold 𝓘(ℝ, Fin 1 → ℝ) 1 R.M := IsManifold.of_le (n := ∞) (by simp)
  have hvM := (contMDiff_refMVecField R (riverManifoldData R).2.2).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hd := TauCeti.hasDerivAt_comp_flowOf (I := 𝓘(ℝ, Fin 1 → ℝ)) (M := R.M) hvM
    (mem_flowDomain_refMVecField R _ t ⟨x₀, hx₀⟩)
    (((riverManifoldData R).2.2.contMDiff _).mdifferentiableAt (by simp))
  rw [show (fun s ↦ (TauCeti.flowOf (I := 𝓘(ℝ, Fin 1 → ℝ)) (M := R.M)
      (refMVecField R (riverManifoldData R).2.2) s ⟨x₀, hx₀⟩ : Euc d)) = refFlow R x₀ from
    funext fun s ↦ (refFlow_eq_flowOf R hx₀ s).symm, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_subtypeVal_refMVecField, ← refFlow_eq_flowOf R hx₀ t] at hd
  exact hd

/-- Group property `refFlow R x₀ (s + t) = refFlow R (refFlow R x₀ s) t` for all `s, t : ℝ`. -/
theorem refFlow_add {d : ℕ} (R : RiverValleyLandscape d)
    (x₀ : EuclideanSpace ℝ (Fin d)) (s t : ℝ) :
    refFlow R x₀ (s + t) = refFlow R (refFlow R x₀ s) t := by
  classical
  by_cases hx : x₀ ∈ R.M
  · let _ := (riverManifoldData R).1; have _ := (riverManifoldData R).2.1
    have _ : IsManifold 𝓘(ℝ, Fin 1 → ℝ) 1 R.M := IsManifold.of_le (n := ∞) (by simp)
    have hvM := (contMDiff_refMVecField R (riverManifoldData R).2.2).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)
    have hadd := (TauCeti.flowOf_add (I := 𝓘(ℝ, Fin 1 → ℝ)) (M := R.M) hvM
      (mem_flowDomain_refMVecField R _ s ⟨x₀, hx⟩)
      (mem_flowDomain_refMVecField R _ t _)).2
    rw [show TauCeti.flowOf (I := 𝓘(ℝ, Fin 1 → ℝ)) (M := R.M)
        (refMVecField R (riverManifoldData R).2.2) s ⟨x₀, hx⟩ =
        ⟨refFlow R x₀ s, refFlow_mem_M R hx s⟩ from Subtype.ext (refFlow_eq_flowOf R hx s).symm]
      at hadd
    rw [refFlow_eq_flowOf R hx (s + t), refFlow_eq_flowOf R (refFlow_mem_M R hx s) t]
    exact (congrArg Subtype.val hadd).symm
  · simp [refFlow, hx]

/-- Loss `R.L` decreases strictly along `refFlow R x₀` whenever `x₀ ∈ R.M`. -/
theorem strictAnti_loss_refFlow {d : ℕ} (R : RiverValleyLandscape d)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ R.M) :
    StrictAnti (fun t ↦ R.L (refFlow R x₀ t)) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ R.L (refFlow R x₀ s))
      (-‖riverTangentProj R.M (refFlow R x₀ t) (gradient R.L (refFlow R x₀ t))‖ ^ 2) t := by
    intro t
    have hL_d : HasFDerivAt R.L (innerSL ℝ (gradient R.L (refFlow R x₀ t))) (refFlow R x₀ t) :=
      ((R.L_contDiff_two.differentiable (by norm_num) _).hasGradientAt).hasFDerivAt
    refine (hL_d.comp_hasDerivAt t (hasDerivAt_refFlow R hx₀ t)).congr_deriv ?_
    rw [innerSL_apply_apply, inner_neg_right, neg_inj]
    let x := refFlow R x₀ t
    let T := (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Euc d) R.M x).map
      (NormedSpace.fromTangentSpace x).toLinearMap
    rw [riverTangentProj_def]
    change ⟪gradient R.L x, T.starProjection (gradient R.L x)⟫ =
      ‖T.starProjection (gradient R.L x)‖ ^ 2
    have h_orth : ⟪Tᗮ.starProjection (gradient R.L x), T.starProjection (gradient R.L x)⟫ = 0 := by
      rw [Submodule.starProjection_orthogonal_val]
      exact T.starProjection_inner_eq_zero _ _ (T.starProjection_apply_mem _)
    nth_rw 1 [← T.starProjection_add_starProjection_orthogonal (gradient R.L x)]
    rw [inner_add_left, h_orth, add_zero, real_inner_self_eq_norm_sq]
  refine strictAnti_of_hasDerivAt_neg hderiv fun t ↦
    neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr
      (riverTangentProj_grad_ne_zero R (refFlow_mem_M R hx₀ t))))

/-- `refFlow R x₀ : ℝ → EuclideanSpace ℝ (Fin d)` is globally injective for `x₀ ∈ R.M`. -/
theorem refFlow_injective {d : ℕ} (R : RiverValleyLandscape d)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ R.M) :
    Function.Injective (refFlow R x₀) :=
  fun _ _ hst ↦ (strictAnti_loss_refFlow R hx₀).injective (congrArg R.L hst)

/-- Existence and chain-rule derivative of the continuous reparametrization `S(t)` satisfying
`refFlow R x₀ (S t) = riverProj R (w t)` along any continuous path `w` on `[0, ∞)` staying in
the projection domain (`eq: x S t phi`, `tex/proof.tex:36-39`). -/
theorem exists_reparam_refFlow {d : ℕ} (R : RiverValleyLandscape d)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ R.M)
    {w : ℝ → EuclideanSpace ℝ (Fin d)} (hwc : ContinuousOn w (Set.Ici 0))
    (hw0 : w 0 = x₀)
    (hw : ∀ t ≥ 0, Metric.ball (w t) (2 * R.g_max / R.γ) ⊆ R.U ∧
      ‖sharpProj R.v_d (w t) (gradient R.L (w t))‖ < R.g_max) :
    ∃ S : ℝ → ℝ, S 0 = 0 ∧ ContinuousOn S (Set.Ici 0) ∧
      (∀ t ≥ 0, refFlow R x₀ (S t) = riverProj R (w t)) ∧
      (∀ t > 0, ∀ w' : EuclideanSpace ℝ (Fin d), HasDerivAt w w' t →
        ∃ s' : ℝ, HasDerivAt S s' t ∧
          s' • (-riverTangentProj R.M (refFlow R x₀ (S t))
            (gradient R.L (refFlow R x₀ (S t)))) =
            fderiv ℝ (riverProj R) (w t) w') := by
  classical
  let _ := (riverManifoldData R).1; have _ := (riverManifoldData R).2.1
  have _ : IsManifold 𝓘(ℝ, Fin 1 → ℝ) 1 R.M := IsManifold.of_le (n := ∞) (by simp)
  have hvM := (contMDiff_refMVecField R (riverManifoldData R).2.2).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let orbit : (p : Euc d) → p ∈ R.M → ℝ → R.M := fun p hp s ↦
    ⟨refFlow R p s, refFlow_mem_M R hp s⟩
  have horbit_ld : ∀ (p : Euc d) (hp : p ∈ R.M),
      IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ, Fin 1 → ℝ) 1 (orbit p hp) := fun p hp ↦ by
    have horbit_eq : orbit p hp = fun s ↦ TauCeti.flowOf (I := 𝓘(ℝ, Fin 1 → ℝ)) (M := R.M)
        (refMVecField R (riverManifoldData R).2.2) s ⟨p, hp⟩ :=
      funext fun s ↦ Subtype.ext (refFlow_eq_flowOf R hp s)
    have hcd_flow := TauCeti.contMDiffOn_flowOf (I := 𝓘(ℝ, Fin 1 → ℝ)) (M := R.M)
      (n := (1 : ℕ∞)) le_rfl hvM
    have hcd : ContMDiff 𝓘(ℝ) 𝓘(ℝ, Fin 1 → ℝ) 1 (orbit p hp) := by
      rw [horbit_eq]; intro s
      exact (hcd_flow.contMDiffAt ((TauCeti.isOpen_flowDomain hvM).mem_nhds
        (mem_flowDomain_refMVecField R _ s ⟨p, hp⟩))).comp s
        (contMDiffAt_id.prodMk contMDiffAt_const)
    rw [isLocalDiffeomorph_iff]; intro s
    have hinj : Function.Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin 1 → ℝ) (orbit p hp) s) := by
      have h1 : mfderiv 𝓘(ℝ) 𝓘(ℝ, Fin 1 → ℝ) (orbit p hp) s
          ((NormedSpace.fromTangentSpace s).symm (1 : ℝ)) =
          refMVecField R (riverManifoldData R).2.2 (orbit p hp s) := by
        rw [NormedSpace.fromTangentSpace_symm_apply, horbit_eq]
        simpa using TauCeti.mfderiv_flowOf_trajectory_apply hvM
          (mem_flowDomain_refMVecField R _ s ⟨p, hp⟩) (1 : ℝ)
      intro a b hab
      let r : ℝ := NormedSpace.fromTangentSpace s (a - b)
      have hab_eq : a - b = r • (NormedSpace.fromTangentSpace s).symm (1 : ℝ) :=
        (NormedSpace.fromTangentSpace s).injective (by simp [r])
      have hlin : r • refMVecField R (riverManifoldData R).2.2 (orbit p hp s) = 0 := by
        rw [← h1, ← map_smul, ← hab_eq, map_sub, hab, sub_self]
      rcases smul_eq_zero.mp hlin with h0 | h0
      · exact sub_eq_zero.mp ((NormedSpace.fromTangentSpace s).injective (by simpa [r] using h0))
      · exact absurd h0 (refMVecField_ne_zero R (riverManifoldData R).2.2 (orbit p hp s))
    exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hcd.contMDiffOn isOpen_univ (mem_univ s)
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ)) (x := s)) le_rfl hinj (by simp)
  have hrange_open : IsOpen (Set.range (orbit x₀ hx₀)) := (horbit_ld x₀ hx₀).isOpen_range
  have hrange_closed : IsClosed (Set.range (orbit x₀ hx₀)) := by
    rw [← closure_subset_iff_isClosed]; intro q hq
    obtain ⟨y, ⟨r, hr⟩, ⟨s, hs⟩⟩ := mem_closure_iff_nhds.mp hq _
      ((horbit_ld q.1 q.2).isOpen_range.mem_nhds ⟨0, Subtype.ext (refFlow_zero R q.1)⟩)
    have hflow_eq : refFlow R q.1 r = refFlow R x₀ s := congrArg Subtype.val (hr.trans hs.symm)
    refine ⟨s + (-r), Subtype.ext ?_⟩
    dsimp only [orbit]; rw [refFlow_add, ← hflow_eq, ← refFlow_add, add_neg_cancel, refFlow_zero]
  let γ : ℝ → R.M := fun t ↦ if ht : 0 ≤ t then
      ⟨riverProj R (w t), (lem_existence_of_projection_1_2_3 R (hw t ht).1 (hw t ht).2).1.2⟩
    else ⟨x₀, hx₀⟩
  have hγ_val : ∀ t ≥ 0, (γ t : Euc d) = riverProj R (w t) := fun t ht ↦ by simp [γ, ht]
  have hγ_cont : ContinuousOn γ (Set.Ici 0) := fun t ht ↦
    Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr
      (((differentiableAt_riverProj R (hw t ht).1 (hw t ht).2).continuousAt.comp_continuousWithinAt
        (hwc t ht)).congr (fun r hr ↦ hγ_val r hr) (hγ_val t ht))
  have hγ_range : ∀ t ≥ 0, γ t ∈ Set.range (orbit x₀ hx₀) := by
    have h0_mem : γ 0 ∈ Set.range (orbit x₀ hx₀) := ⟨0, Subtype.ext (by
      dsimp only [orbit]; rw [hγ_val 0 le_rfl, hw0, riverProj_eq_self_of_mem R hx₀, refFlow_zero])⟩
    rcases (isPreconnected_Ici.image γ hγ_cont).subset_or_subset hrange_open
      hrange_closed.isOpen_compl disjoint_compl_right (Set.union_compl_self _ ▸ Set.subset_univ _)
      with h_in | h_out
    · exact fun t ht ↦ h_in ⟨t, ht, rfl⟩
    · exact absurd h0_mem (h_out ⟨0, le_rfl, rfl⟩)
  let S : ℝ → ℝ := fun t ↦ if ht : 0 ≤ t then (hγ_range t ht).choose else 0
  have hS_eq : ∀ t ≥ 0, refFlow R x₀ (S t) = riverProj R (w t) := fun t ht ↦ by
    simpa only [S, dite_eq_left ht, hγ_val t ht] using
      congrArg Subtype.val (hγ_range t ht).choose_spec
  have hS0 : S 0 = 0 := refFlow_injective R hx₀ (by
    rw [hS_eq 0 le_rfl, hw0, riverProj_eq_self_of_mem R hx₀, refFlow_zero])
  have hS_loc : ∀ t ≥ 0, ∃ Φ : R.M → ℝ, ContMDiffAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ) 1 Φ (γ t) ∧
      (∀ᶠ r in 𝓝[Set.Ici 0] t, S r = Φ (γ r)) := fun t ht ↦ by
    let hld := (horbit_ld x₀ hx₀) (S t); let Φ := hld.localInverse
    have hΦ_at : orbit x₀ hx₀ (S t) = γ t := Subtype.ext ((hS_eq t ht).trans (hγ_val t ht).symm)
    have hΦ_src : γ t ∈ Φ.source := by rw [← hΦ_at]; exact hld.localInverse_mem_source
    refine ⟨Φ, by simpa only [hΦ_at] using hld.contMDiffAt_localInverse, ?_⟩
    filter_upwards [(hγ_cont t ht).preimage_mem_nhdsWithin (Φ.open_source.mem_nhds hΦ_src),
      self_mem_nhdsWithin] with r hr_src hr_nonneg
    have h_orb : orbit x₀ hx₀ (S r) = orbit x₀ hx₀ (Φ (γ r)) :=
      (Subtype.ext ((hS_eq r hr_nonneg).trans (hγ_val r hr_nonneg).symm)).trans
        (hld.localInverse_right_inv hr_src).symm
    exact refFlow_injective R hx₀ (congrArg Subtype.val h_orb)
  have hS_cont : ContinuousOn S (Set.Ici 0) := fun t ht ↦
    let ⟨_, hΦ_cd, hev⟩ := hS_loc t ht
    (hΦ_cd.continuousAt.comp_continuousWithinAt (hγ_cont t ht)).congr_of_eventuallyEq
      hev (hev.self_of_nhdsWithin ht)
  refine ⟨S, hS0, hS_cont, hS_eq, fun t ht w' hw' ↦ ?_⟩
  obtain ⟨Φ, hΦ_cd, hev_Ici⟩ := hS_loc t ht.le
  have hIci_nhds : Set.Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht
  have hev : S =ᶠ[𝓝 t] Φ ∘ γ := by rwa [← nhdsWithin_eq_nhds.mpr hIci_nhds]
  obtain ⟨U_x, p, hUx_open, hxUx, hp_cd, hf_ld⟩ :=
    exists_localDiffeo_slice_proj R (riverManifoldData R).2.2 (γ t)
  let f : R.M → (Fin 1 → ℝ) := p ∘ Subtype.val; let Ψ := hf_ld.localInverse
  have hΨ_diff : DifferentiableAt ℝ (Φ ∘ Ψ) (f (γ t)) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ) Φ (Ψ (f (γ t))) := by
      dsimp only [Ψ]; rw [hf_ld.localInverse_left_inv hf_ld.localInverse_mem_target]
      exact hΦ_cd.mdifferentiableAt one_ne_zero
    exact mdifferentiableAt_iff_differentiableAt.mp
      (h1.comp (f (γ t)) (hf_ld.contMDiffAt_localInverse.mdifferentiableAt (by simp)))
  have hrp_deriv := (differentiableAt_riverProj R (hw t ht.le).1 (hw t ht.le).2).hasFDerivAt
    |>.comp_hasDerivAt t hw'
  have hp_diff : DifferentiableAt ℝ p (riverProj R (w t)) := by
    rw [← hγ_val t ht.le]
    exact (hp_cd.contDiffAt (hUx_open.mem_nhds hxUx)).differentiableAt (by simp)
  have hS_deriv_aux : HasDerivAt (fun r ↦ (Φ ∘ Ψ) (p (riverProj R (w r))))
      (fderiv ℝ (Φ ∘ Ψ) (f (γ t))
        (fderiv ℝ p (riverProj R (w t)) (fderiv ℝ (riverProj R) (w t) w'))) t := by
    rw [← show p (riverProj R (w t)) = f (γ t) by simp [f, hγ_val t ht.le]] at hΨ_diff ⊢
    exact hΨ_diff.hasFDerivAt.comp_hasDerivAt t (hp_diff.hasFDerivAt.comp_hasDerivAt t hrp_deriv)
  have hS_ev_comp : S =ᶠ[𝓝 t] fun r ↦ (Φ ∘ Ψ) (p (riverProj R (w r))) := by
    have hγ_cont_t : ContinuousAt γ t := (hγ_cont t ht.le).continuousAt hIci_nhds
    filter_upwards [hev, hIci_nhds,
      hγ_cont_t.preimage_mem_nhds hf_ld.localInverse_eventuallyEq_left] with r hr_S hr_nn hr_Ψ
    simp only [Function.comp_apply, mem_preimage, mem_ofPred_eq, id_eq] at hr_S hr_Ψ ⊢
    rw [hr_S, ← hγ_val r hr_nn, hr_Ψ]
  have hS_deriv := hS_deriv_aux.congr_of_eventuallyEq hS_ev_comp
  refine ⟨_, hS_deriv, (((hasDerivAt_refFlow R hx₀ (S t)).scomp t hS_deriv).congr_of_eventuallyEq
    (eventually_of_mem hIci_nhds fun r hr ↦ (hS_eq r hr).symm)).unique hrp_deriv⟩

/-- Alignment of the reference tangent velocity `-P_M(Φ(w)) ∇L(Φ(w))` with the flat gradient
component `P_f(w) ∇L(w)` (`lem: tangent vector flat direction`,
`tex/appendix/technical.tex:445-491`). -/
theorem lem_tangent_vector_flat_direction {d : ℕ} (R : RiverValleyLandscape d)
    {w : EuclideanSpace ℝ (Fin d)}
    (hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U)
    (hws : ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max)
    (F_scale ι : ℝ) (hF : 0 < F_scale) (hι : 0 < ι)
    (hdist : ‖w - riverProj R w‖ ≤
      F_scale * ι * ‖flatProj R.v_d w (gradient R.L w)‖ / (R.γ + 2 * R.γ_flat))
    (hρ : F_scale * ι * ((R.γ_flat + R.γ * R.κ) / (R.γ + 2 * R.γ_flat)) < 1) :
    ‖(-riverTangentProj R.M (riverProj R w) (gradient R.L (riverProj R w))) +
        flatProj R.v_d w (gradient R.L w)‖ ≤
      (4 * R.κ + (F_scale * ι * ((R.γ_flat + R.γ * R.κ) / (R.γ + 2 * R.γ_flat))) *
        (1 + 4 * R.κ) / (1 - F_scale * ι * ((R.γ_flat + R.γ * R.κ) / (R.γ + 2 * R.γ_flat)))) *
        ‖-riverTangentProj R.M (riverProj R w) (gradient R.L (riverProj R w))‖ := by
  let ρ : ℝ := F_scale * ι * ((R.γ_flat + R.γ * R.κ) / (R.γ + 2 * R.γ_flat))
  have hΦM : riverProj R w ∈ R.M := (lem_existence_of_projection_1_2_3 R hwB hws).1.2
  let vM : Euc d := -riverTangentProj R.M (riverProj R w) (gradient R.L (riverProj R w))
  let gf : Euc d := flatProj R.v_d w (gradient R.L w)
  have htan' : ‖vM + gradient R.L (riverProj R w)‖ ≤ 4 * R.κ * ‖vM‖ := by
    have htan := lem_tangent_direction R hΦM
    rw [← norm_neg (riverTangentProj R.M (riverProj R w) (gradient R.L (riverProj R w)) - _),
      ← norm_neg (riverTangentProj R.M (riverProj R w) (gradient R.L (riverProj R w))),
      neg_sub, sub_eq_add_neg, add_comm] at htan
    exact htan
  have hgradΦ_le : ‖gradient R.L (riverProj R w)‖ ≤ (1 + 4 * R.κ) * ‖vM‖ :=
    ((norm_sub_le (vM + gradient R.L (riverProj R w)) vM).trans'
      (by rw [add_sub_cancel_left])).trans ((add_le_add htan' le_rfl).trans_eq (by ring))
  have hdiff_le : ‖gf - gradient R.L (riverProj R w)‖ ≤ ρ * ‖gf‖ :=
    ((lem_auxiliary_2 R hwB hws).trans (mul_le_mul_of_nonneg_left hdist
      (add_nonneg R.γ_flat_nonneg (mul_nonneg R.γ_pos.le R.κ_nonneg)))).trans_eq
      (by dsimp [ρ]; ring)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hgf_le : ‖gf‖ ≤ ((1 + 4 * R.κ) / (1 - ρ)) * ‖vM‖ := by
    have htri : ‖gf‖ ≤ ‖gradient R.L (riverProj R w)‖ + ‖gf - gradient R.L (riverProj R w)‖ :=
      (norm_le_norm_sub_add gf (gradient R.L (riverProj R w))).trans (by rw [add_comm])
    rw [div_mul_eq_mul_div, le_div_iff₀ h1ρ]; linarith
  have hρ_nn : 0 ≤ ρ := by
    have := R.γ_flat_nonneg; have := R.γ_pos.le; have := R.κ_nonneg; dsimp [ρ]; positivity
  rw [show vM + gf = (vM + gradient R.L (riverProj R w)) + (gf - gradient R.L (riverProj R w)) by
    abel_nf]
  exact ((norm_add_le _ _).trans (add_le_add htan' (hdiff_le.trans
    (mul_le_mul_of_nonneg_left hgf_le hρ_nn)))).trans_eq (by ring)

end ReferenceFlow

end Papers.arxiv_2609_30957
