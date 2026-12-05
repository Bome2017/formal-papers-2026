module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Shen, Hung-po Chao, Haihao Lu, Patrick
   Jaillet, "End-to-End Learning of Correlated Operating Reserve Requirements in
   Security-Constrained Economic Dispatch", arXiv:2604.05167, https://arxiv.org/abs/2604.05167.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Papers.arxiv_2604_05167.EnvelopeSensitivity
public import Papers.arxiv_2604_05167.Formulation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Profiled Quantile Sensitivity and Oracle Gradient

This module formalizes quantile regularity, implicit differentiation of the target-coverage
quantile radius, and the oracle profiled gradient of the single-stage reserve-learning objective in
Lean with standard axioms:

1. **Quantile regularity and implicit quantile derivative**: regularity of the gauge-score CDF
   (`HasQuantileRegularity`), a general implicit differentiation theorem for monotone infimum
   quantiles (`hasGradientAt_sInf_monotone`, `contDiffAt_sInf_monotone`), and strict positivity,
   `C^1` regularity, and gradient formula for `quantileRadius`
   (`quantileRadius_pos_of_hasQuantileRegularity`, `hasGradientAt_quantileRadius`,
   `contDiffAt_quantileRadius`).
2. **Oracle profiled gradient**: the exact chain-rule formula combining the direct envelope shape
   sensitivity and the quantile-radius correction for `profiledObjective`
   (`profiledObjective`, `hasGradientAt_profiledObjective_of_differentiable`,
   `hasGradientAt_profiledObjective_of_unique_dual`).
3. **Canonical non-vacuity and erratum witnesses**: a non-degenerate two-dimensional continuous
   instance jointly satisfying all regularity, Slater, smoothness, and unique-dual sensitivity
   hypotheses (`exists_envelope_and_oracle_gradient_witness`), and an explicit atom-at-zero
   counterexample showing why `P.real {0} < τ` is needed in `radius_profiling`
   (`radius_profiling_counterexample_atom_at_zero`).

## Main declarations

- `Papers.arxiv_2604_05167.HasQuantileRegularity`,
  `Papers.arxiv_2604_05167.hasGradientAt_sInf_monotone`,
  `Papers.arxiv_2604_05167.contDiffAt_sInf_monotone`,
  `Papers.arxiv_2604_05167.quantileRadius_pos_of_hasQuantileRegularity`,
  `Papers.arxiv_2604_05167.hasGradientAt_quantileRadius`,
  `Papers.arxiv_2604_05167.contDiffAt_quantileRadius`
- `Papers.arxiv_2604_05167.profiledObjective`,
  `Papers.arxiv_2604_05167.hasGradientAt_profiledObjective_of_differentiable`,
  `Papers.arxiv_2604_05167.hasGradientAt_profiledObjective_of_unique_dual`
- `Papers.arxiv_2604_05167.exists_envelope_and_oracle_gradient_witness`,
  `Papers.arxiv_2604_05167.radius_profiling_counterexample_atom_at_zero`

## Source correspondence

- `Pre-print-2.tex`:
  - Section III.B and Appendix C: `HasQuantileRegularity`, `hasGradientAt_quantileRadius`,
    `profiledObjective`, `hasGradientAt_profiledObjective_of_differentiable`,
    `hasGradientAt_profiledObjective_of_unique_dual`.
  - Section II.C: `radius_profiling_counterexample_atom_at_zero`.

## Formalization Notes

* **Omitted `P.real {0} < τ` hypothesis in Proposition `prop:profiling`**: witnessed by
  `radius_profiling_counterexample_atom_at_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2604_05167

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise

noncomputable section

/-! ### Section 1: Quantile Regularity and Implicit Quantile Derivative -/

/-- Regularity of the gauge-score CDF at `θ`: `(θ', r) ↦ scoreCdf P (C θ') r` is continuously
differentiable at `(θ, quantileRadius P (C θ) τ)` and its radial derivative at that quantile
radius is strictly positive. -/
def HasQuantileRegularity {d p : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : Prop :=
  let ρ := quantileRadius P (C θ) τ
  ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ scoreCdf P (C q.1) q.2) (θ, ρ) ∧
    0 < deriv (fun r : ℝ ↦ scoreCdf P (C θ) r) ρ

/-- Definitional characterization of `HasQuantileRegularity`. -/
theorem hasQuantileRegularity_def {d p : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    HasQuantileRegularity P C τ θ ↔ let ρ := quantileRadius P (C θ) τ
      ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ scoreCdf P (C q.1) q.2) (θ, ρ) ∧
        0 < deriv (fun r : ℝ ↦ scoreCdf P (C θ) r) ρ := Iff.rfl

/-- Simp and grind characterization of `HasQuantileRegularity`. -/
@[simp, grind =]
theorem hasQuantileRegularity_iff {d p : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))} {τ : ℝ}
    {θ : EuclideanSpace ℝ (Fin p)} :
    HasQuantileRegularity P C τ θ ↔ let ρ := quantileRadius P (C θ) τ
      ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ scoreCdf P (C q.1) q.2) (θ, ρ) ∧
        0 < deriv (fun r : ℝ ↦ scoreCdf P (C θ) r) ρ := Iff.rfl

/-- Helper lemma: implicit function representation and derivative for monotone infimum
quantiles. -/
private theorem implicit_sInf_monotone {p : ℕ} {F : EuclideanSpace ℝ (Fin p) × ℝ → ℝ} {τ : ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin p)} (hmono : ∀ θ', Monotone (fun r ↦ F (θ', r)))
    (hne : {r : ℝ | τ ≤ F (θ₀, r)}.Nonempty) (hbdd : BddBelow {r : ℝ | τ ≤ F (θ₀, r)})
    (hF : ContDiffAt ℝ 1 F (θ₀, sInf {r : ℝ | τ ≤ F (θ₀, r)}))
    (hderiv : 0 < deriv (fun r : ℝ ↦ F (θ₀, r)) (sInf {r : ℝ | τ ≤ F (θ₀, r)})) :
    ContDiffAt ℝ 1 (fun θ ↦ sInf {r : ℝ | τ ≤ F (θ, r)}) θ₀ ∧
      HasGradientAt (fun θ ↦ sInf {r : ℝ | τ ≤ F (θ, r)})
        (-(deriv (fun r : ℝ ↦ F (θ₀, r)) (sInf {r : ℝ | τ ≤ F (θ₀, r)}))⁻¹ •
          gradient (fun θ ↦ F (θ, sInf {r : ℝ | τ ≤ F (θ₀, r)})) θ₀) θ₀ := by
  let ρ₀ : ℝ := sInf {r : ℝ | τ ≤ F (θ₀, r)}
  have hF_eq : F (θ₀, ρ₀) = τ := by
    have hg_cont : ContinuousAt (fun r : ℝ ↦ F (θ₀, r)) ρ₀ :=
      hF.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    have h_ge : τ ≤ F (θ₀, ρ₀) := by
      have h_ex : ∀ n : ℕ, ∃ r ∈ {r : ℝ | τ ≤ F (θ₀, r)}, r < ρ₀ + 1 / ((n : ℝ) + 1) :=
        fun n ↦ exists_lt_of_csInf_lt hne (lt_add_of_pos_right ρ₀ (one_div_pos.2 (by positivity)))
      choose r hr_mem hr_lt using h_ex
      have hr_tendsto : Tendsto r atTop (𝓝 ρ₀) := by
        refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
        rw [Real.norm_of_nonneg (sub_nonneg.2 (csInf_le hbdd (hr_mem n)))]; linarith [hr_lt n]
      exact ge_of_tendsto (hg_cont.tendsto.comp hr_tendsto) (.of_forall hr_mem)
    have h_le : F (θ₀, ρ₀) ≤ τ := by
      by_contra hlt; push Not at hlt
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.1
        (Metric.tendsto_nhds.1 hg_cont.tendsto (F (θ₀, ρ₀) - τ) (sub_pos.2 hlt))
      have h_dist : dist (ρ₀ - δ / 2) ρ₀ < δ := by
        rw [Real.dist_eq, show ρ₀ - δ / 2 - ρ₀ = -(δ / 2) by ring, abs_neg,
          abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos
      have h_mem : ρ₀ - δ / 2 ∈ {r : ℝ | τ ≤ F (θ₀, r)} := by
        have h_abs := Real.dist_eq (F (θ₀, ρ₀ - δ / 2)) (F (θ₀, ρ₀)) ▸ hδ_ball h_dist
        change τ ≤ F (θ₀, ρ₀ - δ / 2); linarith [(abs_lt.1 h_abs).1]
      have h_le_inf : ρ₀ ≤ ρ₀ - δ / 2 := csInf_le hbdd h_mem; linarith
    exact le_antisymm h_le h_ge
  have hF_diff : DifferentiableAt ℝ F (θ₀, ρ₀) := hF.differentiableAt one_ne_zero
  let d₂ : ℝ := deriv (fun r : ℝ ↦ F (θ₀, r)) ρ₀
  have hd₂_eq : fderiv ℝ F (θ₀, ρ₀) (0, 1) = d₂ := by
    have h_fd : HasFDerivAt (fun r : ℝ ↦ F (θ₀, r))
        (fderiv ℝ F (θ₀, ρ₀) ∘L ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin p)).prod
          (ContinuousLinearMap.id ℝ ℝ))) ρ₀ :=
      hF_diff.hasFDerivAt.comp ρ₀ ((hasFDerivAt_const θ₀ ρ₀).prodMk (hasFDerivAt_id ρ₀))
    simpa using h_fd.hasDerivAt.deriv.symm
  let L₂ : ℝ →L[ℝ] ℝ :=
    fderiv ℝ F (θ₀, ρ₀) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin p)) ℝ
  let e₂ : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun t ↦ d₂ * t, invFun := fun t ↦ d₂⁻¹ * t
      left_inv := fun t ↦ by
        change d₂⁻¹ * (d₂ * t) = t; rw [← mul_assoc, inv_mul_cancel₀ hderiv.ne', one_mul]
      right_inv := fun t ↦ by
        change d₂ * (d₂⁻¹ * t) = t; rw [← mul_assoc, mul_inv_cancel₀ hderiv.ne', one_mul]
      map_add' := fun x y ↦ mul_add d₂ x y, map_smul' := fun c x ↦ by simp [smul_eq_mul]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hL₂_eq : L₂ = (e₂ : ℝ →L[ℝ] ℝ) := ContinuousLinearMap.ext fun t ↦ by
    change fderiv ℝ F (θ₀, ρ₀) (0, t) = d₂ * t
    rw [show ((0 : EuclideanSpace ℝ (Fin p)), t) = t • ((0 : EuclideanSpace ℝ (Fin p)), (1 : ℝ)) by
      ext <;> simp, map_smul, smul_eq_mul, hd₂_eq, mul_comm]
  have if₂ : L₂.IsInvertible := ⟨e₂, hL₂_eq.symm⟩
  let ψ : EuclideanSpace ℝ (Fin p) → ℝ := hF.implicitFunction one_ne_zero if₂
  have hψ_self : ψ θ₀ = ρ₀ := hF.implicitFunction_apply_self one_ne_zero if₂
  have hψ_eq : ∀ᶠ θ in 𝓝 θ₀, F (θ, ψ θ) = τ := by
    filter_upwards [hF.eventually_apply_implicitFunction one_ne_zero if₂] with θ hθ
    rwa [hF_eq] at hθ
  have hψ_cd : ContDiffAt ℝ 1 ψ θ₀ := hF.contDiffAt_implicitFunction one_ne_zero if₂
  have h_inv_apply : ∀ y : ℝ, L₂.inverse y = d₂⁻¹ * y := fun y ↦ by
    have hy : y = L₂ (d₂⁻¹ * y) := by
      rw [hL₂_eq]; change y = d₂ * (d₂⁻¹ * y)
      rw [← mul_assoc, mul_inv_cancel₀ hderiv.ne', one_mul]
    conv_lhs => rw [hy]; simp [if₂]
  have hψ_grad : HasGradientAt ψ (-d₂⁻¹ • gradient (fun θ ↦ F (θ, ρ₀)) θ₀) θ₀ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hF.hasStrictFDerivAt_implicitFunction one_ne_zero if₂).hasFDerivAt.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h_fst : HasFDerivAt (fun θ ↦ F (θ, ρ₀))
        (fderiv ℝ F (θ₀, ρ₀) ∘L ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin p)) ℝ) θ₀ :=
      hF_diff.hasFDerivAt.comp θ₀ ((hasFDerivAt_id θ₀).prodMk (hasFDerivAt_const ρ₀ θ₀))
    change -(L₂.inverse (fderiv ℝ F (θ₀, ρ₀) (v, 0))) =
      inner ℝ (-d₂⁻¹ • gradient (fun θ ↦ F (θ, ρ₀)) θ₀) v
    rw [h_inv_apply, real_inner_smul_left, inner_gradient_left, h_fst.fderiv]; simp [neg_mul]
  obtain ⟨U_cd, hU_nhds, hU_cd⟩ := hF.contDiffOn le_rfl (by simp)
  have h_int_mem : (θ₀, ρ₀) ∈ interior U_cd := mem_interior_iff_mem_nhds.2 hU_nhds
  have h_cont_fderiv : ContinuousAt (fun q ↦ fderiv ℝ F q (0, 1)) (θ₀, ρ₀) :=
    ((ContinuousLinearMap.apply ℝ ℝ
        ((0 : EuclideanSpace ℝ (Fin p)), (1 : ℝ))).continuous.comp_continuousOn
      ((hU_cd.mono interior_subset).continuousOn_fderiv_of_isOpen
        isOpen_interior le_rfl)).continuousAt (isOpen_interior.mem_nhds h_int_mem)
  have h_ev_int : ∀ᶠ q in 𝓝 (θ₀, ρ₀), q ∈ interior U_cd := isOpen_interior.mem_nhds h_int_mem
  have h_pos0 : 0 < fderiv ℝ F (θ₀, ρ₀) (0, 1) := by rw [hd₂_eq]; exact hderiv
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.1
    (h_ev_int.and (h_cont_fderiv.eventually (Ioi_mem_nhds h_pos0)))
  have hU_diff : ∀ q ∈ interior U_cd, DifferentiableAt ℝ F q := fun q hq ↦
    ((hU_cd.mono interior_subset).differentiableOn one_ne_zero q hq).differentiableAt
      (isOpen_interior.mem_nhds hq)
  have h_ball_pair : ∀ θ ∈ Metric.ball θ₀ δ, ∀ r ∈ Set.Ioo (ρ₀ - δ) (ρ₀ + δ),
      (θ, r) ∈ Metric.ball (θ₀, ρ₀) δ := fun θ hθ r hr ↦ by
    rw [Metric.mem_ball, Prod.dist_eq]; dsimp only
    rw [Real.dist_eq, max_lt_iff, abs_sub_lt_iff]
    exact ⟨hθ, ⟨by linarith [hr.2], by linarith [hr.1]⟩⟩
  have h_strict_mono : ∀ θ ∈ Metric.ball θ₀ δ,
      StrictMonoOn (fun r : ℝ ↦ F (θ, r)) (Set.Ioo (ρ₀ - δ) (ρ₀ + δ)) := by
    intro θ hθ
    refine strictMonoOn_of_deriv_pos (convex_Ioo (ρ₀ - δ) (ρ₀ + δ))
      (fun r hr ↦ (ContinuousAt.comp (f := fun r' : ℝ ↦ (θ, r')) (g := F)
        (hU_diff _ (hδ_ball (h_ball_pair θ hθ r hr) :
          (θ, r) ∈ interior U_cd ∧ 0 < fderiv ℝ F (θ, r) (0, 1)).1).continuousAt
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
      (fun r hr ↦ ?_)
    rw [interior_Ioo] at hr
    have hq : (θ, r) ∈ interior U_cd ∧ 0 < fderiv ℝ F (θ, r) (0, 1) :=
      hδ_ball (h_ball_pair θ hθ r hr)
    have h_fd : HasFDerivAt (fun r' : ℝ ↦ F (θ, r'))
        (fderiv ℝ F (θ, r) ∘L ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin p)).prod
          (ContinuousLinearMap.id ℝ ℝ))) r :=
      (hU_diff _ hq.1).hasFDerivAt.comp r ((hasFDerivAt_const θ r).prodMk (hasFDerivAt_id r))
    have h_deriv : deriv (fun r' : ℝ ↦ F (θ, r')) r = fderiv ℝ F (θ, r) (0, 1) := by
      simpa using h_fd.hasDerivAt.deriv
    rw [h_deriv]; exact hq.2
  have h_left_lt_tau : F (θ₀, ρ₀ - δ / 2) < τ :=
    hF_eq ▸ h_strict_mono θ₀ (Metric.mem_ball_self hδ_pos) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  have h_ev_left : ∀ᶠ θ in 𝓝 θ₀, F (θ, ρ₀ - δ / 2) < τ := by
    have hq_left : (θ₀, ρ₀ - δ / 2) ∈ Metric.ball (θ₀, ρ₀) δ := by
      rw [Metric.mem_ball, Prod.dist_eq]; dsimp only
      rw [dist_self, Real.dist_eq, show ρ₀ - δ / 2 - ρ₀ = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ_pos)]
      exact max_lt hδ_pos (half_lt_self hδ_pos)
    have hq_mem : (θ₀, ρ₀ - δ / 2) ∈ interior U_cd ∧ 0 < fderiv ℝ F (θ₀, ρ₀ - δ / 2) (0, 1) :=
      hδ_ball hq_left
    exact (ContinuousAt.comp (f := fun θ ↦ (θ, ρ₀ - δ / 2)) (g := F)
      (hU_diff _ hq_mem.1).continuousAt
      (continuousAt_id.prodMk continuousAt_const)).eventually (Iio_mem_nhds h_left_lt_tau)
  have h_sInf_eq : (fun θ ↦ sInf {r : ℝ | τ ≤ F (θ, r)}) =ᶠ[𝓝 θ₀] ψ := by
    filter_upwards [Metric.ball_mem_nhds θ₀ hδ_pos,
      hψ_cd.continuousAt.tendsto.eventually (hψ_self ▸ Metric.ball_mem_nhds ρ₀ (half_pos hδ_pos)),
      hψ_eq, h_ev_left] with θ hθ_b hψ_b hFψ hFleft
    have h_mem : ψ θ ∈ {r : ℝ | τ ≤ F (θ, r)} := le_of_eq hFψ.symm
    have h_lb : ψ θ ∈ lowerBounds {r : ℝ | τ ≤ F (θ, r)} := by
      intro r hr; by_contra hr_lt; push Not at hr_lt
      have h_F_lt : F (θ, r) < τ := by
        rcases le_or_gt r (ρ₀ - δ / 2) with hr_le | hr_gt
        · exact (hmono θ hr_le).trans_lt hFleft
        · have hψ_abs : |ψ θ - ρ₀| < δ / 2 := by
            simpa [Metric.mem_ball, Real.dist_eq, hψ_self] using hψ_b
          have hψ_lt : ψ θ < ρ₀ + δ / 2 := by linarith [(abs_lt.1 hψ_abs).2]
          have hψ_gt : ρ₀ - δ / 2 < ψ θ := by linarith [(abs_lt.1 hψ_abs).1]
          exact hFψ ▸
            h_strict_mono θ hθ_b ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hr_lt
      exact h_F_lt.not_ge hr
    exact le_antisymm (csInf_le ⟨ψ θ, h_lb⟩ h_mem) (le_csInf ⟨ψ θ, h_mem⟩ h_lb)
  exact ⟨hψ_cd.congr_of_eventuallyEq h_sInf_eq, hψ_grad.congr_of_eventuallyEq h_sInf_eq⟩

/-- **Implicit monotone quantile gradient theorem**: if `F : EuclideanSpace ℝ (Fin p) × ℝ → ℝ`
is monotone in its second argument, `C^1` at `(θ₀, ρ₀)` where `ρ₀ = sInf {r | τ ≤ F (θ₀, r)}`,
and has strictly positive radial derivative `∂_r F (θ₀, ρ₀) > 0`, then
`θ ↦ sInf {r | τ ≤ F (θ, r)}` has gradient `-(∂_r F (θ₀, ρ₀))⁻¹ • ∇_θ F (θ₀, ρ₀)` at `θ₀`. -/
theorem hasGradientAt_sInf_monotone {p : ℕ}
    {F : EuclideanSpace ℝ (Fin p) × ℝ → ℝ} {τ : ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hmono : ∀ θ', Monotone (fun r ↦ F (θ', r)))
    (hne : {r : ℝ | τ ≤ F (θ₀, r)}.Nonempty) (hbdd : BddBelow {r : ℝ | τ ≤ F (θ₀, r)})
    (hF : ContDiffAt ℝ 1 F (θ₀, sInf {r : ℝ | τ ≤ F (θ₀, r)}))
    (hderiv : 0 < deriv (fun r : ℝ ↦ F (θ₀, r)) (sInf {r : ℝ | τ ≤ F (θ₀, r)})) :
    HasGradientAt (fun θ ↦ sInf {r : ℝ | τ ≤ F (θ, r)})
      (-(deriv (fun r : ℝ ↦ F (θ₀, r)) (sInf {r : ℝ | τ ≤ F (θ₀, r)}))⁻¹ •
        gradient (fun θ ↦ F (θ, sInf {r : ℝ | τ ≤ F (θ₀, r)})) θ₀) θ₀ :=
  (implicit_sInf_monotone hmono hne hbdd hF hderiv).2

/-- **Implicit monotone quantile `C^1` regularity theorem**: under the assumptions of
`hasGradientAt_sInf_monotone`, the quantile function `θ ↦ sInf {r | τ ≤ F (θ, r)}` is `C^1`
at `θ₀`. -/
theorem contDiffAt_sInf_monotone {p : ℕ}
    {F : EuclideanSpace ℝ (Fin p) × ℝ → ℝ} {τ : ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hmono : ∀ θ', Monotone (fun r ↦ F (θ', r)))
    (hne : {r : ℝ | τ ≤ F (θ₀, r)}.Nonempty) (hbdd : BddBelow {r : ℝ | τ ≤ F (θ₀, r)})
    (hF : ContDiffAt ℝ 1 F (θ₀, sInf {r : ℝ | τ ≤ F (θ₀, r)}))
    (hderiv : 0 < deriv (fun r : ℝ ↦ F (θ₀, r)) (sInf {r : ℝ | τ ≤ F (θ₀, r)})) :
    ContDiffAt ℝ 1 (fun θ ↦ sInf {r : ℝ | τ ≤ F (θ, r)}) θ₀ :=
  (implicit_sInf_monotone hmono hne hbdd hF hderiv).1

/-- Under `HasQuantileRegularity`, the `τ`-quantile radius is strictly positive. -/
theorem quantileRadius_pos_of_hasQuantileRegularity {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d)))
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {τ : ℝ} {θ : EuclideanSpace ℝ (Fin p)} (hreg : HasQuantileRegularity P C τ θ) :
    0 < quantileRadius P (C θ) τ := by
  refine lt_of_le_of_ne (quantileRadius_nonneg P (C θ) τ) ?_
  intro hρ_zero
  have hρ_eq : quantileRadius P (C θ) τ = 0 := hρ_zero.symm
  rw [hasQuantileRegularity_iff, hρ_eq] at hreg
  have hg_diff : DifferentiableAt ℝ (fun r : ℝ ↦ scoreCdf P (C θ) r) 0 :=
    (hreg.1.differentiableAt one_ne_zero).comp 0
      ((differentiableAt_const θ).prodMk differentiableAt_id)
  have hg_zero : ∀ r < (0 : ℝ), scoreCdf P (C θ) r = 0 := fun r hr ↦ by
    have h_empty : {u : EuclideanSpace ℝ (Fin d) | unitGauge (C θ) u ≤ r} = ∅ := by
      ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hr.trans_le (unitGauge_nonneg (C θ) u)
    rw [scoreCdf_def, h_empty, measureReal_empty]
  have h_ev : (fun r : ℝ ↦ scoreCdf P (C θ) r) =ᶠ[𝓝[<] 0] (fun _ : ℝ ↦ (0 : ℝ)) :=
    eventually_nhdsWithin_of_forall fun r hr ↦ hg_zero r hr
  have h_zero_0 : scoreCdf P (C θ) 0 = 0 :=
    tendsto_nhds_unique (hg_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' h_ev.symm)
  have h_within : HasDerivWithinAt (fun r : ℝ ↦ scoreCdf P (C θ) r) 0 (Set.Iio 0) 0 :=
    (hasDerivWithinAt_const 0 (Set.Iio 0) 0).congr_of_eventuallyEq h_ev h_zero_0
  have h_eq0 : deriv (fun r : ℝ ↦ scoreCdf P (C θ) r) 0 = 0 :=
    (hg_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0)).symm.trans
      (h_within.derivWithin (uniqueDiffWithinAt_Iio 0))
  exact hreg.2.ne' h_eq0

/-- Helper lemma: near `θ`, `quantileRadius P (C θ') τ` agrees with
`sInf {r : ℝ | τ ≤ scoreCdf P (C θ') r}`. -/
private theorem quantileRadius_eventuallyEq_sInf {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {τ : ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    (hC : Convex.IsOriginConvexBody (C θ)) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hreg : HasQuantileRegularity P C τ θ) :
    (fun θ' ↦ quantileRadius P (C θ') τ) =ᶠ[𝓝 θ]
      (fun θ' ↦ sInf {r : ℝ | τ ≤ scoreCdf P (C θ') r}) := by
  let ρ : ℝ := quantileRadius P (C θ) τ
  have hρ_pos : 0 < ρ := quantileRadius_pos_of_hasQuantileRegularity P hreg
  obtain ⟨U_cd, hU_nhds, hU_cd⟩ := hreg.1.contDiffOn le_rfl (by simp)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds
    (mem_interior_iff_mem_nhds.2 hU_nhds))
  let r₀ : ℝ := ρ - min δ ρ / 2
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith [min_le_right δ ρ, lt_min hδ_pos hρ_pos]
  have hr₀_lt : r₀ < ρ := by dsimp only [r₀]; linarith [lt_min hδ_pos hρ_pos]
  have hr₀_cdf : scoreCdf P (C θ) r₀ < τ := by
    by_contra hle; push Not at hle
    exact hr₀_lt.not_ge ((le_scoreCdf_iff_quantileRadius_le hC P hτ₀ hτ₁ r₀).1 hle)
  have hq_r₀ : (θ, r₀) ∈ Metric.ball (θ, ρ) δ := by
    rw [Metric.mem_ball, Prod.dist_eq]; dsimp only [r₀]
    rw [dist_self, Real.dist_eq, show ρ - min δ ρ / 2 - ρ = -(min δ ρ / 2) by ring, abs_neg,
      abs_of_pos (half_pos (lt_min hδ_pos hρ_pos))]
    exact max_lt hδ_pos (lt_of_lt_of_le (half_lt_self (lt_min hδ_pos hρ_pos)) (min_le_left δ ρ))
  have hq_diff : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ scoreCdf P (C q.1) q.2) (θ, r₀) :=
    ((hU_cd.mono interior_subset).differentiableOn one_ne_zero _ (hδ_ball hq_r₀)).differentiableAt
      (isOpen_interior.mem_nhds (hδ_ball hq_r₀))
  have h_cont_r₀ : ContinuousAt (fun θ' ↦ scoreCdf P (C θ') r₀) θ :=
    ContinuousAt.comp (f := fun θ' : EuclideanSpace ℝ (Fin p) ↦ (θ', r₀))
      (g := fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ scoreCdf P (C q.1) q.2)
      hq_diff.continuousAt (continuousAt_id.prodMk continuousAt_const)
  filter_upwards [h_cont_r₀.eventually (Iio_mem_nhds hr₀_cdf)] with θ' hθ'
  rw [quantileRadius_def]; congr 1; ext r
  simp only [mem_ofPred_eq, and_iff_right_iff_imp]
  intro hr; by_contra hr_nonpos; push Not at hr_nonpos
  have h_mono : scoreCdf P (C θ') r ≤ scoreCdf P (C θ') r₀ :=
    scoreCdf_mono P (C θ') (hr_nonpos.trans hr₀_pos.le)
  linarith

/-- Helper lemma: lower-boundedness of `{r : ℝ | τ ≤ scoreCdf P C r}` for `0 < τ`. -/
private theorem scoreCdf_set_bddBelow {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (C : Set (EuclideanSpace ℝ (Fin d))) {τ : ℝ} (hτ₀ : 0 < τ) :
    BddBelow {r : ℝ | τ ≤ scoreCdf P C r} := by
  refine ⟨0, fun r hr ↦ ?_⟩
  by_contra hr_neg; push Not at hr_neg
  have h_empty : {u : EuclideanSpace ℝ (Fin d) | unitGauge C u ≤ r} = ∅ := by
    ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hr_neg.trans_le (unitGauge_nonneg C u)
  have h_zero : scoreCdf P C r = 0 := by rw [scoreCdf_def, h_empty, measureReal_empty]
  have hr' : τ ≤ scoreCdf P C r := hr; linarith

/-- **Implicit quantile radius gradient**: under `HasQuantileRegularity`, the `τ`-quantile radius
`θ' ↦ quantileRadius P (C θ') τ` has gradient
`-(deriv (fun r ↦ scoreCdf P (C θ) r) ρ)⁻¹ • gradient (fun θ' ↦ scoreCdf P (C θ') ρ) θ`
at `θ`. -/
theorem hasGradientAt_quantileRadius {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {τ : ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    (hC : Convex.IsOriginConvexBody (C θ)) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hreg : HasQuantileRegularity P C τ θ) :
    HasGradientAt (fun θ' ↦ quantileRadius P (C θ') τ)
      (-(deriv (fun r : ℝ ↦ scoreCdf P (C θ) r) (quantileRadius P (C θ) τ))⁻¹ •
        gradient (fun θ' ↦ scoreCdf P (C θ') (quantileRadius P (C θ) τ)) θ) θ := by
  have h_ev := quantileRadius_eventuallyEq_sInf P hC hτ₀ hτ₁ hreg
  have h_self : quantileRadius P (C θ) τ = sInf {r : ℝ | τ ≤ scoreCdf P (C θ) r} := h_ev.eq_of_nhds
  obtain ⟨R, hR⟩ := eventually_atTop.1 (tendsto_scoreCdf_atTop P (C θ) (Ioi_mem_nhds hτ₁))
  have h_grad := hasGradientAt_sInf_monotone (fun θ' _ _ h ↦ scoreCdf_mono P (C θ') h)
    ⟨R, (hR R le_rfl).le⟩ (scoreCdf_set_bddBelow P (C θ) hτ₀) (h_self ▸ hreg.1) (h_self ▸ hreg.2)
  rw [← h_self] at h_grad; exact h_grad.congr_of_eventuallyEq h_ev

/-- **`C^1` regularity of the quantile radius**: under `HasQuantileRegularity`,
`θ' ↦ quantileRadius P (C θ') τ` is continuously differentiable at `θ`. -/
theorem contDiffAt_quantileRadius {d p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {τ : ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    (hC : Convex.IsOriginConvexBody (C θ)) (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hreg : HasQuantileRegularity P C τ θ) :
    ContDiffAt ℝ 1 (fun θ' ↦ quantileRadius P (C θ') τ) θ := by
  have h_ev := quantileRadius_eventuallyEq_sInf P hC hτ₀ hτ₁ hreg
  have h_self : quantileRadius P (C θ) τ = sInf {r : ℝ | τ ≤ scoreCdf P (C θ) r} := h_ev.eq_of_nhds
  obtain ⟨R, hR⟩ := eventually_atTop.1 (tendsto_scoreCdf_atTop P (C θ) (Ioi_mem_nhds hτ₁))
  exact (contDiffAt_sInf_monotone (fun θ' _ _ h ↦ scoreCdf_mono P (C θ') h)
    ⟨R, (hR R le_rfl).le⟩ (scoreCdf_set_bddBelow P (C θ) hτ₀) (h_self ▸ hreg.1)
    (h_self ▸ hreg.2)).congr_of_eventuallyEq h_ev

/-! ### Section 2: Oracle Profiled Gradient -/

/-- The single-stage profiled objective
`J_P(θ) = (robustValue X f a w b (C θ) (quantileRadius P (C θ) τ)).toReal`. -/
def profiledObjective {d p n_x m : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (X : Set (EuclideanSpace ℝ (Fin n_x))) (f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (τ : ℝ) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (robustValue X f a w b (C θ) (quantileRadius P (C θ) τ)).toReal

/-- Definitional characterization of `profiledObjective`. -/
theorem profiledObjective_def {d p n_x m : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (X : Set (EuclideanSpace ℝ (Fin n_x))) (f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d)))
    (τ : ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    profiledObjective P X f a w b C τ θ =
      (robustValue X f a w b (C θ) (quantileRadius P (C θ) τ)).toReal := rfl

/-- **Oracle profiled gradient** (when the value function `V` is differentiable at
`(θ, quantileRadius P (C θ) τ)`):
`∇_θ J_P(θ) = envelopeShapeGrad C w θ ρ μStar + envelopeRadiusGrad C w θ μStar • ∇_θ ρ_P(θ)`. -/
theorem hasGradientAt_profiledObjective_of_differentiable {d p n_x m : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {τ : ℝ} {θ : EuclideanSpace ℝ (Fin p)} {μStar : Fin m → ℝ}
    (hθ : θ ∈ interior Θ) (hC : ∀ θ' ∈ Θ, Convex.IsOriginConvexBody (C θ'))
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hX : Convex ℝ X)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n_x) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})
    (ha : ∀ j, ConvexOn ℝ X (a j))
    (hslater : HasSlaterCondition X f a w b (C θ) (quantileRadius P (C θ) τ))
    (hsmooth : HasSupportSmoothness Θ C w) (hreg : HasQuantileRegularity P C τ θ)
    (hμ : μStar ∈ dualOptimizerSet X f a w b (C θ) (quantileRadius P (C θ) τ))
    (hdiff : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
        (robustValue X f a w b (C q.1) q.2).toReal)
      (θ, quantileRadius P (C θ) τ)) :
    HasGradientAt (profiledObjective P X f a w b C τ)
      (envelopeShapeGrad C w θ (quantileRadius P (C θ) τ) μStar +
        envelopeRadiusGrad C w θ μStar •
          (-(deriv (fun r : ℝ ↦ scoreCdf P (C θ) r) (quantileRadius P (C θ) τ))⁻¹ •
            gradient (fun θ' ↦ scoreCdf P (C θ') (quantileRadius P (C θ) τ)) θ)) θ := by
  let ρ : ℝ := quantileRadius P (C θ) τ
  have hρ_pos : 0 < ρ := quantileRadius_pos_of_hasQuantileRegularity P hreg
  have hV_fderiv := hasFDerivAt_robustValue_of_differentiable hθ hC hρ_pos hX hf ha hslater
    hsmooth hμ hdiff
  let g_ρ : EuclideanSpace ℝ (Fin p) :=
    -(deriv (fun r : ℝ ↦ scoreCdf P (C θ) r) ρ)⁻¹ •
      gradient (fun θ' ↦ scoreCdf P (C θ') ρ) θ
  have h_gamma : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin p) ↦ (θ', quantileRadius P (C θ') τ))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))).prod (innerSL ℝ g_ρ)) θ :=
    (hasFDerivAt_id θ).prodMk (hasGradientAt_quantileRadius P (hC θ (interior_subset hθ))
      hτ₀ hτ₁ hreg).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt
    (fun θ' ↦ (robustValue X f a w b (C θ') (quantileRadius P (C θ') τ)).toReal) _ θ
  refine (hV_fderiv.comp θ h_gamma).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dθ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    smul_apply, smul_eq_mul]
  dsimp only [g_ρ, ρ]
  rw [InnerProductSpace.toDual_apply_apply]
  simp only [inner_add_left, real_inner_smul_left]

/-- **Oracle profiled gradient under unique dual optimizer**: under gauge regularity, convexity,
local Slater condition, support function smoothness, quantile regularity, and uniqueness of the
dual optimizer `μStar`, the profiled objective `profiledObjective P X f a w b C τ` has gradient
`envelopeShapeGrad C w θ ρ μStar + envelopeRadiusGrad C w θ μStar • ∇_θ ρ_P(θ)` at `θ`. -/
theorem hasGradientAt_profiledObjective_of_unique_dual {d p n_x m : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {X : Set (EuclideanSpace ℝ (Fin n_x))} {f : EuclideanSpace ℝ (Fin n_x) → WithTop ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n_x) → ℝ}
    {w : Fin m → EuclideanSpace ℝ (Fin d)} {b : Fin m → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {C : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin d))}
    {τ : ℝ} {θ : EuclideanSpace ℝ (Fin p)} {μStar : Fin m → ℝ}
    (hθ : θ ∈ interior Θ) (hC : ∀ θ' ∈ Θ, Convex.IsOriginConvexBody (C θ'))
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hX : Convex ℝ X)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n_x) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})
    (ha : ∀ j, ConvexOn ℝ X (a j))
    (hslater : HasSlaterCondition X f a w b (C θ) (quantileRadius P (C θ) τ))
    (hsmooth : HasSupportSmoothness Θ C w) (hreg : HasQuantileRegularity P C τ θ)
    (hμ : μStar ∈ dualOptimizerSet X f a w b (C θ) (quantileRadius P (C θ) τ))
    (huniq : Subsingleton (dualOptimizerSet X f a w b (C θ) (quantileRadius P (C θ) τ))) :
    HasGradientAt (profiledObjective P X f a w b C τ)
      (envelopeShapeGrad C w θ (quantileRadius P (C θ) τ) μStar +
        envelopeRadiusGrad C w θ μStar •
          (-(deriv (fun r : ℝ ↦ scoreCdf P (C θ) r) (quantileRadius P (C θ) τ))⁻¹ •
            gradient (fun θ' ↦ scoreCdf P (C θ') (quantileRadius P (C θ) τ)) θ)) θ :=
  hasGradientAt_profiledObjective_of_differentiable P hθ hC hτ₀ hτ₁ hX hf ha hslater hsmooth
    hreg hμ (hasFDerivAt_robustValue_of_unique_dual hθ hC
      (quantileRadius_pos_of_hasQuantileRegularity P hreg) hX hf ha hslater hsmooth hμ
      huniq).differentiableAt

/-! ### Section 3: Canonical Non-Vacuity and Erratum Witnesses -/

/-- Helper lemma: gauge formula for origin-centered closed balls of positive radius. -/
private theorem unitGauge_closedBall_eq {d : ℕ} (R : ℝ) (hR : 0 < R)
    (u : EuclideanSpace ℝ (Fin d)) :
    unitGauge (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) u = ‖u‖ / R := by
  rw [unitGauge_apply]; rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have h_pos : 0 < ‖u‖ / R := div_pos (norm_pos_iff.2 hu) hR
    have h_mem : ‖u‖ / R ∈
        {r ∈ Set.Ioi (0 : ℝ) | u ∈ r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R} := by
      refine ⟨mem_Ioi.2 h_pos, ?_⟩
      rw [mem_smul_set_iff_inv_smul_mem₀ h_pos.ne', mem_closedBall_zero_iff,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h_pos.le), inv_div,
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu)]
    rw [gauge_def]
    refine le_antisymm (csInf_le ⟨0, fun _ hr ↦ hr.1.le⟩ h_mem) (le_csInf ⟨_, h_mem⟩ ?_)
    rintro r ⟨hr_pos, v, hv, rfl⟩; rw [div_le_iff₀ hR]
    calc ‖r • v‖ = |r| * ‖v‖ := norm_smul r v
      _ = r * ‖v‖ := by rw [abs_of_pos (mem_Ioi.1 hr_pos)]
      _ ≤ r * R := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hv) (mem_Ioi.1 hr_pos).le

/-- Joint satisfiability witness in dimension `2` (`p = 1`, `d = 2`, `n_x = 1`, `m = 1`) showing
that all hypotheses of `envelope_sensitivity_theta`, `envelope_sensitivity_rho`,
`hasGradientAt_quantileRadius`, and `hasGradientAt_profiledObjective_of_unique_dual` are jointly
inhabited on a non-degenerate continuous-distribution instance with unique nonzero dual
multiplier. -/
theorem exists_envelope_and_oracle_gradient_witness :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure P)
      (X : Set (EuclideanSpace ℝ (Fin 1))) (f : EuclideanSpace ℝ (Fin 1) → WithTop ℝ)
      (a : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (w : Fin 1 → EuclideanSpace ℝ (Fin 2)) (b : Fin 1 → ℝ)
      (Θ : Set (EuclideanSpace ℝ (Fin 1)))
      (C : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 2)))
      (τ : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) (μStar : Fin 1 → ℝ),
      θ ∈ interior Θ ∧ (∀ θ' ∈ Θ, Convex.IsOriginConvexBody (C θ')) ∧
        0 < τ ∧ τ < 1 ∧ 0 < quantileRadius P (C θ) τ ∧ Convex ℝ X ∧
        Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)} ∧
        (∀ j, ConvexOn ℝ X (a j)) ∧
        HasSlaterCondition X f a w b (C θ) (quantileRadius P (C θ) τ) ∧
        HasSupportSmoothness Θ C w ∧ HasQuantileRegularity P C τ θ ∧
        μStar ∈ dualOptimizerSet X f a w b (C θ) (quantileRadius P (C θ) τ) ∧
        Subsingleton (dualOptimizerSet X f a w b (C θ) (quantileRadius P (C θ) τ)) ∧
        HasGradientAt
          (fun θ' ↦ (robustValue X f a w b (C θ') (quantileRadius P (C θ) τ)).toReal)
          (envelopeShapeGrad C w θ (quantileRadius P (C θ) τ) μStar) θ ∧
        HasDerivAt (fun r ↦ (robustValue X f a w b (C θ) r).toReal)
          (envelopeRadiusGrad C w θ μStar) (quantileRadius P (C θ) τ) ∧
        HasGradientAt (fun θ' ↦ quantileRadius P (C θ') τ)
          (-(deriv (fun r : ℝ ↦ scoreCdf P (C θ) r) (quantileRadius P (C θ) τ))⁻¹ •
            gradient (fun θ' ↦ scoreCdf P (C θ') (quantileRadius P (C θ) τ)) θ) θ ∧
        HasGradientAt (profiledObjective P X f a w b C τ)
          (envelopeShapeGrad C w θ (quantileRadius P (C θ) τ) μStar +
            envelopeRadiusGrad C w θ μStar •
              (-(deriv (fun r : ℝ ↦ scoreCdf P (C θ) r) (quantileRadius P (C θ) τ))⁻¹ •
                gradient (fun θ' ↦ scoreCdf P (C θ') (quantileRadius P (C θ) τ)) θ)) θ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e_th : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : inner ℝ e₀ e₀ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have h_coord_th : ∀ θ' : EuclideanSpace ℝ (Fin 1), inner ℝ e_th θ' = θ' 0 := fun θ' ↦ by
    simp [e_th, EuclideanSpace.inner_single_left]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • e₀
  have hγ_cont : Continuous γ := continuous_id.smul continuous_const
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩
  let P : Measure (EuclideanSpace ℝ (Fin 2)) := μ₀.map γ
  have hP_prob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hγ_cont.aemeasurable).mpr hμ₀_prob
  let Θ : Set (EuclideanSpace ℝ (Fin 1)) := {θ' | 0 < θ' 0}
  let C : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun θ' ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (θ' 0)
  have hΘ_open : IsOpen Θ :=
    (show Θ = {θ' : EuclideanSpace ℝ (Fin 1) | 0 < innerSL ℝ e_th θ'} by
      ext θ'; simp [Θ, h_coord_th]) ▸ isOpen_lt continuous_const (innerSL ℝ e_th).continuous
  let θ : EuclideanSpace ℝ (Fin 1) := e_th
  have hθ_mem : θ ∈ Θ := by simp [Θ, θ, e_th]
  have hθ_int : θ ∈ interior Θ := hΘ_open.interior_eq.symm ▸ hθ_mem
  have hC_reg : ∀ θ' ∈ Θ, Convex.IsOriginConvexBody (C θ') := fun θ' hθ' ↦
    Convex.isOriginConvexBody_closedBall hθ'
  have h_cdf_eq : ∀ (θ' : EuclideanSpace ℝ (Fin 1)) (r : ℝ),
      0 < θ' 0 → 0 < r * θ' 0 → r * θ' 0 < 1 → scoreCdf P (C θ') r = r * θ' 0 := by
    intro θ' r hθ' hr0 hr1; rw [scoreCdf_def, Measure.real]; dsimp only [P]
    have h_meas : MeasurableSet {u : EuclideanSpace ℝ (Fin 2) | unitGauge (C θ') u ≤ r} :=
      measurableSet_le (measurable_unitGauge (hC_reg θ' hθ')) measurable_const
    rw [Measure.map_apply hγ_cont.measurable h_meas]
    have h_pre : γ ⁻¹' {u : EuclideanSpace ℝ (Fin 2) | unitGauge (C θ') u ≤ r} ∩
        Set.Ioo (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (r * θ' 0) := by
      ext t; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioo, mem_Ioc]
      constructor
      · rintro ⟨ht_g, ht0, _⟩
        have hnorm : ‖γ t‖ = t := by simp [γ, norm_smul, abs_of_pos ht0, he₀_norm]
        rw [unitGauge_closedBall_eq (θ' 0) hθ' (γ t), div_le_iff₀ hθ', hnorm] at ht_g
        exact ⟨ht0, ht_g⟩
      · rintro ⟨ht0, htr⟩
        have hnorm : ‖γ t‖ = t := by simp [γ, norm_smul, abs_of_pos ht0, he₀_norm]
        refine ⟨?_, ht0, htr.trans_lt hr1⟩
        rw [unitGauge_closedBall_eq (θ' 0) hθ' (γ t), div_le_iff₀ hθ', hnorm]; exact htr
    rw [Measure.restrict_apply (hγ_cont.measurable h_meas), h_pre, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (le_of_lt hr0)]
  let τ : ℝ := 1 / 2
  have hτ₀ : 0 < τ := by norm_num
  have hτ₁ : τ < 1 := by norm_num
  have hθ0 : θ 0 = 1 := by simp [θ, e_th]
  have hθ0_pos : 0 < θ 0 := by rw [hθ0]; exact zero_lt_one
  have hρ_eq : quantileRadius P (C θ) τ = 1 / 2 := by
    rw [quantileRadius_def]
    have h_half : scoreCdf P (C θ) (1 / 2) = 1 / 2 := by
      rw [h_cdf_eq θ (1 / 2) hθ0_pos (by rw [hθ0]; norm_num) (by rw [hθ0]; norm_num),
        hθ0, mul_one]
    refine le_antisymm (csInf_le ⟨0, fun _ hr ↦ hr.1.le⟩ ⟨by norm_num, by linarith⟩)
      (le_csInf ⟨1 / 2, by norm_num, by linarith⟩ fun r ⟨hr_pos, hr_cdf⟩ ↦ ?_)
    by_contra hr_lt; push Not at hr_lt
    rw [h_cdf_eq θ r hθ0_pos (by rw [hθ0, mul_one]; exact hr_pos)
      (by rw [hθ0, mul_one]; linarith), hθ0, mul_one] at hr_cdf
    dsimp only [τ] at hr_cdf; linarith
  have hreg : HasQuantileRegularity P C τ θ := by
    rw [hasQuantileRegularity_iff, hρ_eq]
    have h_open_prod : IsOpen {q : EuclideanSpace ℝ (Fin 1) × ℝ |
        0 < innerSL ℝ e_th q.1 ∧ 0 < q.2 * innerSL ℝ e_th q.1 ∧
          q.2 * innerSL ℝ e_th q.1 < 1} :=
      (isOpen_lt continuous_const ((innerSL ℝ e_th).continuous.comp continuous_fst)).inter
        ((isOpen_lt continuous_const (continuous_snd.mul
          ((innerSL ℝ e_th).continuous.comp continuous_fst))).inter
        (isOpen_lt (continuous_snd.mul
          ((innerSL ℝ e_th).continuous.comp continuous_fst)) continuous_const))
    have h_mem_prod : (θ, (1 / 2 : ℝ)) ∈ {q : EuclideanSpace ℝ (Fin 1) × ℝ |
        0 < innerSL ℝ e_th q.1 ∧ 0 < q.2 * innerSL ℝ e_th q.1 ∧
          q.2 * innerSL ℝ e_th q.1 < 1} := by
      simp only [mem_ofPred_eq, innerSL_apply_apply, h_coord_th, hθ0]
      norm_num
    have h_ev_prod :
        (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ scoreCdf P (C q.1) q.2) =ᶠ[𝓝 (θ, 1 / 2)]
        (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ q.2 * innerSL ℝ e_th q.1) := by
      filter_upwards [h_open_prod.mem_nhds h_mem_prod] with q ⟨hq1, hq2, hq3⟩
      rw [h_cdf_eq q.1 q.2 (by simpa [h_coord_th] using hq1)
        (by simpa [h_coord_th] using hq2) (by simpa [h_coord_th] using hq3)]
      simp [h_coord_th]
    refine ⟨(contDiffAt_snd.mul ((innerSL ℝ e_th).contDiff.contDiffAt.comp (θ, 1 / 2)
      contDiffAt_fst)).congr_of_eventuallyEq h_ev_prod, ?_⟩
    have h_ev_r : (fun r : ℝ ↦ scoreCdf P (C θ) r) =ᶠ[𝓝 (1 / 2)] (fun r : ℝ ↦ r) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)] with r ⟨hr0, hr1⟩
      rw [h_cdf_eq θ r hθ0_pos (by rw [hθ0, mul_one]; exact hr0)
        (by rw [hθ0, mul_one]; exact hr1), hθ0, mul_one]
    rw [((hasDerivAt_id (1 / 2)).congr_of_eventuallyEq h_ev_r).deriv]; exact zero_lt_one
  let X : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
  let f : EuclideanSpace ℝ (Fin 1) → WithTop ℝ := fun x ↦ (((x 0) ^ 2 : ℝ) : WithTop ℝ)
  let a : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ -x 0
  let w : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  let b : Fin 1 → ℝ := fun _ ↦ 0
  have hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)} := by
    rintro ⟨x₁, r₁⟩ hr₁ ⟨x₂, r₂⟩ hr₂ t₁ t₂ ht₁ ht₂ ht
    simp only [f, mem_ofPred_eq, WithTop.coe_le_coe] at hr₁ hr₂ ⊢
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    have h_id : t₁ * (x₁ 0) ^ 2 + t₂ * (x₂ 0) ^ 2 - (t₁ * x₁ 0 + t₂ * x₂ 0) ^ 2 =
        t₁ * t₂ * (x₁ 0 - x₂ 0) ^ 2 := by
      calc t₁ * (x₁ 0) ^ 2 + t₂ * (x₂ 0) ^ 2 - (t₁ * x₁ 0 + t₂ * x₂ 0) ^ 2
          = (t₁ + t₂) * (t₁ * (x₁ 0) ^ 2 + t₂ * (x₂ 0) ^ 2) -
              (t₁ * x₁ 0 + t₂ * x₂ 0) ^ 2 := by rw [ht, one_mul]
        _ = t₁ * t₂ * (x₁ 0 - x₂ 0) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ht₁ ht₂) (sq_nonneg (x₁ 0 - x₂ 0))]
  have ha_conv : ∀ j : Fin 1, ConvexOn ℝ X (a j) := fun _ ↦
    ⟨convex_univ, fun x₁ _ x₂ _ t₁ t₂ _ _ _ ↦ by
      simp only [a, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]; linarith⟩
  have h_sup_eq : ∀ (θ' : EuclideanSpace ℝ (Fin 1)) (r : ℝ), 0 < θ' 0 → 0 < r →
      Convex.supportFun (uncertaintySet (C θ') r) e₀ = r * θ' 0 := by
    intro θ' r hθ' hr
    rw [supportFun_uncertaintySet_eq_mul (hC_reg θ' hθ') hr e₀,
      Convex.supportFun_closedBall hθ'.le e₀, he₀_norm, mul_one]
  have hsmooth : HasSupportSmoothness Θ C w := fun _ r hr ↦
    (contDiff_const.mul (innerSL ℝ e_th).contDiff).contDiffOn.congr fun θ' hθ' ↦ by
      rw [h_sup_eq θ' r hθ' hr, innerSL_apply_apply, h_coord_th]
  have hslater : HasSlaterCondition X f a w b (C θ) (quantileRadius P (C θ) τ) := by
    refine ⟨⟨0, fun x _ ↦ WithTop.coe_le_coe.2 (sq_nonneg (x 0))⟩,
      EuclideanSpace.single 0 (1 : ℝ), interior_subset_intrinsicInterior (by simp [X]),
      WithTop.coe_lt_top _, fun _ ↦ ?_⟩
    rw [hρ_eq, h_sup_eq θ (1 / 2) (by simp [θ, e_th]) (by norm_num)]
    simp [a, b, θ, e_th]; norm_num
  let μStar : Fin 1 → ℝ := fun _ ↦ 1
  have h_dual_eval : ∀ μ : Fin 1 → ℝ,
      lagrangeDual X f a w b (C θ) (quantileRadius P (C θ) τ) μ =
        ((1 / 4 - (μ 0 - 1) ^ 2 / 4 : ℝ) : EReal) := by
    intro μ; rw [lagrangeDual_eq_iInf]
    have h_sup_val :
        Convex.supportFun (uncertaintySet (C θ) (quantileRadius P (C θ) τ)) e₀ = 1 / 2 := by
      rw [hρ_eq, h_sup_eq θ (1 / 2) (by simp [θ, e_th]) (by norm_num)]; simp [θ, e_th]
    have h_term : ∀ x : EuclideanSpace ℝ (Fin 1),
        ((f x).toEReal + ((∑ j : Fin 1, μ j * (a j x +
            Convex.supportFun (uncertaintySet (C θ) (quantileRadius P (C θ) τ)) (w j) - b j) :
            ℝ) : EReal)) =
        ((((x 0 - μ 0 / 2) ^ 2 + (1 / 4 - (μ 0 - 1) ^ 2 / 4) : ℝ) : EReal)) := fun x ↦ by
      simp only [f, a, w, b, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        h_sup_val, sub_zero, WithTop.toEReal_coe, ← EReal.coe_add]; congr 1; ring
    refine le_antisymm ?_ (le_iInf₂ fun x _ ↦ by
      rw [h_term x, EReal.coe_le_coe_iff]; linarith [sq_nonneg (x 0 - μ 0 / 2)])
    refine (iInf₂_le (EuclideanSpace.single 0 (μ 0 / 2)) (mem_univ _)).trans_eq ?_
    rw [h_term]; simp
  have hμ_mem : μStar ∈ dualOptimizerSet X f a w b (C θ) (quantileRadius P (C θ) τ) := by
    refine ⟨fun _ ↦ zero_le_one, fun ν _ ↦ ?_⟩
    rw [h_dual_eval ν, h_dual_eval μStar, EReal.coe_le_coe_iff]
    simp only [μStar, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero]
    linarith [sq_nonneg (ν 0 - 1)]
  have huniq : Subsingleton (dualOptimizerSet X f a w b (C θ) (quantileRadius P (C θ) τ)) := by
    refine ⟨fun ⟨μ₁, hμ₁⟩ ⟨μ₂, hμ₂⟩ ↦ Subtype.ext ?_⟩
    have h_eq_one : ∀ μ ∈ dualOptimizerSet X f a w b (C θ) (quantileRadius P (C θ) τ),
        μ = μStar := fun μ hμ ↦ by
      have h_le := hμ.2 μStar (fun _ ↦ zero_le_one)
      rw [h_dual_eval μStar, h_dual_eval μ, EReal.coe_le_coe_iff] at h_le
      simp only [μStar, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, sub_zero] at h_le
      have h_m0 : μ 0 = 1 :=
        sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _)))
      ext j; fin_cases j; exact h_m0
    change μ₁ = μ₂; rw [h_eq_one μ₁ hμ₁, h_eq_one μ₂ hμ₂]
  have hρ_pos : 0 < quantileRadius P (C θ) τ := hρ_eq ▸ by norm_num
  exact ⟨P, hP_prob, X, f, a, w, b, Θ, C, τ, θ, μStar, hθ_int, hC_reg, hτ₀, hτ₁,
    hρ_pos, convex_univ, hf_conv, ha_conv, hslater, hsmooth, hreg, hμ_mem, huniq,
    (envelope_sensitivity_theta hθ_int hC_reg hρ_pos convex_univ hf_conv ha_conv hslater hsmooth
      hμ_mem).2 huniq,
    (envelope_sensitivity_rho hθ_int hC_reg hρ_pos convex_univ hf_conv ha_conv hslater hsmooth
      hμ_mem).2 huniq,
    hasGradientAt_quantileRadius P (hC_reg θ hθ_mem) hτ₀ hτ₁ hreg,
    hasGradientAt_profiledObjective_of_unique_dual P hθ_int hC_reg hτ₀ hτ₁ convex_univ hf_conv
      ha_conv hslater hsmooth hreg hμ_mem huniq⟩

/-- Counterexample showing why `P.real {0} < τ` cannot be omitted in `radius_profiling`
(Proposition `prop:profiling`): for `P = Measure.dirac 0` and `τ = 1/2`, all unit-set,
closed-convexity, and lower-boundedness assumptions hold, yet `quantileRadius P (C 0) τ = 0`
(violating the bilevel `0 < ρ` feasibility condition), `robustValue` at `0` equals `0`, and
`robustValue` at every `ρ > 0` equals `⊤` (so the bilevel infimum over `ρ > 0` is `⊤ ≠ 0`). -/
theorem radius_profiling_counterexample_atom_at_zero :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1))) (f : EuclideanSpace ℝ (Fin 1) → WithTop ℝ)
      (a : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (w : Fin 1 → EuclideanSpace ℝ (Fin 1)) (b : Fin 1 → ℝ)
      (C : Set (EuclideanSpace ℝ (Fin 1)))
      (P : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure P) (τ : ℝ),
      Convex.IsOriginConvexBody C ∧ IsClosed X ∧ Convex ℝ X ∧
        Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)} ∧
        (∀ j, ConvexOn ℝ X (a j)) ∧
        (∃ M : ℝ, ∀ x ∈ X, (M : WithTop ℝ) ≤ f x) ∧
        0 < τ ∧ τ < 1 ∧
        quantileRadius P C τ = 0 ∧
        sInf ((fun ρ ↦ robustValue X f a w b C ρ) ''
            {ρ : ℝ | 0 < ρ ∧ τ ≤ scoreCdf P C ρ}) = ⊤ ∧
        robustValue X f a w b C (quantileRadius P C τ) = (0 : EReal) ∧
        sInf ((fun ρ ↦ robustValue X f a w b C ρ) ''
            {ρ : ℝ | 0 < ρ ∧ τ ≤ scoreCdf P C ρ}) ≠
          robustValue X f a w b C (quantileRadius P C τ) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
  let f : EuclideanSpace ℝ (Fin 1) → WithTop ℝ := fun x ↦ (x 0 : WithTop ℝ)
  let a : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x 0
  let w : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
  let b : Fin 1 → ℝ := fun _ ↦ 0
  let C : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let P : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
  let τ : ℝ := 1 / 2
  have hC : Convex.IsOriginConvexBody C := Convex.isOriginConvexBody_closedBall zero_lt_one
  have h_eval0 :
      EuclideanSpace.equiv (Fin 1) ℝ ⁻¹' {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (0 : ℝ) 1} = X := by
    ext x; simp [X]
  have hX_closed : IsClosed X :=
    h_eval0 ▸ ((isClosed_Icc.preimage (continuous_apply 0)).preimage
      (EuclideanSpace.equiv (Fin 1) ℝ).continuous)
  have hX_conv : Convex ℝ X := by
    intro x₁ hx₁ x₂ hx₂ t₁ t₂ ht₁ ht₂ ht
    simp only [X, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx₁ hx₂ ⊢
    constructor <;> nlinarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]
  have hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)} := by
    rintro ⟨x₁, r₁⟩ hr₁ ⟨x₂, r₂⟩ hr₂ t₁ t₂ ht₁ ht₂ _
    simp only [f, mem_ofPred_eq, WithTop.coe_le_coe, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      PiLp.add_apply, PiLp.smul_apply] at hr₁ hr₂ ⊢
    nlinarith
  have ha_conv : ∀ j : Fin 1, ConvexOn ℝ X (a j) := fun _ ↦
    ⟨hX_conv, fun x₁ _ x₂ _ t₁ t₂ _ _ _ ↦ by
      simp only [a, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]; linarith⟩
  have hM : ∃ M : ℝ, ∀ x ∈ X, (M : WithTop ℝ) ≤ f x :=
    ⟨0, fun x hx ↦ WithTop.coe_le_coe.2 hx.1⟩
  have h_cdf_dirac : ∀ r : ℝ, 0 ≤ r → scoreCdf P C r = 1 := fun r hr ↦ by
    rw [scoreCdf_def, Measure.real]
    dsimp only [P]
    rw [← uncertaintySet_def, Measure.dirac_apply' 0 (measurableSet_uncertaintySet hC r),
      Set.indicator_of_mem]
    · simp
    · simpa [mem_uncertaintySet_iff, unitGauge_zero] using hr
  have hρ_zero : quantileRadius P C τ = 0 := by
    rw [quantileRadius_def]
    have hset : {r : ℝ | 0 < r ∧ τ ≤ scoreCdf P C r} = Set.Ioi (0 : ℝ) := by
      ext r; simp only [mem_ofPred_eq, mem_Ioi, and_iff_left_iff_imp]
      intro hr; rw [h_cdf_dirac r hr.le]; dsimp only [τ]; norm_num
    rw [hset, csInf_Ioi]
  have h_sup_ball : ∀ r : ℝ, 0 ≤ r →
      Convex.supportFun (uncertaintySet C r) e₀ = r := fun r hr ↦ by
    rw [supportFun_uncertaintySet_eq_mul_of_nonneg hC hr e₀,
      Convex.supportFun_closedBall zero_le_one e₀, he₀_norm, mul_one, mul_one]
  have h_val_pos : ∀ r : ℝ, 0 < r → robustValue X f a w b C r = ⊤ := fun r hr ↦ by
    have h_empty : robustFeasible X a w b C r = ∅ := by
      ext x; simp only [mem_robustFeasible_iff, mem_empty_iff_false, iff_false, not_and]
      intro hx hcon
      have h0 := hcon 0
      simp only [a, w, b, h_sup_ball r hr.le] at h0
      linarith [hx.1]
    rw [robustValue_def, h_empty, image_empty, sInf_empty]
  have h_bilevel_top : sInf ((fun ρ ↦ robustValue X f a w b C ρ) ''
      {ρ : ℝ | 0 < ρ ∧ τ ≤ scoreCdf P C ρ}) = ⊤ := by
    have h_sub : (fun ρ ↦ robustValue X f a w b C ρ) ''
        {ρ : ℝ | 0 < ρ ∧ τ ≤ scoreCdf P C ρ} = {⊤} := by
      ext z; simp only [mem_image, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨ρ, ⟨hρ, _⟩, rfl⟩; exact h_val_pos ρ hρ
      · rintro rfl; refine ⟨1, ⟨zero_lt_one, ?_⟩, h_val_pos 1 zero_lt_one⟩
        rw [h_cdf_dirac 1 zero_le_one]; dsimp only [τ]; norm_num
    rw [h_sub, sInf_singleton]
  have h_val_zero : robustValue X f a w b C 0 = (0 : EReal) := by
    rw [robustValue_def]
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ robustFeasible X a w b C 0 :=
      ⟨⟨by simp, by simp⟩, fun _ ↦ by
        dsimp only [a, w, b]
        rw [PiLp.zero_apply, h_sup_ball 0 le_rfl, add_zero]⟩
    refine le_antisymm (sInf_le ⟨0, h0_mem, ?_⟩) (le_sInf fun z hz ↦ ?_)
    · simp only [f, PiLp.zero_apply, WithTop.toEReal_coe, EReal.coe_zero]
    · rcases hz with ⟨x, hx, rfl⟩
      simp only [f, WithTop.toEReal_coe, EReal.coe_nonneg]
      exact hx.1.1
  refine ⟨X, f, a, w, b, C, P, inferInstance, τ, hC, hX_closed, hX_conv, hf_conv, ha_conv, hM,
    by norm_num, by norm_num, hρ_zero, h_bilevel_top, hρ_zero ▸ h_val_zero, ?_⟩
  rw [h_bilevel_top, hρ_zero, h_val_zero]
  exact EReal.top_ne_coe 0

end

end Papers.arxiv_2604_05167
