module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyue Chen, David Šiška, Lukasz Szpruch,
   "Global linear convergence of entropy-regularized softmax policy gradient beyond tabular
   MDPs", arXiv:2605.24939 (v1), https://arxiv.org/abs/2605.24939v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2605_24939.PolicySmoothness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Policy Gradient Formula and Local Lipschitz Continuity

This module establishes the policy gradient formula for `valueFun` and `valueRho`, the uniform
norm bound on `objGrad` over `paramBall`, and the local Lipschitz continuity of
`θ ↦ objGrad ... θ` in `arXiv:2605.24939v1`.

## Main declarations

- `Papers.arxiv_2605_24939.hasGradientAt_valueFun`: pointwise gradient of
  `θ ↦ valueFun ... θ s₀`.
- `Papers.arxiv_2605_24939.hasGradientAt_valueRho`: policy gradient formula
  (`prp:app:mdp:Gradient_of_the_Objective`).
- `Papers.arxiv_2605_24939.norm_objGrad_le`: uniform gradient norm bound on `paramBall`.
- `Papers.arxiv_2605_24939.norm_objGrad_sub_le`: local Lipschitz continuity of the objective
  gradient (`prp:app:mdp:local_lipchitiz_conitinuity_mdp`).

## Source correspondence

Corresponds to `log_lin_conv_arxiv.tex` (`arXiv:2605.24939v1`):
- `prp:app:mdp:Gradient_of_the_Objective` (`L1052–1057`, `L2522–2664`): `hasGradientAt_valueRho`.
- `prp:app:mdp:local_lipchitiz_conitinuity_mdp` (`L1059–1067`, `L2666–2710`):
  `norm_objGrad_sub_le`.

## Formalization Notes

In `prp:app:mdp:local_lipchitiz_conitinuity_mdp` (`L1059–1067`), both parameters `θ` and `θ'`
are required to belong to `paramBall μ g hg hg_bdd R` (omitted for `θ'` in the informal
proposition statement, and `L2701` inside the proof writes `ρ` instead of `s'` for the value
gradient inside the transition integral).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2605_24939

section Helpers

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ}

private lemma norm_integral_le_of_prob {m : Measure α} [IsProbabilityMeasure m]
    {f : α → E} (hf : Integrable f m) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    ‖∫ x, f x ∂m‖ ≤ C :=
  (norm_integral_le_integral_norm _).trans
    ((integral_mono hf.norm (integrable_const C) hC).trans_eq (by simp))

private lemma abs_integral_le_of_prob {m : Measure α} [IsProbabilityMeasure m]
    {f : α → ℝ} (hf : Integrable f m) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂m| ≤ C := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_of_prob hf (fun x ↦ by
    simpa only [Real.norm_eq_abs] using hC x)

private lemma inner_integral_left_eq {m : Measure α}
    {f : α → EuclideanSpace ℝ (Fin p)} (hf : Integrable f m) (v : EuclideanSpace ℝ (Fin p)) :
    ⟪∫ x, f x ∂m, v⟫_ℝ = ∫ x, ⟪f x, v⟫_ℝ ∂m := by
  have hcomm := ContinuousLinearMap.integral_comp_comm
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) v) hf
  rw [real_inner_comm]
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) v) (∫ x, f x ∂m) = _
  rw [← hcomm]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm])

private lemma integrable_inner_left {m : Measure α}
    {f : α → EuclideanSpace ℝ (Fin p)} (hf : Integrable f m) (v : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun x ↦ ⟪f x, v⟫_ℝ) m := by
  have heq : (fun x ↦ ⟪f x, v⟫_ℝ) = fun x ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) v) (f x) := by
    ext x; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [heq]; exact ContinuousLinearMap.integrable_comp _ hf

private lemma hasGradientAt_inner_right (v θ : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (fun θ' ↦ ⟪θ', v⟫_ℝ) v θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hL : HasFDerivAt
      (fun θ' ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) v θ')
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) v) θ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) v).hasFDerivAt (x := θ)
  have h_eq : (fun θ' ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) v θ') =
      fun θ' ↦ ⟪θ', v⟫_ℝ := by ext θ'; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rwa [h_eq] at hL

end Helpers

/-! ### Objective Gradient and Local Lipschitz Continuity -/

section ObjectiveGradient

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {p : ℕ}

private lemma integral_occupancyKernel_bellman_eq (P : Kernel (S × A) S) [IsMarkovKernel P]
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] (s₀ : S) (φ r : BoundedBorelMap S ℝ)
    (hbell : ∀ s, φ s = r s + γ * ∫ s', φ s' ∂(policyTransition P π s)) :
    φ s₀ = (1 - γ)⁻¹ * ∫ s, r s ∂(occupancyKernel P γ π s₀) := by
  let κ := policyTransition P π
  have hsumm : ∀ (ψ : BoundedBorelMap S ℝ),
      Summable (fun t : ℕ ↦ γ ^ t * ∫ s, ψ s ∂((κ ^ t) s₀)) := fun ψ ↦
    Summable.of_norm_bounded (g := fun t : ℕ ↦ γ ^ t * ‖ψ‖)
      ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right ‖ψ‖) fun t ↦ by
        have := isMarkovKernel_policyTransition_pow P π t
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
        exact mul_le_mul_of_nonneg_left
          (abs_integral_le_of_prob (ψ.integrable _) fun s ↦ ψ.norm_coe_le_norm s)
          (pow_nonneg hγ₀ t)
  have hstep : ∀ t : ℕ, ∫ s, r s ∂((κ ^ t) s₀) =
      ∫ s, φ s ∂((κ ^ t) s₀) - γ * ∫ s, φ s ∂((κ ^ (t + 1)) s₀) := by
    intro t
    have := isMarkovKernel_policyTransition_pow P π t
    have hcomp : ∫ s, φ s ∂((κ ^ (t + 1)) s₀) = ∫ s, ∫ s', φ s' ∂(κ s) ∂((κ ^ t) s₀) := by
      rw [show κ ^ (t + 1) = κ ∘ₖ (κ ^ t) from _root_.pow_succ' κ t]
      exact Kernel.integral_comp (φ.integrable _)
    have hint_k : Integrable (fun s ↦ γ * ∫ s', φ s' ∂(κ s)) ((κ ^ t) s₀) :=
      Integrable.of_bound ((MeasureTheory.StronglyMeasurable.integral_kernel
        φ.measurable.stronglyMeasurable (κ := κ)).aestronglyMeasurable.const_mul γ) (γ * ‖φ‖)
        (.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ₀]
          exact mul_le_mul_of_nonneg_left
            (abs_integral_le_of_prob (φ.integrable _) fun s' ↦ φ.norm_coe_le_norm s') hγ₀)
    rw [integral_congr_ae (f := fun s ↦ φ s) (.of_forall hbell),
      integral_add (r.integrable _) hint_k, integral_const_mul, ← hcomp]; ring
  rw [integral_occupancyKernel P hγ₀ hγ₁ π s₀ r, ← mul_assoc,
    inv_mul_cancel₀ (sub_pos.mpr hγ₁).ne', one_mul]
  have htsum_eq : (∑' t : ℕ, γ ^ t * ∫ s, r s ∂((κ ^ t) s₀)) =
      (∑' t : ℕ, γ ^ t * ∫ s, φ s ∂((κ ^ t) s₀)) -
      (∑' t : ℕ, γ ^ (t + 1) * ∫ s, φ s ∂((κ ^ (t + 1)) s₀)) := by
    rw [← (hsumm φ).tsum_sub ((summable_nat_add_iff 1).mpr (hsumm φ))]
    exact tsum_congr fun t ↦ by rw [hstep t, mul_sub, ← mul_assoc, ← _root_.pow_succ γ t]
  rw [htsum_eq, (hsumm φ).tsum_eq_zero_add]
  have h0 : (κ ^ 0) s₀ = Measure.dirac s₀ := by
    have hpow0 : κ ^ 0 = Kernel.id := _root_.pow_zero _; rw [hpow0, Kernel.id_apply]
  rw [pow_zero, one_mul, h0, MeasureTheory.integral_dirac' _ s₀ φ.measurable.stronglyMeasurable]
  ring

private lemma abs_integral_piTheta_taylor_le (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ h : EuclideanSpace ℝ (Fin p)) (s : S)
    {u : A → ℝ} (hu_meas : Measurable u) {M : ℝ} (hM : 0 ≤ M) (hu_bdd : ∀ a, |u a| ≤ M) :
    |(∫ a, u a ∂(piTheta μ g hg hg_bdd (θ + h) s) -
      ∫ a, u a ∂(piTheta μ g hg hg_bdd θ s)) -
      ⟪∫ a, u a • centeredFeature g (piTheta μ g hg hg_bdd θ) s a
        ∂(piTheta μ g hg hg_bdd θ s), h⟫_ℝ| ≤ 4 * M * ‖h‖ ^ 2 := by
  let L : EuclideanSpace ℝ (Fin p) → StrongDual ℝ (EuclideanSpace ℝ (Fin p)) := fun x ↦
    ∫ a, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
      (centeredFeature g (piTheta μ g hg hg_bdd x) s a)).smulRight (u a)
      ∂(piTheta μ g hg hg_bdd x s)
  have hu_norm : ∀ a, ‖u a‖ ≤ M := fun a ↦ by simpa only [Real.norm_eq_abs] using hu_bdd a
  have hfd := fun x ↦
    hasFDerivAt_integral_piTheta μ g hg hg_bdd x s hu_meas.aestronglyMeasurable hu_norm
  let φ : EuclideanSpace ℝ (Fin p) → ℝ := fun y ↦
    (∫ a, u a ∂(piTheta μ g hg hg_bdd y s)) - L θ (y - θ)
  have hφ_fd : ∀ x, HasFDerivAt φ (L x - L θ) x := fun x ↦
    (hfd x).sub (by
      rw [show (fun y ↦ L θ (y - θ)) = fun y ↦ L θ y - L θ θ by ext y; exact map_sub _ _ _]
      exact (L θ).hasFDerivAt.sub_const _)
  have hL_lip : ∀ x, ‖L x - L θ‖ ≤ 4 * M * ‖x - θ‖ := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hL_eval : ∀ y, L y v =
        ∫ a, ⟪centeredFeature g (piTheta μ g hg hg_bdd y) s a, v⟫_ℝ * u a
          ∂(piTheta μ g hg hg_bdd y s) := fun y ↦ by
      have hcomm := ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.apply ℝ ℝ v)
        (integrable_smulRight_piTheta μ g hg hg_bdd y s hu_meas.aestronglyMeasurable hu_norm)
      change (ContinuousLinearMap.apply ℝ ℝ v) (L y) = _; rw [← hcomm]
      exact integral_congr_ae (.of_forall fun a ↦ by
        simp [ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply])
    rw [sub_apply, hL_eval x, hL_eval θ, Real.norm_eq_abs]
    let f₁ : A → ℝ := fun a ↦ ⟪centeredFeature g (piTheta μ g hg hg_bdd x) s a, v⟫_ℝ * u a
    let f₂ : A → ℝ := fun a ↦ ⟪centeredFeature g (piTheta μ g hg hg_bdd θ) s a, v⟫_ℝ * u a
    have hf_meas : ∀ y, Measurable (fun a ↦
        ⟪centeredFeature g (piTheta μ g hg hg_bdd y) s a, v⟫_ℝ * u a) := fun y ↦
      ((continuous_id.inner continuous_const).measurable.comp
        (measurable_centeredFeature_at g hg (piTheta μ g hg hg_bdd y) s)).mul hu_meas
    have hf_bdd : ∀ y a, |⟪centeredFeature g (piTheta μ g hg hg_bdd y) s a, v⟫_ℝ * u a| ≤
        2 * M * ‖v‖ := fun y a ↦ by
      rw [abs_mul]
      exact (mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (norm_gradLogPiTheta_le μ g hg hg_bdd y s a) (norm_nonneg v))) (hu_bdd a) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hint1 : Integrable f₁ (piTheta μ g hg hg_bdd x s) :=
      Integrable.of_bound (hf_meas x).aestronglyMeasurable (2 * M * ‖v‖)
        (.of_forall fun a ↦ by simpa only [Real.norm_eq_abs] using hf_bdd x a)
    have hint2x : Integrable f₂ (piTheta μ g hg hg_bdd x s) :=
      Integrable.of_bound (hf_meas θ).aestronglyMeasurable (2 * M * ‖v‖)
        (.of_forall fun a ↦ by simpa only [Real.norm_eq_abs] using hf_bdd θ a)
    have hterm1 : |∫ a, (f₁ a - f₂ a) ∂(piTheta μ g hg hg_bdd x s)| ≤ 2 * M * ‖x - θ‖ * ‖v‖ :=
      abs_integral_le_of_prob (hint1.sub hint2x) fun a ↦ by
        dsimp only [Pi.sub_apply]
        rw [show f₁ a - f₂ a = ⟪centeredFeature g (piTheta μ g hg hg_bdd x) s a -
          centeredFeature g (piTheta μ g hg hg_bdd θ) s a, v⟫_ℝ * u a by
            simp only [f₁, f₂, inner_sub_left]; ring, abs_mul]
        exact (mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (norm_gradLogPiTheta_sub_le μ g hg hg_bdd x θ s a) (norm_nonneg v))) (hu_bdd a)
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hterm2 : |(∫ a, f₂ a ∂(piTheta μ g hg hg_bdd x s)) -
        (∫ a, f₂ a ∂(piTheta μ g hg hg_bdd θ s))| ≤ 2 * M * ‖x - θ‖ * ‖v‖ := by
      have hv := norm_integral_sub_integral_le_tvDist (piTheta μ g hg hg_bdd x s)
        (piTheta μ g hg hg_bdd θ s) (hf_meas θ).aestronglyMeasurable
        (fun a ↦ by simpa only [Real.norm_eq_abs] using hf_bdd θ a)
      rw [Real.norm_eq_abs] at hv
      exact (hv.trans (mul_le_mul_of_nonneg_left (tvDist_piTheta_le μ g hg hg_bdd x θ s)
        (by positivity))).trans_eq (by ring)
    change |(∫ a, f₁ a ∂(piTheta μ g hg hg_bdd x s)) -
      (∫ a, f₂ a ∂(piTheta μ g hg hg_bdd θ s))| ≤ 4 * M * ‖x - θ‖ * ‖v‖
    rw [show (∫ a, f₁ a ∂(piTheta μ g hg hg_bdd x s)) - (∫ a, f₂ a ∂(piTheta μ g hg hg_bdd θ s)) =
      (∫ a, (f₁ a - f₂ a) ∂(piTheta μ g hg hg_bdd x s)) +
      ((∫ a, f₂ a ∂(piTheta μ g hg hg_bdd x s)) - (∫ a, f₂ a ∂(piTheta μ g hg hg_bdd θ s))) by
        rw [integral_sub hint1 hint2x]; ring]
    exact ((abs_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by ring)
  have hmvt := (convex_closedBall θ ‖h‖).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ (hφ_fd x).differentiableAt)
    (fun x hx ↦ by
      rw [(hφ_fd x).fderiv]
      exact (hL_lip x).trans (mul_le_mul_of_nonneg_left
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx) (by positivity)))
    (Metric.mem_closedBall_self (norm_nonneg h))
    (show θ + h ∈ Metric.closedBall θ ‖h‖ by simp [Metric.mem_closedBall, dist_eq_norm])
  have hLθ_eq : L θ h = ⟪∫ a, u a • centeredFeature g (piTheta μ g hg hg_bdd θ) s a
      ∂(piTheta μ g hg hg_bdd θ s), h⟫_ℝ := by
    have hint_vec : Integrable (fun a ↦ u a • centeredFeature g (piTheta μ g hg hg_bdd θ) s a)
        (piTheta μ g hg hg_bdd θ s) :=
      Integrable.of_bound (hu_meas.smul (measurable_centeredFeature_at g hg _ s)
        ).aestronglyMeasurable (2 * M) (.of_forall fun a ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul (hu_bdd a) (norm_gradLogPiTheta_le μ g hg hg_bdd θ s a)
            (norm_nonneg _) hM).trans_eq (mul_comm M 2))
    have hcomm := ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.apply ℝ ℝ h)
      (integrable_smulRight_piTheta μ g hg hg_bdd θ s hu_meas.aestronglyMeasurable hu_norm)
    change (ContinuousLinearMap.apply ℝ ℝ h) (L θ) = _
    rw [← hcomm, inner_integral_left_eq hint_vec h]
    exact integral_congr_ae (.of_forall fun a ↦ by
      simp [ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
        inner_smul_left, mul_comm])
  have hφ_diff : φ (θ + h) - φ θ = (∫ a, u a ∂(piTheta μ g hg hg_bdd (θ + h) s) -
      ∫ a, u a ∂(piTheta μ g hg hg_bdd θ s)) - L θ h := by
    simp only [φ, add_sub_cancel_left, sub_self, map_zero, sub_zero]; ring
  rw [hφ_diff, hLθ_eq, Real.norm_eq_abs, add_sub_cancel_left] at hmvt
  simpa [sq, mul_assoc] using hmvt

private lemma abs_logPiThetaDensity_taylor_le (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1)
    (θ h : EuclideanSpace ℝ (Fin p)) (s : S) (a : A) :
    |logPiThetaDensity μ g hg hg_bdd (θ + h) (s, a) -
      logPiThetaDensity μ g hg hg_bdd θ (s, a) -
      ⟪centeredFeature g (piTheta μ g hg hg_bdd θ) s a, h⟫_ℝ| ≤ 2 * ‖h‖ ^ 2 := by
  let ψ : EuclideanSpace ℝ (Fin p) → ℝ := fun y ↦
    logPiThetaDensity μ g hg hg_bdd y (s, a) -
      ⟪centeredFeature g (piTheta μ g hg hg_bdd θ) s a, y - θ⟫_ℝ
  have hfd : ∀ x, HasFDerivAt ψ
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
        (centeredFeature g (piTheta μ g hg hg_bdd x) s a -
          centeredFeature g (piTheta μ g hg hg_bdd θ) s a)) x := fun x ↦ by
    have h2 : HasFDerivAt (fun y ↦ ⟪centeredFeature g (piTheta μ g hg hg_bdd θ) s a, y - θ⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))
          (centeredFeature g (piTheta μ g hg hg_bdd θ) s a)) x := by
      rw [show (fun y ↦ ⟪centeredFeature g (piTheta μ g hg hg_bdd θ) s a, y - θ⟫_ℝ) =
        fun y ↦ ⟪y, centeredFeature g (piTheta μ g hg hg_bdd θ) s a⟫_ℝ -
          ⟪centeredFeature g (piTheta μ g hg hg_bdd θ) s a, θ⟫_ℝ by
            ext y; rw [inner_sub_right, real_inner_comm]]
      exact (hasGradientAt_inner_right _ x).hasFDerivAt.sub_const _
    have hsub := (hasGradientAt_logPiThetaDensity μ g hg hg_bdd x s a).hasFDerivAt.sub h2
    rwa [← map_sub] at hsub
  have hmvt := (convex_closedBall θ ‖h‖).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ (hfd x).differentiableAt)
    (fun x hx ↦ by
      rw [(hfd x).fderiv, LinearIsometryEquiv.norm_map]
      exact (norm_gradLogPiTheta_sub_le μ g hg hg_bdd x θ s a).trans
        (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)
          zero_le_two))
    (Metric.mem_closedBall_self (norm_nonneg h))
    (show θ + h ∈ Metric.closedBall θ ‖h‖ by simp [Metric.mem_closedBall, dist_eq_norm])
  have hψ_diff : ψ (θ + h) - ψ θ = logPiThetaDensity μ g hg hg_bdd (θ + h) (s, a) -
      logPiThetaDensity μ g hg hg_bdd θ (s, a) -
      ⟪centeredFeature g (piTheta μ g hg hg_bdd θ) s a, h⟫_ℝ := by
    simp only [ψ, add_sub_cancel_left, sub_self, inner_zero_right, sub_zero]; ring
  rw [hψ_diff, Real.norm_eq_abs, add_sub_cancel_left] at hmvt
  simpa [sq, mul_assoc] using hmvt

private lemma measurable_innerObjGrad (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) :
    Measurable (fun s ↦ ∫ a,
      (qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a) +
        τ * logPiThetaDensity μ g hg hg_bdd θ (s, a)) •
        centeredFeature g (piTheta μ g hg hg_bdd θ) s a
      ∂(piTheta μ g hg hg_bdd θ s)) := by
  have heq : (fun s ↦ ∫ a, (qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a) +
        τ * logPiThetaDensity μ g hg hg_bdd θ (s, a)) •
        centeredFeature g (piTheta μ g hg hg_bdd θ) s a ∂(piTheta μ g hg hg_bdd θ s)) =
      fun s ↦ ∫ a, softmaxDensity μ (featureScore g hg hg_bdd θ) s a •
        ((qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a) +
          τ * logPiThetaDensity μ g hg hg_bdd θ (s, a)) •
          centeredFeature g (piTheta μ g hg hg_bdd θ) s a) ∂μ := by
    funext s; rw [piTheta_def, integral_softmaxPolicy]
  rw [heq]
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right
    ((measurable_softmaxDensity μ (featureScore g hg hg_bdd θ)).smul
      (((qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ)).measurable.add
        ((logPiThetaDensity μ g hg hg_bdd θ).measurable.const_mul τ)).smul
        (measurable_centeredFeature_piTheta μ g hg hg_bdd θ))).stronglyMeasurable).measurable

private lemma norm_innerObjGrad_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p))
    {M : ℝ} (hM : 0 ≤ M)
    (hQ_bdd : ∀ s a, |qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a) +
      τ * logPiThetaDensity μ g hg hg_bdd θ (s, a)| ≤ M) (s : S) :
    ‖∫ a, (qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a) +
      τ * logPiThetaDensity μ g hg hg_bdd θ (s, a)) •
      centeredFeature g (piTheta μ g hg hg_bdd θ) s a
      ∂(piTheta μ g hg hg_bdd θ s)‖ ≤ M := by
  have hcf_meas := measurable_centeredFeature_at g hg (piTheta μ g hg hg_bdd θ) s
  have hu_meas : Measurable (fun a ↦
      qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a) +
        τ * logPiThetaDensity μ g hg hg_bdd θ (s, a)) :=
    ((qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ)).measurable.comp
      (measurable_const.prodMk measurable_id)).add
      (((logPiThetaDensity μ g hg hg_bdd θ).measurable.comp
        (measurable_const.prodMk measurable_id)).const_mul τ)
  have hint_vec : Integrable (fun a ↦
      (qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a) +
        τ * logPiThetaDensity μ g hg hg_bdd θ (s, a)) •
        centeredFeature g (piTheta μ g hg hg_bdd θ) s a) (piTheta μ g hg hg_bdd θ s) :=
    Integrable.of_bound (hu_meas.smul hcf_meas).aestronglyMeasurable (2 * M)
      (.of_forall fun a ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (hQ_bdd s a) (norm_gradLogPiTheta_le μ g hg hg_bdd θ s a)
          (norm_nonneg _) hM).trans_eq (mul_comm M 2))
  have hint_cf : Integrable (fun a ↦ ‖centeredFeature g (piTheta μ g hg hg_bdd θ) s a‖)
      (piTheta μ g hg hg_bdd θ s) :=
    Integrable.of_bound hcf_meas.norm.aestronglyMeasurable 2 (.of_forall fun a ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_gradLogPiTheta_le μ g hg hg_bdd θ s a)
  calc ‖∫ a, _ ∂(piTheta μ g hg hg_bdd θ s)‖
      ≤ ∫ a, ‖_ • centeredFeature g (piTheta μ g hg hg_bdd θ) s a‖
          ∂(piTheta μ g hg hg_bdd θ s) := norm_integral_le_integral_norm _
    _ ≤ ∫ a, M * ‖centeredFeature g (piTheta μ g hg hg_bdd θ) s a‖
          ∂(piTheta μ g hg hg_bdd θ s) :=
        integral_mono hint_vec.norm (hint_cf.const_mul M) fun a ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hQ_bdd s a) (norm_nonneg _)
    _ = M * ∫ a, ‖centeredFeature g (piTheta μ g hg hg_bdd θ) s a‖
          ∂(piTheta μ g hg hg_bdd θ s) := integral_const_mul _ _
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left
        (integral_norm_centeredFeature_le_one g hg hg_bdd (piTheta μ g hg hg_bdd θ) s) hM
    _ = M := mul_one M

private lemma valueFun_sub_quad_remainder (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) :
    ∃ C : ℝ, ∀ (h : EuclideanSpace ℝ (Fin p)) (s₀ : S),
      |valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd (θ + h)) s₀ -
        valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) s₀ -
        ⟪(1 - γ)⁻¹ • ∫ s, ∫ a,
            (qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a) +
              τ * logPiThetaDensity μ g hg hg_bdd θ (s, a)) •
              centeredFeature g (piTheta μ g hg hg_bdd θ) s a
            ∂(piTheta μ g hg hg_bdd θ s)
            ∂(occupancyKernel P γ (piTheta μ g hg hg_bdd θ) s₀), h⟫_ℝ| ≤ C * ‖h‖ ^ 2 := by
  let fθ := featureScore g hg hg_bdd θ
  let πθ := piTheta μ g hg hg_bdd θ
  let Vθ := valueFun P c γ τ hγ₀ hγ₁ μ fθ
  let Qθ := qValueFun P c γ τ hγ₀ hγ₁ μ fθ
  let ℓθ := logPiThetaDensity μ g hg hg_bdd θ
  let M : ℝ := ‖Qθ‖ + |τ| * ‖ℓθ‖
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have hQ_bdd : ∀ s a, |Qθ (s, a) + τ * ℓθ (s, a)| ≤ M := fun s a ↦ by
    calc |Qθ (s, a) + τ * ℓθ (s, a)| ≤ |Qθ (s, a)| + |τ| * |ℓθ (s, a)| := by
          simpa [abs_mul] using abs_add_le (Qθ (s, a)) (τ * ℓθ (s, a))
      _ ≤ ‖Qθ‖ + |τ| * ‖ℓθ‖ := add_le_add (Qθ.norm_coe_le_norm (s, a))
          (mul_le_mul_of_nonneg_left (ℓθ.norm_coe_le_norm (s, a)) (abs_nonneg _))
  let C₂ : ℝ := 4 * M + γ * (1 - γ)⁻¹ * (M + 2 * |τ|) + 4 * |τ|
  refine ⟨(1 - γ)⁻¹ * C₂, fun h s₀ ↦ ?_⟩
  let f' := featureScore g hg hg_bdd (θ + h)
  let π' := piTheta μ g hg hg_bdd (θ + h)
  let V' := valueFun P c γ τ hγ₀ hγ₁ μ f'
  let ℓ' := logPiThetaDensity μ g hg hg_bdd (θ + h)
  let ΔV : BoundedBorelMap S ℝ := V' - Vθ
  have hinv_nn : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hγ₁).le
  let δ_fn : S → ℝ := fun s ↦ ΔV s - γ * ∫ s', ΔV s' ∂(policyTransition P π' s)
  have hδ_eq : ∀ s, δ_fn s =
      (∫ a, (Qθ (s, a) + τ * ℓθ (s, a)) ∂(π' s) -
        ∫ a, (Qθ (s, a) + τ * ℓθ (s, a)) ∂(πθ s)) +
      τ * ∫ a, (ℓ' (s, a) - ℓθ (s, a)) ∂(π' s) := by
    intro s
    have hV' := valueFun_bellman P c γ τ hγ₀ hγ₁ μ f' s
    have hVθ := valueFun_bellman P c γ τ hγ₀ hγ₁ μ fθ s
    rw [(piTheta_def μ g hg hg_bdd (θ + h)).symm,
      (logPiThetaDensity_def μ g hg hg_bdd (θ + h)).symm] at hV'
    rw [(piTheta_def μ g hg hg_bdd θ).symm, (logPiThetaDensity_def μ g hg hg_bdd θ).symm] at hVθ
    have hint_u' : Integrable (fun a ↦ Qθ (s, a) + τ * ℓθ (s, a)) (π' s) :=
      Integrable.of_bound (((Qθ.measurable.comp (measurable_const.prodMk measurable_id)).add
        ((ℓθ.measurable.comp (measurable_const.prodMk measurable_id)).const_mul τ)
        ).aestronglyMeasurable) M (.of_forall fun a ↦ by
          simpa only [Real.norm_eq_abs] using hQ_bdd s a)
    have hint_l' : Integrable (fun a ↦ τ * (ℓ' (s, a) - ℓθ (s, a))) (π' s) :=
      Integrable.of_bound (((ℓ'.measurable.sub ℓθ.measurable).comp
        (measurable_const.prodMk measurable_id)).const_mul τ).aestronglyMeasurable
        (|τ| * (‖ℓ'‖ + ‖ℓθ‖)) (.of_forall fun a ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
            (ℓ'.norm_coe_le_norm (s, a)) (ℓθ.norm_coe_le_norm (s, a)))) (abs_nonneg _))
    have hint_PΔ : Integrable (fun a ↦ γ * ∫ s', ΔV s' ∂P (s, a)) (π' s) :=
      Integrable.of_bound (((MeasureTheory.StronglyMeasurable.integral_kernel
        ΔV.measurable.stronglyMeasurable (κ := P)).measurable.comp
        (measurable_const.prodMk measurable_id)).const_mul γ).aestronglyMeasurable (γ * ‖ΔV‖)
        (.of_forall fun a ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ₀]
          exact mul_le_mul_of_nonneg_left
            (abs_integral_le_of_prob (ΔV.integrable _) fun s' ↦ ΔV.norm_coe_le_norm s') hγ₀)
    have hV'_rw : V' s = ∫ a, (((Qθ (s, a) + τ * ℓθ (s, a)) + τ * (ℓ' (s, a) - ℓθ (s, a))) +
        γ * ∫ s', ΔV s' ∂P (s, a)) ∂(π' s) := by
      rw [hV']; refine integral_congr_ae (.of_forall fun a ↦ ?_); dsimp only
      have hPsub : ∫ s', V' s' ∂P (s, a) - ∫ s', Vθ s' ∂P (s, a) = ∫ s', ΔV s' ∂P (s, a) := by
        rw [← integral_sub (V'.integrable _) (Vθ.integrable _)]; rfl
      rw [qValueFun_apply P c γ τ hγ₀ hγ₁ μ fθ s a, ← hPsub]; ring
    have hVθ_rw : Vθ s = ∫ a, (Qθ (s, a) + τ * ℓθ (s, a)) ∂(πθ s) := by
      rw [hVθ]; exact integral_congr_ae (.of_forall fun a ↦ by
        dsimp only; rw [qValueFun_apply P c γ τ hγ₀ hγ₁ μ fθ s a]; ring)
    have hsplit : ∫ a, (((Qθ (s, a) + τ * ℓθ (s, a)) + τ * (ℓ' (s, a) - ℓθ (s, a))) +
        γ * ∫ s', ΔV s' ∂P (s, a)) ∂(π' s) =
        (∫ a, (Qθ (s, a) + τ * ℓθ (s, a)) ∂(π' s) +
          ∫ a, (τ * (ℓ' (s, a) - ℓθ (s, a))) ∂(π' s)) +
        ∫ a, (γ * ∫ s', ΔV s' ∂P (s, a)) ∂(π' s) := by
      rw [integral_add (f := fun a ↦ (Qθ (s, a) + τ * ℓθ (s, a)) + τ * (ℓ' (s, a) - ℓθ (s, a)))
        (hint_u'.add hint_l') hint_PΔ, integral_add hint_u' hint_l']
    change V' s - Vθ s - γ * ∫ s', ΔV s' ∂(policyTransition P π' s) = _
    rw [hV'_rw, hsplit, integral_const_mul, integral_const_mul,
      integral_policyTransition P π' s (ΔV.integrable _), hVθ_rw]; ring
  have htv_s : ∀ s, tvDist (π' s) (πθ s) ≤ ‖h‖ := fun s ↦ by
    simpa [π', πθ] using tvDist_piTheta_le μ g hg hg_bdd (θ + h) θ s
  have hδ_bdd : ∀ s, |δ_fn s| ≤ (M + 2 * |τ|) * ‖h‖ := fun s ↦ by
    rw [hδ_eq s]
    have h1 : |∫ a, (Qθ (s, a) + τ * ℓθ (s, a)) ∂(π' s) -
        ∫ a, (Qθ (s, a) + τ * ℓθ (s, a)) ∂(πθ s)| ≤ M * ‖h‖ := by
      have hv := norm_integral_sub_integral_le_tvDist (π' s) (πθ s)
        ((Qθ.measurable.comp (measurable_const.prodMk measurable_id)).add
          ((ℓθ.measurable.comp (measurable_const.prodMk measurable_id)).const_mul τ)
          ).aestronglyMeasurable (fun a ↦ by
            simp only [Pi.add_apply, Function.comp_apply, id_eq, Real.norm_eq_abs]
            exact hQ_bdd s a)
      rw [Real.norm_eq_abs] at hv
      exact hv.trans (mul_le_mul_of_nonneg_left (htv_s s) hM)
    have h2 : |τ * ∫ a, (ℓ' (s, a) - ℓθ (s, a)) ∂(π' s)| ≤ 2 * |τ| * ‖h‖ := by
      rw [abs_mul]
      have hsub_le : ∀ a, |ℓ' (s, a) - ℓθ (s, a)| ≤ 2 * ‖h‖ := fun a ↦ by
        simpa only [add_sub_cancel_left] using
          abs_logPiThetaDensity_sub_le μ g hg hg_bdd (θ + h) θ s a
      have hint_sub : Integrable (fun a ↦ ℓ' (s, a) - ℓθ (s, a)) (π' s) :=
        Integrable.of_bound ((ℓ'.measurable.sub ℓθ.measurable).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable (2 * ‖h‖)
          (.of_forall fun a ↦ by simpa only [Real.norm_eq_abs] using hsub_le a)
      exact (mul_le_mul_of_nonneg_left (abs_integral_le_of_prob hint_sub hsub_le)
        (abs_nonneg τ)).trans_eq (by ring)
    exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  let δ_map : BoundedBorelMap S ℝ := BoundedBorelMap.ofFunction δ_fn
    (ΔV.measurable.sub ((MeasureTheory.StronglyMeasurable.integral_kernel
      ΔV.measurable.stronglyMeasurable (κ := policyTransition P π')).measurable.const_mul γ))
    ⟨(M + 2 * |τ|) * ‖h‖, by positivity, fun s ↦ by simpa only [Real.norm_eq_abs] using hδ_bdd s⟩
  have hδ_app : ∀ s, δ_map s = δ_fn s := fun s ↦ BoundedBorelMap.ofFunction_apply _ _ _ s
  have hΔV_norm : ‖ΔV‖ ≤ (1 - γ)⁻¹ * (M + 2 * |τ|) * ‖h‖ := by
    refine (BoundedBorelMap.norm_le (by positivity)).mpr fun s ↦ ?_
    have := isMarkovKernel_occupancyKernel P hγ₀ hγ₁ π'
    rw [Real.norm_eq_abs, integral_occupancyKernel_bellman_eq P hγ₀ hγ₁ π' s ΔV δ_map
      fun s₁ ↦ by rw [hδ_app s₁]; dsimp only [δ_fn]; ring, abs_mul, abs_of_nonneg hinv_nn,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_of_prob (δ_map.integrable _) fun s₁ ↦ by
      rw [hδ_app s₁]; exact hδ_bdd s₁) hinv_nn
  let r_fn : S → ℝ := fun s ↦ ΔV s - γ * ∫ s', ΔV s' ∂(policyTransition P πθ s)
  let L_vec : S → EuclideanSpace ℝ (Fin p) := fun s ↦
    ∫ a, (Qθ (s, a) + τ * ℓθ (s, a)) • centeredFeature g πθ s a ∂(πθ s)
  have hr_taylor : ∀ s, |r_fn s - ⟪L_vec s, h⟫_ℝ| ≤ C₂ * ‖h‖ ^ 2 := by
    intro s
    have hr_eq : r_fn s = δ_fn s +
        γ * (∫ a, (∫ s', ΔV s' ∂P (s, a)) ∂(π' s) - ∫ a, (∫ s', ΔV s' ∂P (s, a)) ∂(πθ s)) := by
      dsimp only [r_fn, δ_fn]
      rw [integral_policyTransition P π' s (ΔV.integrable _),
        integral_policyTransition P πθ s (ΔV.integrable _)]; ring
    rw [hr_eq, hδ_eq s]
    have hA : |(∫ a, (Qθ (s, a) + τ * ℓθ (s, a)) ∂(π' s) -
        ∫ a, (Qθ (s, a) + τ * ℓθ (s, a)) ∂(πθ s)) - ⟪L_vec s, h⟫_ℝ| ≤ 4 * M * ‖h‖ ^ 2 :=
      abs_integral_piTheta_taylor_le μ g hg hg_bdd θ h s
        ((Qθ.measurable.comp (measurable_const.prodMk measurable_id)).add
          ((ℓθ.measurable.comp (measurable_const.prodMk measurable_id)).const_mul τ)) hM (hQ_bdd s)
    have hB : |γ * (∫ a, (∫ s', ΔV s' ∂P (s, a)) ∂(π' s) -
        ∫ a, (∫ s', ΔV s' ∂P (s, a)) ∂(πθ s))| ≤
        γ * (1 - γ)⁻¹ * (M + 2 * |τ|) * ‖h‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg hγ₀]
      have hv := norm_integral_sub_integral_le_tvDist (π' s) (πθ s)
        (φ := fun a ↦ ∫ s', ΔV s' ∂P (s, a))
        ((MeasureTheory.StronglyMeasurable.integral_kernel
          ΔV.measurable.stronglyMeasurable (κ := P)).measurable.comp
          ((measurable_const (a := s)).prodMk measurable_id)).aestronglyMeasurable
        (C := ‖ΔV‖) (fun a ↦ by
          rw [Real.norm_eq_abs]
          exact abs_integral_le_of_prob (ΔV.integrable (P (s, a)))
            fun s' ↦ ΔV.norm_coe_le_norm s')
      rw [Real.norm_eq_abs] at hv
      exact (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul hΔV_norm (htv_s s) tvDist_nonneg
        (by positivity))) hγ₀).trans_eq (by ring)
    have hC : |τ * ∫ a, (ℓ' (s, a) - ℓθ (s, a)) ∂(π' s)| ≤ 4 * |τ| * ‖h‖ ^ 2 := by
      rw [abs_mul]
      have hcf_meas := measurable_centeredFeature_at g hg πθ s
      have hin_meas : Measurable (fun a ↦ ⟪centeredFeature g πθ s a, h⟫_ℝ) :=
        (continuous_id.inner continuous_const).measurable.comp hcf_meas
      have hin_bdd : ∀ a, ‖⟪centeredFeature g πθ s a, h⟫_ℝ‖ ≤ 2 * ‖h‖ := fun a ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (norm_gradLogPiTheta_le μ g hg hg_bdd θ s a) (norm_nonneg h))
      have hint_sub : Integrable (fun a ↦ ℓ' (s, a) - ℓθ (s, a)) (π' s) :=
        Integrable.of_bound ((ℓ'.measurable.sub ℓθ.measurable).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable (2 * ‖h‖)
          (.of_forall fun a ↦ by
            simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
              abs_logPiThetaDensity_sub_le μ g hg hg_bdd (θ + h) θ s a)
      have hint_in' : Integrable (fun a ↦ ⟪centeredFeature g πθ s a, h⟫_ℝ) (π' s) :=
        Integrable.of_bound hin_meas.aestronglyMeasurable (2 * ‖h‖) (.of_forall hin_bdd)
      have hint_in0 : ∫ a, ⟪centeredFeature g πθ s a, h⟫_ℝ ∂(πθ s) = 0 := by
        have hint_cf : Integrable (fun a ↦ centeredFeature g πθ s a) (πθ s) :=
          Integrable.of_bound hcf_meas.aestronglyMeasurable 2
            (.of_forall fun a ↦ norm_gradLogPiTheta_le μ g hg hg_bdd θ s a)
        rw [← inner_integral_left_eq hint_cf h, integral_centeredFeature g hg hg_bdd πθ s,
          inner_zero_left]
      have hC1 : |∫ a, (ℓ' (s, a) - ℓθ (s, a) - ⟪centeredFeature g πθ s a, h⟫_ℝ) ∂(π' s)| ≤
          2 * ‖h‖ ^ 2 := abs_integral_le_of_prob (hint_sub.sub hint_in') fun a ↦
        abs_logPiThetaDensity_taylor_le μ g hg hg_bdd θ h s a
      have hC2 : |(∫ a, ⟪centeredFeature g πθ s a, h⟫_ℝ ∂(π' s)) -
          (∫ a, ⟪centeredFeature g πθ s a, h⟫_ℝ ∂(πθ s))| ≤ 2 * ‖h‖ ^ 2 := by
        have hv := norm_integral_sub_integral_le_tvDist (π' s) (πθ s) hin_meas.aestronglyMeasurable
          hin_bdd
        rw [Real.norm_eq_abs] at hv
        exact (hv.trans (mul_le_mul_of_nonneg_left (htv_s s) (by positivity))).trans_eq (by ring)
      rw [show ∫ a, (ℓ' (s, a) - ℓθ (s, a)) ∂(π' s) =
        (∫ a, (ℓ' (s, a) - ℓθ (s, a) - ⟪centeredFeature g πθ s a, h⟫_ℝ) ∂(π' s)) +
        ((∫ a, ⟪centeredFeature g πθ s a, h⟫_ℝ ∂(π' s)) -
          (∫ a, ⟪centeredFeature g πθ s a, h⟫_ℝ ∂(πθ s))) by
            rw [hint_in0, sub_zero, integral_sub hint_sub hint_in']; ring]
      exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hC1 hC2))
        (abs_nonneg τ)).trans_eq (by ring)
    rw [show (∫ a, (Qθ (s, a) + τ * ℓθ (s, a)) ∂(π' s) -
          ∫ a, (Qθ (s, a) + τ * ℓθ (s, a)) ∂(πθ s)) +
        τ * ∫ a, (ℓ' (s, a) - ℓθ (s, a)) ∂(π' s) +
        γ * (∫ a, (∫ s', ΔV s' ∂P (s, a)) ∂(π' s) -
          ∫ a, (∫ s', ΔV s' ∂P (s, a)) ∂(πθ s)) - ⟪L_vec s, h⟫_ℝ =
      ((∫ a, (Qθ (s, a) + τ * ℓθ (s, a)) ∂(π' s) -
          ∫ a, (Qθ (s, a) + τ * ℓθ (s, a)) ∂(πθ s)) - ⟪L_vec s, h⟫_ℝ) +
        γ * (∫ a, (∫ s', ΔV s' ∂P (s, a)) ∂(π' s) -
          ∫ a, (∫ s', ΔV s' ∂P (s, a)) ∂(πθ s)) +
        τ * ∫ a, (ℓ' (s, a) - ℓθ (s, a)) ∂(π' s) by ring]
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hA hB))
      hC)).trans_eq (by dsimp only [C₂]; ring)
  let r_map : BoundedBorelMap S ℝ := BoundedBorelMap.ofFunction r_fn
    (ΔV.measurable.sub ((MeasureTheory.StronglyMeasurable.integral_kernel
      ΔV.measurable.stronglyMeasurable (κ := policyTransition P πθ)).measurable.const_mul γ))
    ⟨C₂ * ‖h‖ ^ 2 + M * ‖h‖, by positivity, fun s ↦ by
      rw [Real.norm_eq_abs]
      have hL_in : |⟪L_vec s, h⟫_ℝ| ≤ M * ‖h‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (norm_innerObjGrad_le P c γ τ hγ₀ hγ₁ μ g hg hg_bdd θ hM hQ_bdd s) (norm_nonneg h))
      calc |r_fn s| = |(r_fn s - ⟪L_vec s, h⟫_ℝ) + ⟪L_vec s, h⟫_ℝ| := by ring_nf
        _ ≤ C₂ * ‖h‖ ^ 2 + M * ‖h‖ := (abs_add_le _ _).trans (add_le_add (hr_taylor s) hL_in)⟩
  have hr_app : ∀ s, r_map s = r_fn s := fun s ↦ BoundedBorelMap.ofFunction_apply _ _ _ s
  have := isMarkovKernel_occupancyKernel P hγ₀ hγ₁ πθ
  have hint_L : Integrable L_vec (occupancyKernel P γ πθ s₀) :=
    Integrable.of_bound
      (measurable_innerObjGrad P c γ τ hγ₀ hγ₁ μ g hg hg_bdd θ).aestronglyMeasurable M
      (.of_forall fun s ↦ norm_innerObjGrad_le P c γ τ hγ₀ hγ₁ μ g hg hg_bdd θ hM hQ_bdd s)
  change |ΔV s₀ - ⟪(1 - γ)⁻¹ • ∫ s, L_vec s ∂(occupancyKernel P γ πθ s₀), h⟫_ℝ| ≤ _
  rw [integral_occupancyKernel_bellman_eq P hγ₀ hγ₁ πθ s₀ ΔV r_map
      fun s₁ ↦ by rw [hr_app s₁]; dsimp only [r_fn]; ring,
    inner_smul_left, RCLike.conj_to_real, inner_integral_left_eq hint_L h, ← mul_sub,
    ← integral_sub (r_map.integrable _) (integrable_inner_left hint_L h),
    abs_mul, abs_of_nonneg hinv_nn, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_of_prob
    ((r_map.integrable _).sub (integrable_inner_left hint_L h)) fun s ↦ by
      dsimp only [Pi.sub_apply]; rw [hr_app s]; exact hr_taylor s) hinv_nn

private lemma hasGradientAt_of_quad_remainder {F : EuclideanSpace ℝ (Fin p) → ℝ}
    {v θ : EuclideanSpace ℝ (Fin p)} {C : ℝ}
    (hrem : ∀ h, |F (θ + h) - F θ - ⟪v, h⟫_ℝ| ≤ C * ‖h‖ ^ 2) :
    HasGradientAt F v θ := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hC1 : 0 < max C 0 + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin p)) (div_pos hε hC1)] with h hh
  have hh_lt : ‖h‖ < ε / (max C 0 + 1) := by simpa [Metric.mem_ball, dist_eq_norm] using hh
  rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs]
  calc |F (θ + h) - F θ - ⟪v, h⟫_ℝ| ≤ C * ‖h‖ ^ 2 := hrem h
    _ ≤ ((max C 0 + 1) * ‖h‖) * ‖h‖ := by
        nlinarith [le_max_left C 0, sq_nonneg ‖h‖]
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right
        ((mul_lt_mul_of_pos_left hh_lt hC1).trans_eq (mul_div_cancel₀ ε hC1.ne')).le (norm_nonneg h)

/-- Pointwise gradient of `θ ↦ V_τ^{π_θ}(s₀)` for any fixed state `s₀ : S`. -/
theorem hasGradientAt_valueFun (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) (s₀ : S) :
    HasGradientAt
      (fun θ' ↦ valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ') s₀)
      ((1 - γ)⁻¹ • ∫ s, ∫ a,
        (qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a) +
          τ * logPiThetaDensity μ g hg hg_bdd θ (s, a)) •
          centeredFeature g (piTheta μ g hg hg_bdd θ) s a
        ∂(piTheta μ g hg hg_bdd θ s)
        ∂(occupancyKernel P γ (piTheta μ g hg hg_bdd θ) s₀)) θ := by
  obtain ⟨C, hC⟩ := valueFun_sub_quad_remainder P c γ τ hγ₀ hγ₁ μ g hg hg_bdd θ
  exact hasGradientAt_of_quad_remainder (C := C) fun h ↦ hC h s₀

/-- Gradient of the entropy-regularized MDP objective `θ ↦ V_τ^{π_θ}(ρ)`
(`prp:app:mdp:Gradient_of_the_Objective`, `L1052–1057`, `L2522–2664`). -/
theorem hasGradientAt_valueRho (P : Kernel (S × A) S) [IsMarkovKernel P]
    (c : BoundedBorelMap (S × A) ℝ) (γ τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) (θ : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt
      (fun θ' ↦ valueRho P c γ τ hγ₀ hγ₁ μ ρ (featureScore g hg hg_bdd θ'))
      (objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ) θ := by
  obtain ⟨C, hC⟩ := valueFun_sub_quad_remainder P c γ τ hγ₀ hγ₁ μ g hg hg_bdd θ
  let πθ := piTheta μ g hg hg_bdd θ
  let Qθ := qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ)
  let ℓθ := logPiThetaDensity μ g hg hg_bdd θ
  let L_vec : S → EuclideanSpace ℝ (Fin p) := fun s ↦
    ∫ a, (Qθ (s, a) + τ * ℓθ (s, a)) • centeredFeature g πθ s a ∂(πθ s)
  let M : ℝ := ‖Qθ‖ + |τ| * ‖ℓθ‖
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have hL_meas : Measurable L_vec := measurable_innerObjGrad P c γ τ hγ₀ hγ₁ μ g hg hg_bdd θ
  have hL_bdd : ∀ s, ‖L_vec s‖ ≤ M := norm_innerObjGrad_le P c γ τ hγ₀ hγ₁ μ g hg hg_bdd θ hM
    fun s a ↦ by
      calc |Qθ (s, a) + τ * ℓθ (s, a)| ≤ |Qθ (s, a)| + |τ| * |ℓθ (s, a)| := by
            simpa [abs_mul] using abs_add_le (Qθ (s, a)) (τ * ℓθ (s, a))
        _ ≤ ‖Qθ‖ + |τ| * ‖ℓθ‖ := add_le_add (Qθ.norm_coe_le_norm (s, a))
            (mul_le_mul_of_nonneg_left (ℓθ.norm_coe_le_norm (s, a)) (abs_nonneg _))
  have := isMarkovKernel_occupancyKernel P hγ₀ hγ₁ πθ
  have := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ πθ
  have hgrad_bind : objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ =
      ∫ s₀, ((1 - γ)⁻¹ • ∫ s, L_vec s ∂(occupancyKernel P γ πθ s₀)) ∂ρ := by
    rw [objGrad_def, integral_occupancyMeasure P hγ₀ hγ₁ ρ πθ
      (Integrable.of_bound hL_meas.aestronglyMeasurable M (.of_forall hL_bdd)), integral_smul]
  have hint_grad : Integrable
      (fun s₀ ↦ (1 - γ)⁻¹ • ∫ s, L_vec s ∂(occupancyKernel P γ πθ s₀)) ρ :=
    Integrable.of_bound ((MeasureTheory.StronglyMeasurable.integral_kernel
      hL_meas.stronglyMeasurable).aestronglyMeasurable.const_smul (1 - γ)⁻¹) ((1 - γ)⁻¹ * M)
      (.of_forall fun s₀ ↦ by
        have hinv_nn : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le)
        rw [norm_smul, Real.norm_of_nonneg hinv_nn]
        exact mul_le_mul_of_nonneg_left (norm_integral_le_of_prob
          (Integrable.of_bound hL_meas.aestronglyMeasurable M (.of_forall hL_bdd)) hL_bdd) hinv_nn)
  refine hasGradientAt_of_quad_remainder (C := C) fun h ↦ ?_
  have hV1 := (valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd (θ + h))).integrable ρ
  have hV0 := (valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ)).integrable ρ
  have hVdiff : Integrable (fun s₀ ↦
      valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd (θ + h)) s₀ -
      valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) s₀) ρ := hV1.sub hV0
  rw [valueRho_def, valueRho_def, hgrad_bind, inner_integral_left_eq hint_grad h,
    ← integral_sub hV1 hV0, ← integral_sub hVdiff (integrable_inner_left hint_grad h)]
  exact abs_integral_le_of_prob (hVdiff.sub (integrable_inner_left hint_grad h)) fun s₀ ↦ hC h s₀

private lemma abs_qValue_add_tau_log_le_of_paramBall (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ R : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ)
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) {θ : EuclideanSpace ℝ (Fin p)}
    (hθ : θ ∈ paramBall μ g hg hg_bdd R) (s : S) (a : A) :
    |qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a) +
      τ * logPiThetaDensity μ g hg hg_bdd θ (s, a)| ≤ (1 + γ * τ * R) / (1 - γ) + τ * R := by
  have hlog_norm : ‖logSoftmaxDensity μ (featureScore g hg hg_bdd θ)‖ ≤ R := by
    simpa [logPiThetaDensity_def] using (mem_paramBall_iff μ g hg hg_bdd R θ).mp hθ
  have hQ : |qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a)| ≤
      (1 + γ * τ * R) / (1 - γ) := by
    have hinv_nn : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le)
    calc _ ≤ (1 - γ)⁻¹ * (1 + γ * τ * ‖logSoftmaxDensity μ (featureScore g hg hg_bdd θ)‖) :=
          abs_qValueFun_le P hc hγ₀ hγ₁ hτ μ (featureScore g hg hg_bdd θ) s a
      _ ≤ (1 - γ)⁻¹ * (1 + γ * τ * R) := by gcongr
      _ = (1 + γ * τ * R) / (1 - γ) := by rw [div_eq_inv_mul]
  calc _ ≤ |qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a)| +
          τ * |logPiThetaDensity μ g hg hg_bdd θ (s, a)| := by
        simpa [abs_mul, abs_of_nonneg hτ] using
          abs_add_le (qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a))
            (τ * logPiThetaDensity μ g hg hg_bdd θ (s, a))
    _ ≤ (1 + γ * τ * R) / (1 - γ) + τ * R := add_le_add hQ (mul_le_mul_of_nonneg_left
        ((BoundedBorelMap.norm_coe_le_norm _ (s, a)).trans
          ((mem_paramBall_iff μ g hg hg_bdd R θ).mp hθ)) hτ)

/-- Uniform norm bound on `objGrad` over `paramBall μ g hg hg_bdd R`. -/
theorem norm_objGrad_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ R : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) {θ : EuclideanSpace ℝ (Fin p)}
    (hθ : θ ∈ paramBall μ g hg hg_bdd R) :
    ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ‖ ≤
      (1 - γ)⁻¹ * ((1 + γ * τ * R) / (1 - γ) + τ * R) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans ((mem_paramBall_iff μ g hg hg_bdd R θ).mp hθ)
  let M_R : ℝ := (1 + γ * τ * R) / (1 - γ) + τ * R
  have hMR : 0 ≤ M_R := add_nonneg (div_nonneg (by positivity) (sub_pos.mpr hγ₁).le) (by positivity)
  have hinv_nn : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hγ₁.le)
  have := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ (piTheta μ g hg hg_bdd θ)
  have hinner_bdd := norm_innerObjGrad_le P c γ τ hγ₀ hγ₁ μ g hg hg_bdd θ hMR
    (abs_qValue_add_tau_log_le_of_paramBall P hc hγ₀ hγ₁ hτ μ g hg hg_bdd hθ)
  rw [objGrad_def, norm_smul, Real.norm_of_nonneg hinv_nn]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_prob (Integrable.of_bound
    (measurable_innerObjGrad P c γ τ hγ₀ hγ₁ μ g hg hg_bdd θ).aestronglyMeasurable M_R
    (.of_forall hinner_bdd)) hinner_bdd) hinv_nn

private lemma abs_valueFun_sub_le_on_paramBall (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ R : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ)
    (μ : Measure A) [IsProbabilityMeasure μ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) {θ θ' : EuclideanSpace ℝ (Fin p)}
    (hθ : θ ∈ paramBall μ g hg hg_bdd R) (hθ' : θ' ∈ paramBall μ g hg hg_bdd R) (s' : S) :
    |valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) s' -
      valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ') s'| ≤
      2 * (1 - γ)⁻¹ * ((1 + γ * τ * R) / (1 - γ) + τ * R) * ‖θ - θ'‖ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans ((mem_paramBall_iff μ g hg hg_bdd R θ).mp hθ)
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
  let M_R : ℝ := (1 + γ * τ * R) / (1 - γ) + τ * R
  let φ : ℝ → ℝ := fun ε ↦
    valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd ((1 - ε) • θ' + ε • θ)) s'
  have hpath : ∀ ε : ℝ, HasDerivAt (fun r : ℝ ↦ (1 - r) • θ' + r • θ) (θ - θ') ε := fun ε ↦ by
    have h1 := ((hasDerivAt_const ε (1 : ℝ)).sub (hasDerivAt_id' ε)).smul_const θ'
    have h2 := (hasDerivAt_id' ε).smul_const θ
    convert h1.add h2 using 1; simp only [zero_sub, neg_smul, one_smul]; abel
  let gradAt : ℝ → EuclideanSpace ℝ (Fin p) := fun ε ↦
    (1 - γ)⁻¹ • ∫ s, ∫ a,
      (qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd ((1 - ε) • θ' + ε • θ)) (s, a) +
        τ * logPiThetaDensity μ g hg hg_bdd ((1 - ε) • θ' + ε • θ) (s, a)) •
        centeredFeature g (piTheta μ g hg hg_bdd ((1 - ε) • θ' + ε • θ)) s a
      ∂(piTheta μ g hg hg_bdd ((1 - ε) • θ' + ε • θ) s)
      ∂(occupancyKernel P γ (piTheta μ g hg hg_bdd ((1 - ε) • θ' + ε • θ)) s')
  have hderiv : ∀ ε ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ ⟪gradAt ε, θ - θ'⟫_ℝ (Icc 0 1) ε := by
    intro ε _
    have hc := (hasGradientAt_valueFun P c γ τ hγ₀ hγ₁ μ g hg hg_bdd
      ((1 - ε) • θ' + ε • θ) s').hasFDerivAt.comp_hasDerivAt ε (hpath ε)
    rw [InnerProductSpace.toDual_apply_apply] at hc; exact hc.hasDerivWithinAt
  have hb : ∀ ε ∈ Ico (0 : ℝ) 1, ‖⟪gradAt ε, θ - θ'⟫_ℝ‖ ≤ 2 * (1 - γ)⁻¹ * M_R * ‖θ - θ'‖ := by
    intro ε hε
    set θe := (1 - ε) • θ' + ε • θ
    have hθe : θe ∈ paramBall μ g hg hg_bdd (2 * R) :=
      (mem_paramBall_iff μ g hg hg_bdd (2 * R) θe).mpr
        (norm_logPiThetaDensity_segment_le μ g hg hg_bdd hθ' hθ hε.1 hε.2.le)
    have hM2 : (1 + γ * τ * (2 * R)) / (1 - γ) + τ * (2 * R) ≤ 2 * M_R := by
      dsimp only [M_R]
      have hsub : 2 * ((1 + γ * τ * R) / (1 - γ) + τ * R) -
          ((1 + γ * τ * (2 * R)) / (1 - γ) + τ * (2 * R)) = 1 / (1 - γ) := by
        field_simp [h1g.ne']; ring
      linarith [div_pos one_pos h1g]
    have hM2_nn : 0 ≤ (1 + γ * τ * (2 * R)) / (1 - γ) + τ * (2 * R) :=
      add_nonneg (div_nonneg (by positivity) h1g.le) (by positivity)
    have hinv_nn : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr h1g.le
    have := isMarkovKernel_occupancyKernel P hγ₀ hγ₁ (piTheta μ g hg hg_bdd θe)
    have hinner_bdd := norm_innerObjGrad_le P c γ τ hγ₀ hγ₁ μ g hg hg_bdd θe hM2_nn
      (abs_qValue_add_tau_log_le_of_paramBall P hc hγ₀ hγ₁ hτ μ g hg hg_bdd hθe)
    have hgrad_le : ‖gradAt ε‖ ≤ 2 * (1 - γ)⁻¹ * M_R := by
      dsimp only [gradAt]
      change ‖(1 - γ)⁻¹ • ∫ s, _ ∂(occupancyKernel P γ (piTheta μ g hg hg_bdd θe) s')‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg hinv_nn]
      have hint_norm := norm_integral_le_of_prob
        (m := occupancyKernel P γ (piTheta μ g hg hg_bdd θe) s')
        (Integrable.of_bound
          (measurable_innerObjGrad P c γ τ hγ₀ hγ₁ μ g hg hg_bdd θe).aestronglyMeasurable
          ((1 + γ * τ * (2 * R)) / (1 - γ) + τ * (2 * R)) (.of_forall hinner_bdd)) hinner_bdd
      exact (mul_le_mul_of_nonneg_left (hint_norm.trans hM2) hinv_nn).trans_eq (by ring)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg _))
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hb
  have h1 : φ 1 = valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) s' := by simp [φ]
  have h0 : φ 0 = valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ') s' := by simp [φ]
  simpa only [h1, h0, Real.norm_eq_abs] using hmvt

/-- Local Lipschitz continuity of `θ ↦ ∇_θ V_τ^{π_θ}(ρ)` on `paramBall μ g hg hg_bdd R`
(`prp:app:mdp:local_lipchitiz_conitinuity_mdp`, `L1059–1067`, `L2666–2710`, repaired to require
both `θ, θ' ∈ paramBall μ g hg hg_bdd R`). -/
theorem norm_objGrad_sub_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    {c : BoundedBorelMap (S × A) ℝ} (hc : ‖c‖ ≤ 1)
    {γ τ R : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 ≤ τ)
    (μ : Measure A) [IsProbabilityMeasure μ] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (g : S × A → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
    (hg_bdd : ∀ s a, ‖g (s, a)‖ ≤ 1) {θ θ' : EuclideanSpace ℝ (Fin p)}
    (hθ : θ ∈ paramBall μ g hg hg_bdd R) (hθ' : θ' ∈ paramBall μ g hg hg_bdd R) :
    ‖objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ -
      objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ'‖ ≤
      ((1 - γ)⁻¹ * (γ * (5 + τ * R) / (1 - γ) + 6) * ((1 + γ * τ * R) / (1 - γ) + τ * R) +
        2 * τ / (1 - γ)) * ‖θ - θ'‖ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans ((mem_paramBall_iff μ g hg hg_bdd R θ).mp hθ)
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hinv_nn : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr h1g.le
  let M_R : ℝ := (1 + γ * τ * R) / (1 - γ) + τ * R
  have hMR : 0 ≤ M_R := add_nonneg (div_nonneg (by positivity) h1g.le) (by positivity)
  let πθ := piTheta μ g hg hg_bdd θ
  let π' := piTheta μ g hg hg_bdd θ'
  let dθ := occupancyMeasure P γ ρ πθ
  let d' := occupancyMeasure P γ ρ π'
  have := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ πθ
  have := isProbabilityMeasure_occupancyMeasure P hγ₀ hγ₁ ρ π'
  let uθ : S → A → ℝ := fun s a ↦
    qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) (s, a) +
      τ * logPiThetaDensity μ g hg hg_bdd θ (s, a)
  let u' : S → A → ℝ := fun s a ↦
    qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ') (s, a) +
      τ * logPiThetaDensity μ g hg hg_bdd θ' (s, a)
  let cfθ : S → A → EuclideanSpace ℝ (Fin p) := fun s a ↦ centeredFeature g πθ s a
  let cf' : S → A → EuclideanSpace ℝ (Fin p) := fun s a ↦ centeredFeature g π' s a
  let F₁ : S → EuclideanSpace ℝ (Fin p) := fun s ↦ ∫ a, uθ s a • cfθ s a ∂(πθ s)
  let F₂ : S → EuclideanSpace ℝ (Fin p) := fun s ↦ ∫ a, u' s a • cfθ s a ∂(πθ s)
  let F₃ : S → EuclideanSpace ℝ (Fin p) := fun s ↦ ∫ a, u' s a • cf' s a ∂(πθ s)
  let F₄ : S → EuclideanSpace ℝ (Fin p) := fun s ↦ ∫ a, u' s a • cf' s a ∂(π' s)
  have huθ_bdd := abs_qValue_add_tau_log_le_of_paramBall P hc hγ₀ hγ₁ hτ μ g hg hg_bdd hθ
  have hu'_bdd := abs_qValue_add_tau_log_le_of_paramBall P hc hγ₀ hγ₁ hτ μ g hg hg_bdd hθ'
  have hu'_meas : Measurable (Function.uncurry u') :=
    (qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ')).measurable.add
      ((logPiThetaDensity μ g hg hg_bdd θ').measurable.const_mul τ)
  have hcfθ_meas := measurable_centeredFeature_piTheta μ g hg hg_bdd θ
  have hcf'_meas := measurable_centeredFeature_piTheta μ g hg hg_bdd θ'
  have hmeas_F : ∀ (w : S × A → EuclideanSpace ℝ (Fin p)), Measurable w →
      Measurable (fun s ↦ ∫ a, w (s, a) ∂(πθ s)) := fun w hw ↦ by
    rw [show (fun s ↦ ∫ a, w (s, a) ∂(πθ s)) =
      fun s ↦ ∫ a, softmaxDensity μ (featureScore g hg hg_bdd θ) s a • w (s, a) ∂μ by
        funext s; change ∫ a, w (s, a) ∂(piTheta μ g hg hg_bdd θ s) = _
        rw [piTheta_def, integral_softmaxPolicy]]
    exact (MeasureTheory.StronglyMeasurable.integral_prod_right
      ((measurable_softmaxDensity μ (featureScore g hg hg_bdd θ)).smul hw).stronglyMeasurable
      ).measurable
  have hint_uθ_cfθ : ∀ s, Integrable (fun a ↦ uθ s a • cfθ s a) (πθ s) := fun s ↦
    Integrable.of_bound (((qValueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ)).measurable.add
      ((logPiThetaDensity μ g hg hg_bdd θ).measurable.const_mul τ) |>.smul hcfθ_meas).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable (2 * M_R) (.of_forall fun a ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (huθ_bdd s a) (norm_gradLogPiTheta_le μ g hg hg_bdd θ s a)
          (norm_nonneg _) hMR).trans_eq (mul_comm _ _))
  have hint_u'_cfθ : ∀ s, Integrable (fun a ↦ u' s a • cfθ s a) (πθ s) := fun s ↦
    Integrable.of_bound ((hu'_meas.smul hcfθ_meas).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable (2 * M_R) (.of_forall fun a ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (hu'_bdd s a) (norm_gradLogPiTheta_le μ g hg hg_bdd θ s a)
          (norm_nonneg _) hMR).trans_eq (mul_comm _ _))
  have hint_u'_cf' : ∀ s, Integrable (fun a ↦ u' s a • cf' s a) (πθ s) := fun s ↦
    Integrable.of_bound ((hu'_meas.smul hcf'_meas).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable (2 * M_R) (.of_forall fun a ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (hu'_bdd s a) (norm_gradLogPiTheta_le μ g hg hg_bdd θ' s a)
          (norm_nonneg _) hMR).trans_eq (mul_comm _ _))
  have hF₁_int : Integrable F₁ dθ := Integrable.of_bound
    (measurable_innerObjGrad P c γ τ hγ₀ hγ₁ μ g hg hg_bdd θ).aestronglyMeasurable M_R
    (.of_forall (norm_innerObjGrad_le P c γ τ hγ₀ hγ₁ μ g hg hg_bdd θ hMR huθ_bdd))
  have hF₂_int : Integrable F₂ dθ := Integrable.of_bound
    (hmeas_F (fun sa ↦ u' sa.1 sa.2 • cfθ sa.1 sa.2) (hu'_meas.smul hcfθ_meas)
      ).aestronglyMeasurable (2 * M_R) (.of_forall fun s ↦
        norm_integral_le_of_prob (hint_u'_cfθ s) fun a ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul (hu'_bdd s a) (norm_gradLogPiTheta_le μ g hg hg_bdd θ s a)
            (norm_nonneg _) hMR).trans_eq (mul_comm _ _))
  have hF₃_int : Integrable F₃ dθ := Integrable.of_bound
    (hmeas_F (fun sa ↦ u' sa.1 sa.2 • cf' sa.1 sa.2) (hu'_meas.smul hcf'_meas)
      ).aestronglyMeasurable (2 * M_R) (.of_forall fun s ↦
        norm_integral_le_of_prob (hint_u'_cf' s) fun a ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul (hu'_bdd s a) (norm_gradLogPiTheta_le μ g hg hg_bdd θ' s a)
            (norm_nonneg _) hMR).trans_eq (mul_comm _ _))
  have hF₄_bdd : ∀ s, ‖F₄ s‖ ≤ M_R :=
    norm_innerObjGrad_le P c γ τ hγ₀ hγ₁ μ g hg hg_bdd θ' hMR hu'_bdd
  have hF₄_int_dθ : Integrable F₄ dθ := Integrable.of_bound
    (measurable_innerObjGrad P c γ τ hγ₀ hγ₁ μ g hg hg_bdd θ').aestronglyMeasurable M_R
    (.of_forall hF₄_bdd)
  have hT1 : ‖∫ s, F₁ s ∂dθ - ∫ s, F₂ s ∂dθ‖ ≤ (2 * γ * (1 - γ)⁻¹ * M_R + τ) * ‖θ - θ'‖ := by
    rw [← integral_sub hF₁_int hF₂_int]
    refine norm_integral_le_of_prob (hF₁_int.sub hF₂_int) fun s ↦ ?_
    have hdiff_u : ∀ a, uθ s a - u' s a =
        (γ * ∫ s', (valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) s' -
          valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ') s') ∂P (s, a) +
          τ * ⟪θ - θ', g (s, a)⟫_ℝ) +
        τ * (Real.log (softmaxPartition μ (featureScore g hg hg_bdd θ') s) -
          Real.log (softmaxPartition μ (featureScore g hg hg_bdd θ) s)) := fun a ↦ by
      dsimp only [uθ, u']
      rw [qValueFun_apply, qValueFun_apply, logPiThetaDensity_apply, logPiThetaDensity_apply,
        inner_sub_left, integral_sub ((valueFun P c γ τ hγ₀ hγ₁ μ _).integrable _)
          ((valueFun P c γ τ hγ₀ hγ₁ μ _).integrable _)]; ring
    let cZ : ℝ := τ * (Real.log (softmaxPartition μ (featureScore g hg hg_bdd θ') s) -
      Real.log (softmaxPartition μ (featureScore g hg hg_bdd θ) s))
    have hint_cfθ : Integrable (fun a ↦ cfθ s a) (πθ s) :=
      Integrable.of_bound (measurable_centeredFeature_at g hg πθ s).aestronglyMeasurable 2
        (.of_forall fun a ↦ norm_gradLogPiTheta_le μ g hg hg_bdd θ s a)
    have hint_diff : Integrable (fun a ↦ (uθ s a - u' s a) • cfθ s a) (πθ s) :=
      ((hint_uθ_cfθ s).sub (hint_u'_cfθ s)).congr (.of_forall fun a ↦ (sub_smul _ _ _).symm)
    have hint_cZ : Integrable (fun a ↦ cZ • cfθ s a) (πθ s) := hint_cfθ.smul cZ
    have hF12_eq : F₁ s - F₂ s =
        ∫ a, (γ * ∫ s', (valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) s' -
            valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ') s') ∂P (s, a) +
          τ * ⟪θ - θ', g (s, a)⟫_ℝ) • cfθ s a ∂(πθ s) := by
      have hZ0 : ∫ a, cZ • cfθ s a ∂(πθ s) = 0 := by
        rw [integral_smul, integral_centeredFeature g hg hg_bdd πθ s, smul_zero]
      have h1 : F₁ s - F₂ s = ∫ a, (uθ s a - u' s a) • cfθ s a ∂(πθ s) := by
        rw [← integral_sub (hint_uθ_cfθ s) (hint_u'_cfθ s)]
        exact integral_congr_ae (.of_forall fun a ↦ (sub_smul _ _ _).symm)
      rw [h1, ← sub_zero (∫ a, (uθ s a - u' s a) • cfθ s a ∂(πθ s)), ← hZ0,
        ← integral_sub hint_diff hint_cZ]
      exact integral_congr_ae (.of_forall fun a ↦ by
        dsimp only; rw [← sub_smul, hdiff_u a, add_sub_cancel_right])
    have hint_lhs : Integrable (fun a ↦
        (γ * ∫ s', (valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) s' -
            valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ') s') ∂P (s, a) +
          τ * ⟪θ - θ', g (s, a)⟫_ℝ) • cfθ s a) (πθ s) :=
      (hint_diff.sub hint_cZ).congr (.of_forall fun a ↦ by
        change (uθ s a - u' s a) • cfθ s a - cZ • cfθ s a = _
        rw [← sub_smul, hdiff_u a, add_sub_cancel_right])
    dsimp only [Pi.sub_apply]
    rw [hF12_eq]
    calc ‖∫ a, _ ∂(πθ s)‖ ≤ ∫ a, ‖_ • cfθ s a‖ ∂(πθ s) := norm_integral_le_integral_norm _
      _ ≤ ∫ a, ((2 * γ * (1 - γ)⁻¹ * M_R + τ) * ‖θ - θ'‖) * ‖cfθ s a‖ ∂(πθ s) := by
          refine integral_mono hint_lhs.norm (hint_cfθ.norm.const_mul _) fun a ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hV_int := abs_integral_le_of_prob (m := P (s, a))
            (((valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ)).integrable
                (P (s, a))).sub
              ((valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ')).integrable
                (P (s, a))))
            (abs_valueFun_sub_le_on_paramBall P hc hγ₀ hγ₁ hτ μ g hg hg_bdd hθ hθ')
          dsimp only [Pi.sub_apply] at hV_int
          have hin_g : |⟪θ - θ', g (s, a)⟫_ℝ| ≤ ‖θ - θ'‖ :=
            (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hg_bdd s a))
          calc _ ≤ γ * |_| + τ * |⟪θ - θ', g (s, a)⟫_ℝ| := by
                simpa [abs_mul, abs_of_nonneg hγ₀, abs_of_nonneg hτ] using
                  abs_add_le (γ * ∫ s', (valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ) s'
                    - valueFun P c γ τ hγ₀ hγ₁ μ (featureScore g hg hg_bdd θ') s') ∂P (s, a))
                    (τ * ⟪θ - θ', g (s, a)⟫_ℝ)
            _ ≤ γ * (2 * (1 - γ)⁻¹ * M_R * ‖θ - θ'‖) + τ * ‖θ - θ'‖ :=
                add_le_add (mul_le_mul_of_nonneg_left hV_int hγ₀)
                  (mul_le_mul_of_nonneg_left hin_g hτ)
            _ = (2 * γ * (1 - γ)⁻¹ * M_R + τ) * ‖θ - θ'‖ := by ring
      _ = ((2 * γ * (1 - γ)⁻¹ * M_R + τ) * ‖θ - θ'‖) * ∫ a, ‖cfθ s a‖ ∂(πθ s) :=
          integral_const_mul _ _
      _ ≤ ((2 * γ * (1 - γ)⁻¹ * M_R + τ) * ‖θ - θ'‖) * 1 := mul_le_mul_of_nonneg_left
          (integral_norm_centeredFeature_le_one g hg hg_bdd πθ s) (by positivity)
      _ = (2 * γ * (1 - γ)⁻¹ * M_R + τ) * ‖θ - θ'‖ := mul_one _
  have hT2 : ‖∫ s, F₂ s ∂dθ - ∫ s, F₃ s ∂dθ‖ ≤ 2 * M_R * ‖θ - θ'‖ := by
    rw [← integral_sub hF₂_int hF₃_int]
    refine norm_integral_le_of_prob (hF₂_int.sub hF₃_int) fun s ↦ ?_
    dsimp only [Pi.sub_apply]
    rw [show F₂ s - F₃ s = ∫ a, u' s a • (cfθ s a - cf' s a) ∂(πθ s) by
      rw [← integral_sub (hint_u'_cfθ s) (hint_u'_cf' s)]
      exact integral_congr_ae (.of_forall fun a ↦ (smul_sub _ _ _).symm)]
    refine norm_integral_le_of_prob (((hint_u'_cfθ s).sub (hint_u'_cf' s)).congr
      (.of_forall fun a ↦ (smul_sub _ _ _).symm)) fun a ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hu'_bdd s a) (norm_gradLogPiTheta_sub_le μ g hg hg_bdd θ θ' s a)
      (norm_nonneg _) hMR).trans_eq (by ring)
  have hT3 : ‖∫ s, F₃ s ∂dθ - ∫ s, F₄ s ∂dθ‖ ≤ 2 * M_R * ‖θ - θ'‖ := by
    rw [← integral_sub hF₃_int hF₄_int_dθ]
    refine norm_integral_le_of_prob (hF₃_int.sub hF₄_int_dθ) fun s ↦ ?_
    dsimp only [Pi.sub_apply]
    have hmeas_s : Measurable (fun a ↦ u' s a • cf' s a) :=
      (hu'_meas.smul hcf'_meas).comp (measurable_const.prodMk measurable_id)
    exact (norm_integral_sub_integral_le_tvDist (πθ s) (π' s) hmeas_s.aestronglyMeasurable
      (C := 2 * M_R) fun a ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (hu'_bdd s a) (norm_gradLogPiTheta_le μ g hg hg_bdd θ' s a)
          (norm_nonneg _) hMR).trans_eq (mul_comm _ _)).trans
      (mul_le_mul_of_nonneg_left (tvDist_piTheta_le μ g hg hg_bdd θ θ' s) (by positivity))
  have hT4 : ‖∫ s, F₄ s ∂dθ - ∫ s, F₄ s ∂d'‖ ≤ γ * (1 - γ)⁻¹ * M_R * ‖θ - θ'‖ :=
    ((norm_integral_sub_integral_le_tvDist dθ d'
      (measurable_innerObjGrad P c γ τ hγ₀ hγ₁ μ g hg hg_bdd θ').aestronglyMeasurable
      hF₄_bdd).trans (mul_le_mul_of_nonneg_left
        (tvDist_occupancyMeasure_piTheta_le P hγ₀ hγ₁ μ ρ g hg hg_bdd θ θ') hMR)).trans_eq
      (by ring)
  have hdecomp : objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ -
      objGrad P c γ τ hγ₀ hγ₁ μ ρ g hg hg_bdd θ' =
      (1 - γ)⁻¹ • ((∫ s, F₁ s ∂dθ - ∫ s, F₂ s ∂dθ) + (∫ s, F₂ s ∂dθ - ∫ s, F₃ s ∂dθ) +
        (∫ s, F₃ s ∂dθ - ∫ s, F₄ s ∂dθ) + (∫ s, F₄ s ∂dθ - ∫ s, F₄ s ∂d')) := by
    rw [objGrad_def, objGrad_def, ← smul_sub]
    congr 1; change ∫ s, F₁ s ∂dθ - ∫ s, F₄ s ∂d' = _; abel
  rw [hdecomp, norm_smul, Real.norm_of_nonneg hinv_nn]
  have hsum_norm : ‖(∫ s, F₁ s ∂dθ - ∫ s, F₂ s ∂dθ) + (∫ s, F₂ s ∂dθ - ∫ s, F₃ s ∂dθ) +
      (∫ s, F₃ s ∂dθ - ∫ s, F₄ s ∂dθ) + (∫ s, F₄ s ∂dθ - ∫ s, F₄ s ∂d')‖ ≤
      ((3 * γ / (1 - γ) + 4) * M_R + τ) * ‖θ - θ'‖ := by
    calc _ ≤ (‖∫ s, F₁ s ∂dθ - ∫ s, F₂ s ∂dθ‖ + ‖∫ s, F₂ s ∂dθ - ∫ s, F₃ s ∂dθ‖ +
              ‖∫ s, F₃ s ∂dθ - ∫ s, F₄ s ∂dθ‖) + ‖∫ s, F₄ s ∂dθ - ∫ s, F₄ s ∂d'‖ :=
            (norm_add_le _ _).trans (add_le_add
              ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ ((2 * γ * (1 - γ)⁻¹ * M_R + τ) * ‖θ - θ'‖ + 2 * M_R * ‖θ - θ'‖ +
              2 * M_R * ‖θ - θ'‖) + γ * (1 - γ)⁻¹ * M_R * ‖θ - θ'‖ := by gcongr
      _ = ((3 * γ / (1 - γ) + 4) * M_R + τ) * ‖θ - θ'‖ := by rw [div_eq_mul_inv]; ring
  have hcoeff_le : (1 - γ)⁻¹ * ((3 * γ / (1 - γ) + 4) * M_R + τ) ≤
      (1 - γ)⁻¹ * (γ * (5 + τ * R) / (1 - γ) + 6) * M_R + 2 * τ / (1 - γ) := by
    have h1 : 3 * γ / (1 - γ) + 4 ≤ γ * (5 + τ * R) / (1 - γ) + 6 := by
      have hdiv := div_le_div_of_nonneg_right
        (show 3 * γ ≤ γ * (5 + τ * R) by nlinarith [mul_nonneg hτ hR]) h1g.le
      linarith
    have h2 : (1 - γ)⁻¹ * τ ≤ 2 * τ / (1 - γ) := by
      rw [div_eq_inv_mul]; nlinarith [mul_nonneg hinv_nn hτ]
    rw [mul_add, mul_assoc (1 - γ)⁻¹ (γ * (5 + τ * R) / (1 - γ) + 6)]
    exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hMR) hinv_nn) h2
  calc (1 - γ)⁻¹ * _ ≤ ((1 - γ)⁻¹ * ((3 * γ / (1 - γ) + 4) * M_R + τ)) * ‖θ - θ'‖ :=
        (mul_le_mul_of_nonneg_left hsum_norm hinv_nn).trans_eq (by ring)
    _ ≤ ((1 - γ)⁻¹ * (γ * (5 + τ * R) / (1 - γ) + 6) * M_R + 2 * τ / (1 - γ)) * ‖θ - θ'‖ :=
        mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)

end ObjectiveGradient

end Papers.arxiv_2605_24939

end
