module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Luhao Xue, Xiaoming Yuan, and
   Hangrui Yue, "Optimization on Affine-Transversal Hilbert Submanifolds: Part I -- Theoretical
   Foundations", arXiv:2607.10861, https://arxiv.org/abs/2607.10861. Original paper copyright
   (c) 2026 Yongcun Song, Luhao Xue, Xiaoming Yuan, and Hangrui Yue, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2607_10861.UniformRadius

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Uniform Directional Retraction Bounds and Objective Regularity

Formalization of Sections 5.4 and 5.5 (`Part_I_Final.tex`) of
Song, Xue, Yuan, and Yue, *Optimization on Affine-Transversal Hilbert Submanifolds: Part I*
(`arXiv:2607.10861`):

1. Uniform first- and second-order directional derivative bounds along `t ↦ R_x^B(t v)` on
   bounded feasible subsets `S ⊆ M^B` (Theorem 5.3).
2. Radially Lipschitz-`C^1` regularity of the lifted objective `J_x^B` on `S` (Definition 5.2,
   Theorem 5.4) and its quantitative second-order quadratic upper bound (Proposition 5.2).
3. Uniform bounds on the Riemannian gradient `grad J^B(x)` and the pullback Hessian
   `Hess J_x^B(0)` in both bilinear-form and operator-norm forms (Theorem 5.5).

## Main declarations

- **Directional retraction bounds (§5.4)**:
  - `Papers.arxiv_2607_10861.contDiffOn_uniformRetract_ray`
  - `Papers.arxiv_2607_10861.uniform_retract_deriv_bounds`
  - `Papers.arxiv_2607_10861.exists_uniform_retract_second_deriv_bound`
- **Radially Lipschitz-`C^1` regularity & quadratic upper bound (§5.5)**:
  - `Papers.arxiv_2607_10861.IsRadiallyLipschitzC1`
  - `Papers.arxiv_2607_10861.isRadiallyLipschitzC1_def`
  - `Papers.arxiv_2607_10861.isRadiallyLipschitzC1_iff`
  - `Papers.arxiv_2607_10861.exists_isRadiallyLipschitzC1`
  - `Papers.arxiv_2607_10861.IsRadiallyLipschitzC1.pullback_sub_le`
  - `Papers.arxiv_2607_10861.uniformPullback_quadratic_upper_of_radiallyLipschitz`
  - `Papers.arxiv_2607_10861.exists_uniformPullback_quadratic_upper`
- **Uniform gradient and Hessian bounds (§5.5)**:
  - `Papers.arxiv_2607_10861.exists_uniform_grad_hess_opNorm_bounds`
  - `Papers.arxiv_2607_10861.exists_uniform_grad_hess_bounds`

## Source correspondence

- Theorem 5.3 (`thm:uniform boundedness of directional second-order retraction`):
  `uniform_retract_deriv_bounds`, `exists_uniform_retract_second_deriv_bound`.
- Definition 5.2 (`def: rad Lipschitz`): `IsRadiallyLipschitzC1`,
  `isRadiallyLipschitzC1_def`, `isRadiallyLipschitzC1_iff`.
- Theorem 5.4 (`thm:radially lipschitz`): `exists_isRadiallyLipschitzC1`.
- Proposition 5.2 (`prop:LC1 second order property`): `IsRadiallyLipschitzC1.pullback_sub_le`,
  `uniformPullback_quadratic_upper_of_radiallyLipschitz`,
  `exists_uniformPullback_quadratic_upper`.
- Theorem 5.5 (`thm:boundedness of DJ and D^2J`):
  `exists_uniform_grad_hess_opNorm_bounds`, `exists_uniform_grad_hess_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10861

open Filter Topology
open scoped InnerProductSpace ContDiff

section UniformRetractionDerivatives

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Along any feasible tangent vector `v` with `‖v‖ ≤ 1`, the directional curve
`s ↦ uniformRetract R P B S x (s • v)` is `C^2` on `Metric.ball 0 (uniformRetractRadius R P B S)`
for every `x ∈ S`. -/
theorem contDiffOn_uniformRetract_ray {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {S : Set E}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R) {x : E} (hx : x ∈ S)
    {v : E} (hv : v ∈ feasibleTangent M B x) (hvnorm : ‖v‖ ≤ 1) :
    ContDiffOn ℝ 2 (fun s : ℝ ↦ uniformRetract R P B S x (s • v))
      (Metric.ball 0 (uniformRetractRadius R P B S)) := by
  obtain ⟨_, _, _, _, hspec⟩ := uniformRetract_spec R P B hSf hSb hCoer hP hR
  have hcd := (hspec x hx).2.1
  let v₀ : feasibleTangent M B x := ⟨v, hv⟩
  have hsmul : ContDiffOn ℝ 2 (fun s : ℝ ↦ s • v₀)
      (Metric.ball 0 (uniformRetractRadius R P B S)) :=
    (contDiff_id.smul contDiff_const).contDiffOn
  refine hcd.comp hsmul fun s hs ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hs ⊢
  change ‖s • v‖ < uniformRetractRadius R P B S
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg s) hvnorm).trans_lt hs

/-- Uniform first- and second-order directional derivative bounds on `t ↦ uniformRetract R P B S x
(t • v)` for `t ∈ Set.Icc 0 (uniformRetractRadius R P B S / 2)` and `v ∈ feasibleTangent M B x`
with `‖v‖ ≤ 1`. -/
theorem uniform_retract_deriv_bounds {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M)
    (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {S : Set E}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R) :
    ∃ β₁ > 0, ∃ β_D > 0, ∀ x ∈ S, ∀ v ∈ feasibleTangent M B x, ‖v‖ ≤ 1 →
      ∀ t ∈ Set.Icc (0 : ℝ) (uniformRetractRadius R P B S / 2),
        ‖deriv (fun s : ℝ ↦ uniformRetract R P B S x (s • v)) t‖ ≤ β₁ ∧
        ‖deriv (fun s : ℝ ↦ uniformRetract R P B S x (s • v)) t - v‖ ≤ β_D * t ∧
        ‖iteratedDeriv 2 (fun s : ℝ ↦ uniformRetract R P B S x (s • v)) t‖ ≤ β_D := by
  obtain ⟨_, _, σ, _, K₁, hK₁, K₂, hK₂, K_P, hKP, K_L, hKL, hεσ, hspec⟩ :=
    uniformRetract_uniform_bounds R P B hSf hSb hCoer hP hR
  obtain ⟨_, _, _, _, hspec_cd⟩ := uniformRetract_spec R P B hSf hSb hCoer hP hR
  let Δ_D := uniformRetractRadius R P B S / 2
  let C_η := 2 * K_L * ‖B.op‖ * K₁
  let C_ξ := 1 + K_P * ‖B.op‖ * C_η
  let C_η'' := 2 * K_L * ‖B.op‖ * K₂ * C_ξ ^ 2
  let β_D := K₁ * K_P * ‖B.op‖ * C_η'' + K₂ * C_ξ ^ 2
  let β₁ := 1 + Δ_D * β_D
  have hΔs : 0 < uniformRetractRadius R P B S :=
    uniformRetractRadius_pos R P B hSf hSb hCoer hP hR
  have hΔD : 0 < Δ_D := half_pos hΔs
  have hCξ_ge : 1 ≤ C_ξ := le_add_of_nonneg_right (by positivity)
  have hβD : 0 < β_D := add_pos_of_nonneg_of_pos (by positivity)
    (mul_pos hK₂ (sq_pos_of_pos (zero_lt_one.trans_le hCξ_ge)))
  have hβ₁ : 0 < β₁ := add_pos_of_pos_of_nonneg zero_lt_one (by positivity)
  refine ⟨β₁, hβ₁, β_D, hβD, fun x hxS v hv hvnorm ↦ ?_⟩
  have hxF := hSf hxS
  have hxM : x ∈ M.carrier := hxF.1
  obtain ⟨hPx, _, _, hDR_bd, hmain, _⟩ := hspec x hxS
  let v₀ : feasibleTangent M B x := ⟨v, hv⟩
  let L : Y →L[ℝ] E := (P.proj x).comp B.op.adjoint
  let η : ℝ → Y := fun s ↦ uniformCorrection R P B S x (s • v)
  let ξ : ℝ → E := fun s ↦ s • v - L (η s)
  let cB : ℝ → E := fun s ↦ uniformRetract R P B S x (s • v)
  have hBall : ∀ s ∈ Metric.ball (0 : ℝ) (uniformRetractRadius R P B S),
      ‖s • v‖ < uniformRetractRadius R P B S := fun s hs ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg s) hvnorm).trans_lt hs
  have hη_cdOn : ContDiffOn ℝ 2 η (Metric.ball 0 (uniformRetractRadius R P B S)) := by
    have hsmul : ContDiffOn ℝ 2 (fun s : ℝ ↦ s • v₀)
        (Metric.ball 0 (uniformRetractRadius R P B S)) :=
      (contDiff_id.smul contDiff_const).contDiffOn
    refine (hspec_cd x hxS).1.comp hsmul fun s hs ↦ ?_
    simpa [Metric.mem_ball, dist_zero_right] using hBall s hs
  have hξ_cdOn : ContDiffOn ℝ 2 ξ (Metric.ball 0 (uniformRetractRadius R P B S)) :=
    (contDiff_id.smul contDiff_const).contDiffOn.sub
      (L.contDiff.contDiffOn.comp hη_cdOn fun _ _ ↦ Set.mem_univ _)
  have hcB_cdOn : ContDiffOn ℝ 2 cB (Metric.ball 0 (uniformRetractRadius R P B S)) :=
    contDiffOn_uniformRetract_ray R P B hSf hSb hCoer hP hR hxS hv hvnorm
  have hL_bound : ∀ y : Y, ‖L y‖ ≤ K_P * ‖B.op‖ * ‖y‖ := fun y ↦ by
    calc ‖P.proj x (B.op.adjoint y)‖
      _ ≤ ‖P.proj x‖ * ‖B.op.adjoint y‖ := (P.proj x).le_opNorm _
      _ ≤ K_P * (‖B.op.adjoint‖ * ‖y‖) := by gcongr; exact B.op.adjoint.le_opNorm y
      _ = K_P * ‖B.op‖ * ‖y‖ := by rw [ContinuousLinearMap.adjoint.norm_map B.op, mul_assoc]
  have hpt : ∀ t ∈ Metric.ball (0 : ℝ) (uniformRetractRadius R P B S),
      ‖iteratedDeriv 2 cB t‖ ≤ β_D ∧ DifferentiableAt ℝ (deriv cB) t := by
    intro t ht
    have hη_cdAt := hη_cdOn.contDiffAt (Metric.isOpen_ball.mem_nhds ht)
    have hξ_cdAt := hξ_cdOn.contDiffAt (Metric.isOpen_ball.mem_nhds ht)
    have hcB_cdAt := hcB_cdOn.contDiffAt (Metric.isOpen_ball.mem_nhds ht)
    have hη_diff := hη_cdAt.differentiableAt (by decide)
    have hξ_diff := hξ_cdAt.differentiableAt (by decide)
    have hcB_diff := hcB_cdAt.differentiableAt (by decide)
    have hη'_diff : DifferentiableAt ℝ (deriv η) t :=
      (hη_cdAt.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
    have hcB'_diff : DifferentiableAt ℝ (deriv cB) t :=
      (hcB_cdAt.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
    have hvt_mem : t • v ∈ feasibleTangent M B x := Submodule.smul_mem _ t hv
    have hm := hmain (t • v) hvt_mem (hBall t ht)
    have hξ_mem : ξ t ∈ M.tangentSpace x :=
      Submodule.sub_mem _ (feasibleTangent_le_tangentSpace M B x hvt_mem) (P.proj_mem x hxM _)
    have hξ_norm : ‖ξ t‖ ≤ σ := hm.2.1.trans hεσ
    have hconst_ev : (fun s ↦ B.op (cB s)) =ᶠ[𝓝 t] fun _ ↦ B.rhs := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
      exact (hmain (s • v) (Submodule.smul_mem _ s hv) (hBall s hs)).2.2.1
    have hξ_deriv : deriv ξ t = v - L (deriv η t) :=
      ((by simpa using (hasDerivAt_id t).smul_const v : HasDerivAt (fun s : ℝ ↦ s • v) v t).sub
        (L.hasFDerivAt.comp_hasDerivAt t hη_diff.hasDerivAt)).deriv
    have hcB_deriv : deriv cB t = fderiv ℝ (R.retract x) (ξ t) (deriv ξ t) :=
      ((R.differentiable hxM (ξ t)).hasFDerivAt.comp_hasDerivAt t hξ_diff.hasDerivAt).deriv
    have hBcB1 : B.op (deriv cB t) = 0 :=
      (B.op.hasFDerivAt.comp_hasDerivAt t hcB_diff.hasDerivAt).unique
        ((hasDerivAt_const t B.rhs).congr_of_eventuallyEq hconst_ev)
    let T := constraintPartialDeriv R P B x (t • v) (η t)
    have hT_inv : T.IsInvertible := hm.2.2.2.2.1
    have hT_norm : ‖T.inverse‖ ≤ 2 * K_L := hm.2.2.2.2.2
    have hT_eq1 : T (deriv η t) = -B.op (fderiv ℝ (R.retract x) (ξ t) v) := by
      have h0 : B.op (fderiv ℝ (R.retract x) (ξ t) (v - L (deriv η t))) = 0 := by
        rw [← hξ_deriv, ← hcB_deriv]; exact hBcB1
      rw [map_sub, map_sub, sub_eq_zero] at h0
      change -B.op (fderiv ℝ (R.retract x) (t • v - L (η t)) (L (deriv η t))) =
        -B.op (fderiv ℝ (R.retract x) (ξ t) v)
      rw [← h0]
    have hη1_eq : deriv η t = -(T.inverse (B.op (fderiv ℝ (R.retract x) (ξ t) v))) := by
      have hi := congrArg T.inverse hT_eq1
      rw [hT_inv.inverse_apply_self, map_neg] at hi
      exact hi
    have hη1_bd : ‖deriv η t‖ ≤ C_η := by
      rw [hη1_eq, norm_neg]
      calc ‖T.inverse (B.op (fderiv ℝ (R.retract x) (ξ t) v))‖
        _ ≤ ‖T.inverse‖ * ‖B.op (fderiv ℝ (R.retract x) (ξ t) v)‖ := T.inverse.le_opNorm _
        _ ≤ (2 * K_L) * (‖B.op‖ * (K₁ * ‖v‖)) := by
            gcongr
            exact (B.op.le_opNorm _).trans (mul_le_mul_of_nonneg_left
              ((hDR_bd (ξ t) hξ_mem hξ_norm).1 v (feasibleTangent_le_tangentSpace M B x hv))
              (norm_nonneg _))
        _ ≤ (2 * K_L) * (‖B.op‖ * (K₁ * 1)) := by gcongr
        _ = C_η := by ring
    have hξ1_mem : deriv ξ t ∈ M.tangentSpace x := by
      rw [hξ_deriv]
      exact Submodule.sub_mem _ (feasibleTangent_le_tangentSpace M B x hv) (P.proj_mem x hxM _)
    have hξ1_bd : ‖deriv ξ t‖ ≤ C_ξ := by
      rw [hξ_deriv]
      calc ‖v - L (deriv η t)‖
        _ ≤ ‖v‖ + ‖L (deriv η t)‖ := norm_sub_le _ _
        _ ≤ 1 + K_P * ‖B.op‖ * C_η := add_le_add hvnorm
            ((hL_bound _).trans (mul_le_mul_of_nonneg_left hη1_bd (by positivity)))
        _ = C_ξ := rfl
    have hξ_d2 : iteratedDeriv 2 ξ t = -L (iteratedDeriv 2 η t) := by
      have hξ_deriv_ev : deriv ξ =ᶠ[𝓝 t] fun s ↦ v - L (deriv η s) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
        have hη_s : DifferentiableAt ℝ η s :=
          (hη_cdOn.contDiffAt (Metric.isOpen_ball.mem_nhds hs)).differentiableAt (by decide)
        have h1 : HasDerivAt (fun u : ℝ ↦ u • v) v s := by
          simpa using (hasDerivAt_id s).smul_const v
        have h2 : HasDerivAt (fun u : ℝ ↦ L (η u)) (L (deriv η s)) s :=
          L.hasFDerivAt.comp_hasDerivAt s hη_s.hasDerivAt
        exact (h1.sub h2).deriv
      have hsub : HasDerivAt (fun s ↦ v - L (deriv η s)) (-L (deriv (deriv η) t)) t := by
        have h0 : HasDerivAt (fun _ : ℝ ↦ v) 0 t := hasDerivAt_const t v
        have h1 : HasDerivAt (fun s ↦ L (deriv η s)) (L (deriv (deriv η) t)) t :=
          L.hasFDerivAt.comp_hasDerivAt t hη'_diff.hasDerivAt
        simpa using h0.fun_sub h1
      rw [iteratedDeriv_succ, iteratedDeriv_one, hξ_deriv_ev.deriv_eq, hsub.deriv,
        iteratedDeriv_succ, iteratedDeriv_one]
    have hcB_d2 : iteratedDeriv 2 cB t =
        fderiv ℝ (fderiv ℝ (R.retract x)) (ξ t) (deriv ξ t) (deriv ξ t) -
          fderiv ℝ (R.retract x) (ξ t) (L (iteratedDeriv 2 η t)) := by
      have hfaa := iteratedDeriv_vcomp_two (𝕜 := ℝ) (R.contDiff x hxM).contDiffAt hξ_cdAt
      change iteratedDeriv 2 cB t =
        iteratedFDeriv ℝ 2 (R.retract x) (ξ t) (fun _ ↦ deriv ξ t) +
          fderiv ℝ (R.retract x) (ξ t) (iteratedDeriv 2 ξ t) at hfaa
      rw [hfaa, iteratedFDeriv_two_apply, hξ_d2, map_neg, sub_eq_add_neg]
    have hBcB2 : B.op (iteratedDeriv 2 cB t) = 0 := by
      have hconst2 : iteratedDeriv 2 (fun s ↦ B.op (cB s)) t = 0 := by
        rw [hconst_ev.iteratedDeriv_eq 2, iteratedDeriv_const]
        simp
      have hderiv_ev : deriv (fun s ↦ B.op (cB s)) =ᶠ[𝓝 t] fun s ↦ B.op (deriv cB s) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
        have hcB_s : DifferentiableAt ℝ cB s :=
          (hcB_cdOn.contDiffAt (Metric.isOpen_ball.mem_nhds hs)).differentiableAt (by decide)
        exact (B.op.hasFDerivAt.comp_hasDerivAt s hcB_s.hasDerivAt).deriv
      have hd2 : HasDerivAt (fun s ↦ B.op (deriv cB s)) (B.op (deriv (deriv cB) t)) t :=
        B.op.hasFDerivAt.comp_hasDerivAt t hcB'_diff.hasDerivAt
      rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq, hd2.deriv,
        ← iteratedDeriv_one (f := cB), ← iteratedDeriv_succ] at hconst2
      exact hconst2
    have hT_eq2 : T (iteratedDeriv 2 η t) =
        -B.op (fderiv ℝ (fderiv ℝ (R.retract x)) (ξ t) (deriv ξ t) (deriv ξ t)) := by
      rw [hcB_d2, map_sub, sub_eq_zero] at hBcB2
      change -B.op (fderiv ℝ (R.retract x) (t • v - L (η t)) (L (iteratedDeriv 2 η t))) =
        -B.op (fderiv ℝ (fderiv ℝ (R.retract x)) (ξ t) (deriv ξ t) (deriv ξ t))
      rw [← hBcB2]
    have hη2_eq : iteratedDeriv 2 η t =
        -(T.inverse (B.op (fderiv ℝ (fderiv ℝ (R.retract x)) (ξ t) (deriv ξ t) (deriv ξ t)))) := by
      have hi := congrArg T.inverse hT_eq2
      rw [hT_inv.inverse_apply_self, map_neg] at hi
      exact hi
    have hD2R_bd : ‖fderiv ℝ (fderiv ℝ (R.retract x)) (ξ t) (deriv ξ t) (deriv ξ t)‖ ≤
        K₂ * C_ξ ^ 2 := by
      have hbd := (hDR_bd (ξ t) hξ_mem hξ_norm).2 (deriv ξ t) hξ1_mem (deriv ξ t) hξ1_mem
      calc ‖fderiv ℝ (fderiv ℝ (R.retract x)) (ξ t) (deriv ξ t) (deriv ξ t)‖
        _ ≤ K₂ * ‖deriv ξ t‖ * ‖deriv ξ t‖ := hbd
        _ ≤ K₂ * C_ξ * C_ξ := by gcongr
        _ = K₂ * C_ξ ^ 2 := by ring
    have hη2_bd : ‖iteratedDeriv 2 η t‖ ≤ C_η'' := by
      rw [hη2_eq, norm_neg]
      calc ‖T.inverse (B.op (fderiv ℝ (fderiv ℝ (R.retract x)) (ξ t) (deriv ξ t) (deriv ξ t)))‖
        _ ≤ ‖T.inverse‖ *
            ‖B.op (fderiv ℝ (fderiv ℝ (R.retract x)) (ξ t) (deriv ξ t) (deriv ξ t))‖ :=
            T.inverse.le_opNorm _
        _ ≤ (2 * K_L) * (‖B.op‖ * (K₂ * C_ξ ^ 2)) := by
            gcongr
            exact (B.op.le_opNorm _).trans (mul_le_mul_of_nonneg_left hD2R_bd (norm_nonneg _))
        _ = C_η'' := by ring
    have hcB2_bd : ‖iteratedDeriv 2 cB t‖ ≤ β_D := by
      rw [hcB_d2]
      have hL2_mem : L (iteratedDeriv 2 η t) ∈ M.tangentSpace x := P.proj_mem x hxM _
      have hDR2_bd := (hDR_bd (ξ t) hξ_mem hξ_norm).1 (L (iteratedDeriv 2 η t)) hL2_mem
      calc ‖fderiv ℝ (fderiv ℝ (R.retract x)) (ξ t) (deriv ξ t) (deriv ξ t) -
              fderiv ℝ (R.retract x) (ξ t) (L (iteratedDeriv 2 η t))‖
        _ ≤ ‖fderiv ℝ (fderiv ℝ (R.retract x)) (ξ t) (deriv ξ t) (deriv ξ t)‖ +
              ‖fderiv ℝ (R.retract x) (ξ t) (L (iteratedDeriv 2 η t))‖ := norm_sub_le _ _
        _ ≤ K₂ * C_ξ ^ 2 + K₁ * (K_P * ‖B.op‖ * C_η'') :=
            add_le_add hD2R_bd (hDR2_bd.trans (mul_le_mul_of_nonneg_left
              ((hL_bound _).trans (mul_le_mul_of_nonneg_left hη2_bd (by positivity))) hK₁.le))
        _ = β_D := by ring
    exact ⟨hcB2_bd, hcB'_diff⟩
  have hIcc_sub : Set.Icc (0 : ℝ) Δ_D ⊆ Metric.ball (0 : ℝ) (uniformRetractRadius R P B S) :=
    fun t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1]
      exact ht.2.trans_lt (half_lt_self hΔs)
  have hcB'_mvt : ∀ t ∈ Set.Icc (0 : ℝ) Δ_D, ‖deriv cB t - deriv cB 0‖ ≤ β_D * t := by
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := deriv cB)
      (f' := iteratedDeriv 2 cB) (a := (0 : ℝ)) (b := Δ_D) (C := β_D)
      (fun t ht ↦ by
        have hhd := (hpt t (hIcc_sub ht)).2.hasDerivAt
        have h2 : deriv (deriv cB) t = iteratedDeriv 2 cB t := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [h2] at hhd
        exact hhd.hasDerivWithinAt)
      (fun t ht ↦ (hpt t (hIcc_sub (Set.Ico_subset_Icc_self ht))).1)
    intro t ht
    simpa only [sub_zero] using hmvt t ht
  have hcB0' : deriv cB 0 = v :=
    (uniformRetract_second_deriv R P B hSf hSb hCoer hP hR hxS hv).2.2.1
  intro t ht
  have hdiff_bd : ‖deriv cB t - v‖ ≤ β_D * t := by
    rw [← hcB0']; exact hcB'_mvt t ht
  have hnorm_bd : ‖deriv cB t‖ ≤ β₁ := by
    have htri := norm_add_le (deriv cB t - v) v
    rw [sub_add_cancel] at htri
    calc ‖deriv cB t‖
      _ ≤ ‖deriv cB t - v‖ + ‖v‖ := htri
      _ ≤ β_D * t + 1 := add_le_add hdiff_bd hvnorm
      _ ≤ β_D * Δ_D + 1 := by gcongr; exact ht.2
      _ = β₁ := by ring
  exact ⟨hnorm_bd, hdiff_bd, (hpt t (hIcc_sub ht)).1⟩

/-- Theorem 5.3 (`thm:uniform boundedness of directional second-order retraction`):
on any bounded subset `S ⊆ feasibleSet M B`, there exist uniform constants `β_D > 0` and
`0 < Δ_D < uniformRetractRadius R P B S` such that the second-order directional derivative of
`t ↦ uniformRetract R P B S x (t • v)` is bounded by `β_D` for all `x ∈ S`, unit feasible
tangents `v ∈ feasibleTangent M B x`, and `t ∈ Set.Icc 0 Δ_D`. -/
theorem exists_uniform_retract_second_deriv_bound {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {S : Set E} (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S)
    (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P)
    (hR : IsRetractionUniformlyBounded R) :
    ∃ β_D > 0, ∃ Δ_D > 0, Δ_D < uniformRetractRadius R P B S ∧
      ∀ x ∈ S, ∀ v ∈ feasibleTangent M B x, ‖v‖ = 1 → ∀ t ∈ Set.Icc (0 : ℝ) Δ_D,
        ‖iteratedDeriv 2 (fun s : ℝ ↦ uniformRetract R P B S x (s • v)) t‖ ≤ β_D := by
  obtain ⟨_, _, β_D, hβD, hbd⟩ := uniform_retract_deriv_bounds R P B hSf hSb hCoer hP hR
  have hΔs := uniformRetractRadius_pos R P B hSf hSb hCoer hP hR
  refine ⟨β_D, hβD, uniformRetractRadius R P B S / 2, half_pos hΔs, half_lt_self hΔs,
    fun x hxS v hv hvnorm t ht ↦ (hbd x hxS v hv hvnorm.le t ht).2.2⟩

end UniformRetractionDerivatives

section RadiallyLipschitz

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Definition 5.2 (`def: rad Lipschitz`): the lifted objective functionals
`v ↦ J.val (uniformRetract R P B S x v)` are radially Lipschitz-`C^1` on `S` with uniform constants
`β_RL > 0` and `0 < Δ_RL < uniformRetractRadius R P B S`. -/
def IsRadiallyLipschitzC1 (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (S : Set E) (β_RL Δ_RL : ℝ) : Prop :=
  0 < β_RL ∧ 0 < Δ_RL ∧ Δ_RL < uniformRetractRadius R P B S ∧
    ∀ x ∈ S, ∀ v ∈ feasibleTangent M B x, ‖v‖ = 1 → ∀ t ∈ Set.Icc (0 : ℝ) Δ_RL,
      |deriv (fun s : ℝ ↦ J.val (uniformRetract R P B S x (s • v))) t -
        deriv (fun s : ℝ ↦ J.val (uniformRetract R P B S x (s • v))) 0| ≤ β_RL * t

/-- Defining formula for `IsRadiallyLipschitzC1`. -/
theorem isRadiallyLipschitzC1_def (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (S : Set E) (β_RL Δ_RL : ℝ) :
    IsRadiallyLipschitzC1 J R P B S β_RL Δ_RL ↔
      0 < β_RL ∧ 0 < Δ_RL ∧ Δ_RL < uniformRetractRadius R P B S ∧
        ∀ x ∈ S, ∀ v ∈ feasibleTangent M B x, ‖v‖ = 1 → ∀ t ∈ Set.Icc (0 : ℝ) Δ_RL,
          |deriv (fun s : ℝ ↦ J.val (uniformRetract R P B S x (s • v))) t -
            deriv (fun s : ℝ ↦ J.val (uniformRetract R P B S x (s • v))) 0| ≤ β_RL * t :=
  Iff.rfl

/-- Simp-normal characterization of `IsRadiallyLipschitzC1`. -/
@[simp]
theorem isRadiallyLipschitzC1_iff (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (S : Set E) (β_RL Δ_RL : ℝ) :
    IsRadiallyLipschitzC1 J R P B S β_RL Δ_RL ↔
      0 < β_RL ∧ 0 < Δ_RL ∧ Δ_RL < uniformRetractRadius R P B S ∧
        ∀ x ∈ S, ∀ v ∈ M.tangentSpace x, B.op v = 0 → ‖v‖ = 1 → ∀ t : ℝ, 0 ≤ t → t ≤ Δ_RL →
          |deriv (fun s : ℝ ↦ J.val (uniformRetract R P B S x (s • v))) t -
            deriv (fun s : ℝ ↦ J.val (uniformRetract R P B S x (s • v))) 0| ≤ β_RL * t := by
  simp only [isRadiallyLipschitzC1_def, mem_feasibleTangent_iff, Set.mem_Icc, and_imp]

private theorem exists_ambGrad_ambHess_bounds (J : CoerciveObjective E) {T : Set E}
    (hTb : Bornology.IsBounded T) :
    ∃ β > 0, ∀ y ∈ T, ‖J.ambGrad y‖ ≤ β ∧ ‖J.ambHess y‖ ≤ β := by
  obtain ⟨r₁, hr₁⟩ := isBounded_iff_forall_norm_le.mp (J.grad_boundedOn T hTb)
  obtain ⟨r₂, hr₂⟩ := isBounded_iff_forall_norm_le.mp (J.hess_boundedOn T hTb)
  refine ⟨max (max r₁ r₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun y hy ↦ ⟨?_, ?_⟩⟩
  · rw [J.ambGrad_def]
    exact (hr₁ _ (Set.mem_image_of_mem _ hy)).trans ((le_max_left r₁ r₂).trans (le_max_left _ 1))
  · rw [J.ambHess_def]
    exact (hr₂ _ (Set.mem_image_of_mem _ hy)).trans ((le_max_right r₁ r₂).trans (le_max_left _ 1))

/-- Theorem 5.4 (`thm:radially lipschitz`): on every bounded subset `S ⊆ feasibleSet M B`,
the lifted objective functionals `v ↦ J.val (uniformRetract R P B S x v)` are radially
Lipschitz-`C^1` with `Δ_RL = uniformRetractRadius R P B S / 2`. -/
theorem exists_isRadiallyLipschitzC1 (J : CoerciveObjective E) {M : EmbeddedHilbertSubmanifold E}
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    {S : Set E} (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S)
    (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P)
    (hR : IsRetractionUniformlyBounded R) :
    ∃ β_RL > 0, IsRadiallyLipschitzC1 J R P B S β_RL (uniformRetractRadius R P B S / 2) := by
  have hΔs := uniformRetractRadius_pos R P B hSf hSb hCoer hP hR
  let Δ_D := uniformRetractRadius R P B S / 2
  have hΔD : 0 < Δ_D := half_pos hΔs
  obtain ⟨β₁, hβ₁, β_D, hβD, hcurve_bd⟩ :=
    uniform_retract_deriv_bounds R P B hSf hSb hCoer hP hR
  obtain ⟨C₁_raw, hC₁_raw⟩ := isBounded_iff_forall_norm_le.mp hSb
  let C₁ := max C₁_raw 1
  have hx_bd : ∀ x ∈ S, ‖x‖ ≤ C₁ := fun x hx ↦ (hC₁_raw x hx).trans (le_max_left _ _)
  let β₂ := C₁ + Δ_D * β₁
  obtain ⟨β₃, hβ₃, hJ_bd⟩ := exists_ambGrad_ambHess_bounds J
    (Metric.isBounded_closedBall (x := (0 : E)) (r := β₂))
  let β_RL := β₃ * (β₁ ^ 2 + β_D)
  have hβRL : 0 < β_RL := mul_pos hβ₃ (add_pos (sq_pos_of_pos hβ₁) hβD)
  obtain ⟨_, _, _, _, hspec⟩ := uniformRetract_spec R P B hSf hSb hCoer hP hR
  refine ⟨β_RL, hβRL, hβRL, hΔD, half_lt_self hΔs, fun x hxS v hv hvnorm t ht ↦ ?_⟩
  have hxF := hSf hxS
  have hcd_δ := (hspec x hxS).1
  let cB : ℝ → E := fun s ↦ uniformRetract R P B S x (s • v)
  let g : ℝ → ℝ := fun s ↦ J.val (cB s)
  have hIcc_sub : Set.Icc (0 : ℝ) Δ_D ⊆
      {s : ℝ | s • (⟨v, hv⟩ : feasibleTangent M B x) ∈
        Metric.ball 0 (uniformRetractRadius R P B S)} := fun s hs ↦ by
    rw [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    change ‖s • v‖ < uniformRetractRadius R P B S
    rw [norm_smul, Real.norm_of_nonneg hs.1, hvnorm, mul_one]
    exact hs.2.trans_lt (half_lt_self hΔs)
  have hcB_cdOn : ContDiffOn ℝ 2 cB (Metric.ball 0 (uniformRetractRadius R P B S)) :=
    contDiffOn_uniformRetract_ray R P B hSf hSb hCoer hP hR hxS hv hvnorm.le
  have hg_cdOn : ContDiffOn ℝ 2 g
      {s : ℝ | s • (⟨v, hv⟩ : feasibleTangent M B x) ∈
        Metric.ball 0 (uniformRetractRadius R P B S)} := by
    simpa only [g, cB, uniformRetract_def] using
      contDiffOn_pullbackCurve_of_spec J R P B hxF.1 hcd_δ hv
  have hg_open : IsOpen {s : ℝ | s • (⟨v, hv⟩ : feasibleTangent M B x) ∈
      Metric.ball 0 (uniformRetractRadius R P B S)} :=
    isOpen_curveBall B x ⟨v, hv⟩ (uniformRetractRadius R P B S)
  have hcB_mvt : ∀ s ∈ Set.Icc (0 : ℝ) Δ_D, ‖cB s - cB 0‖ ≤ β₁ * s := by
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := cB) (f' := deriv cB)
      (a := (0 : ℝ)) (b := Δ_D) (C := β₁)
      (fun s hs ↦ ((hcB_cdOn.contDiffAt (Metric.isOpen_ball.mem_nhds (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hs.1]
        exact hs.2.trans_lt (half_lt_self hΔs)))).differentiableAt
          (by decide)).hasDerivAt.hasDerivWithinAt)
      (fun s hs ↦ (hcurve_bd x hxS v hv hvnorm.le s (Set.Ico_subset_Icc_self hs)).1)
    intro s hs; simpa only [sub_zero] using hmvt s hs
  have hcB0 : cB 0 = x := (uniformRetract_second_deriv R P B hSf hSb hCoer hP hR hxS hv).2.1
  have hcB_bd : ∀ s ∈ Set.Icc (0 : ℝ) Δ_D, cB s ∈ Metric.closedBall (0 : E) β₂ := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri := norm_add_le (cB s - cB 0) (cB 0)
    rw [sub_add_cancel, hcB0] at htri
    calc ‖cB s‖
      _ ≤ ‖cB s - x‖ + ‖x‖ := by simpa [hcB0] using htri
      _ ≤ β₁ * s + C₁ := add_le_add (by simpa [hcB0] using hcB_mvt s hs) (hx_bd x hxS)
      _ ≤ β₁ * Δ_D + C₁ := by gcongr; exact hs.2
      _ = β₂ := by ring
  have hg2_bd : ∀ s ∈ Set.Icc (0 : ℝ) Δ_D, ‖iteratedDeriv 2 g s‖ ≤ β_RL := fun s hs ↦ by
    have hbd_cB := hcurve_bd x hxS v hv hvnorm.le s hs
    have h2eq : iteratedDeriv 2 g s =
        ⟪J.ambHess (cB s) (deriv cB s), deriv cB s⟫_ℝ +
          ⟪J.ambGrad (cB s), iteratedDeriv 2 cB s⟫_ℝ := by
      simpa only [g, cB, uniformRetract_def] using
        iteratedDeriv_two_pullbackCurve_of_spec J R P B hxF.1 hcd_δ hv (hIcc_sub hs)
    have hJ_s := hJ_bd (cB s) (hcB_bd s hs)
    rw [h2eq, Real.norm_eq_abs]
    calc |⟪J.ambHess (cB s) (deriv cB s), deriv cB s⟫_ℝ +
            ⟪J.ambGrad (cB s), iteratedDeriv 2 cB s⟫_ℝ|
      _ ≤ |⟪J.ambHess (cB s) (deriv cB s), deriv cB s⟫_ℝ| +
            |⟪J.ambGrad (cB s), iteratedDeriv 2 cB s⟫_ℝ| := abs_add_le _ _
      _ ≤ ‖J.ambHess (cB s) (deriv cB s)‖ * ‖deriv cB s‖ +
            ‖J.ambGrad (cB s)‖ * ‖iteratedDeriv 2 cB s‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ (β₃ * ‖deriv cB s‖) * ‖deriv cB s‖ + β₃ * β_D := by
          gcongr
          · exact (J.ambHess (cB s)).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right hJ_s.2
              (norm_nonneg _))
          · exact hJ_s.1
          · exact hbd_cB.2.2
      _ ≤ (β₃ * β₁) * β₁ + β₃ * β_D := by gcongr <;> exact hbd_cB.1
      _ = β_RL := by ring
  have hg'_mvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := deriv g)
    (f' := iteratedDeriv 2 g) (a := (0 : ℝ)) (b := Δ_D) (C := β_RL)
    (fun s hs ↦ by
      have hg_cdAt : ContDiffAt ℝ 2 g s := hg_cdOn.contDiffAt (hg_open.mem_nhds (hIcc_sub hs))
      have hg'_diff : DifferentiableAt ℝ (deriv g) s :=
        (hg_cdAt.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
      have hhd := hg'_diff.hasDerivAt
      have h2 : deriv (deriv g) s = iteratedDeriv 2 g s := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [h2] at hhd
      exact hhd.hasDerivWithinAt)
    (fun s hs ↦ hg2_bd s (Set.Ico_subset_Icc_self hs))
  simpa only [Real.norm_eq_abs, sub_zero] using hg'_mvt t ht

/-- Proposition 5.2 (`prop:LC1 second order property`), two-sided remainder bound:
for any `x ∈ S` and `v ∈ feasibleTangent M B x` with `‖v‖ ≤ Δ_RL`,
`|J(R_x^B(v)) - J(x) - ⟪grad J^B(x), v⟫_ℝ| ≤ (β_RL / 2) * ‖v‖^2`. -/
theorem IsRadiallyLipschitzC1.pullback_sub_le {J : CoerciveObjective E}
    {M : EmbeddedHilbertSubmanifold E} {R : GlobalRetraction M} {P : SubmanifoldProjection M}
    {B : AffineConstraint E Y} {S : Set E} {β_RL Δ_RL : ℝ}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R)
    (hRL : IsRadiallyLipschitzC1 J R P B S β_RL Δ_RL) {x : E} (hx : x ∈ S) {v : E}
    (hv : v ∈ feasibleTangent M B x) (hvΔ : ‖v‖ ≤ Δ_RL) :
    |J.val (uniformRetract R P B S x v) - J.val x - ⟪riemannianGrad J M B x, v⟫_ℝ| ≤
      (β_RL / 2) * ‖v‖ ^ 2 := by
  have hxF := hSf hx
  obtain ⟨hβRL, hΔRL, hΔ_lt, hrad⟩ := hRL
  obtain ⟨_, _, _, _, hspec⟩ := uniformRetract_spec R P B hSf hSb hCoer hP hR
  by_cases hv0 : v = 0
  · subst hv0
    simp only [(hspec x hx).2.2.2.1, inner_zero_right, sub_self, abs_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, le_refl]
  · have ht₀ : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let t₀ := ‖v‖
    let u : E := t₀⁻¹ • v
    have hu : u ∈ feasibleTangent M B x := Submodule.smul_mem _ t₀⁻¹ hv
    have hunorm : ‖u‖ = 1 := by
      simp [u, t₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht₀.le), ht₀.ne']
    let u₀ : feasibleTangent M B x := ⟨u, hu⟩
    let φ : ℝ → ℝ := fun s ↦ J.val (uniformRetract R P B S x (s • u))
    let g : feasibleTangent M B x → ℝ := fun w ↦ J.val (uniformRetract R P B S x (w : E))
    have hφ_eq : φ = fun s ↦ g (s • u₀) := by ext s; rfl
    have hg_cdOn : ContDiffOn ℝ 2 g (Metric.ball 0 (uniformRetractRadius R P B S)) :=
      contDiffOn_uniformPullbackSub J R P B hSf hSb hCoer hP hR hx
    have hφ_diff : ∀ s ∈ Set.Icc (0 : ℝ) t₀, DifferentiableAt ℝ φ s := fun s hs ↦ by
      have hs_ball : s • u₀ ∈ Metric.ball (0 : feasibleTangent M B x)
          (uniformRetractRadius R P B S) := by
        rw [Metric.mem_ball, dist_zero_right]
        change ‖s • u‖ < uniformRetractRadius R P B S
        rw [norm_smul, Real.norm_of_nonneg hs.1, hunorm, mul_one]
        exact hs.2.trans_lt (hvΔ.trans_lt hΔ_lt)
      have hg_diff := (hg_cdOn.contDiffAt (Metric.isOpen_ball.mem_nhds hs_ball)).differentiableAt
        (by decide)
      change DifferentiableAt ℝ (g ∘ fun r : ℝ ↦ r • u₀) s
      exact hg_diff.comp s (differentiableAt_id.smul_const u₀)
    have hφ0 : φ 0 = J.val x := by
      simp only [φ, zero_smul, (hspec x hx).2.2.2.1]
    have hφt₀ : φ t₀ = J.val (uniformRetract R P B S x v) := by
      simp only [φ, u, t₀, smul_smul, mul_inv_cancel₀ ht₀.ne', one_smul]
    have hφ'0 : deriv φ 0 = ⟪riemannianGrad J M B x, u⟫_ℝ := by
      have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hxF.1
      have hgrad := hasGradientAt_uniformPullbackSub_zero J R P B hSf hSb hCoer hP hR hx
      have hgrad0 : HasFDerivAt g
          (InnerProductSpace.toDual ℝ (feasibleTangent M B x) (pullbackGrad J R P B x))
          ((0 : ℝ) • u₀) := by
        simpa only [zero_smul] using hgrad.hasFDerivAt
      have hray : HasDerivAt (fun s : ℝ ↦ s • u₀) u₀ 0 := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const u₀
      have hd : HasDerivAt φ
          ((InnerProductSpace.toDual ℝ (feasibleTangent M B x) (pullbackGrad J R P B x)) u₀) 0 := by
        change HasDerivAt (g ∘ fun s : ℝ ↦ s • u₀) _ 0
        exact hgrad0.comp_hasDerivAt 0 hray
      rw [hd.deriv, InnerProductSpace.toDual_apply_apply]
      change ⟪(pullbackGrad J R P B x : E), u⟫_ℝ = ⟪riemannianGrad J M B x, u⟫_ℝ
      rw [pullbackGrad_coe_eq_riemannianGrad J R P B hxF (hCoer.isCouplingInvertible x hxF)]
    have ht₀φ'0 : t₀ * deriv φ 0 = ⟪riemannianGrad J M B x, v⟫_ℝ := by
      rw [hφ'0, ← real_inner_smul_right]
      simp [u, t₀, smul_smul, mul_inv_cancel₀ ht₀.ne']
    let ψ : ℝ → ℝ → ℝ := fun c s ↦ φ s - s * deriv φ 0 + c * s ^ 2
    have hφ_cont : ContinuousOn φ (Set.Icc 0 t₀) := fun s hs ↦
      (hφ_diff s hs).continuousAt.continuousWithinAt
    have hψ_cont : ∀ c : ℝ, ContinuousOn (ψ c) (Set.Icc 0 t₀) := fun c ↦
      (hφ_cont.sub (continuousOn_id.mul continuousOn_const)).add
        (continuousOn_const.mul (continuousOn_id.pow 2))
    have hψ_deriv : ∀ c : ℝ, ∀ s ∈ interior (Set.Icc 0 t₀),
        HasDerivAt (ψ c) (deriv φ s - deriv φ 0 + 2 * c * s) s := fun c s hs ↦ by
      rw [interior_Icc] at hs
      have hd1 := (hφ_diff s (Set.Ioo_subset_Icc_self hs)).hasDerivAt
      have hd2 : HasDerivAt (fun r : ℝ ↦ r * deriv φ 0) (deriv φ 0) s := by
        simpa using (hasDerivAt_id s).mul_const (deriv φ 0)
      have hd3 : HasDerivAt (fun r : ℝ ↦ c * r ^ 2) (2 * c * s) s := by
        convert (hasDerivAt_pow 2 s).const_mul c using 1; ring
      exact (hd1.sub hd2).add hd3
    have hψ_diff : ∀ c : ℝ, DifferentiableOn ℝ (ψ c) (interior (Set.Icc 0 t₀)) :=
      fun c s hs ↦ (hψ_deriv c s hs).differentiableAt.differentiableWithinAt
    have hanti : AntitoneOn (ψ (-(β_RL / 2))) (Set.Icc 0 t₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₀) (hψ_cont _) (hψ_diff _) fun s hs ↦ ?_
      rw [(hψ_deriv _ s hs).deriv]; rw [interior_Icc] at hs
      have hbd := hrad x hx u hu hunorm s ⟨hs.1.le, hs.2.le.trans hvΔ⟩
      linarith [(abs_le.mp hbd).2]
    have hmono : MonotoneOn (ψ (β_RL / 2)) (Set.Icc 0 t₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀) (hψ_cont _) (hψ_diff _) fun s hs ↦ ?_
      rw [(hψ_deriv _ s hs).deriv]; rw [interior_Icc] at hs
      have hbd := hrad x hx u hu hunorm s ⟨hs.1.le, hs.2.le.trans hvΔ⟩
      linarith [(abs_le.mp hbd).1]
    have h0mem : (0 : ℝ) ∈ Set.Icc 0 t₀ := ⟨le_rfl, ht₀.le⟩
    have htmem : t₀ ∈ Set.Icc 0 t₀ := ⟨ht₀.le, le_rfl⟩
    have hup := hanti h0mem htmem ht₀.le
    have hlo := hmono h0mem htmem ht₀.le
    simp only [ψ, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, hφ0, hφt₀, ht₀φ'0] at hup hlo
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Proposition 5.2 (`prop:LC1 second order property`), quadratic upper bound:
for any `x ∈ S` and `v ∈ feasibleTangent M B x` with `‖v‖ ≤ Δ_RL`,
`J(R_x^B(v)) ≤ J(x) + ⟪grad J^B(x), v⟫_ℝ + (β_RL / 2) * ‖v‖^2`. -/
theorem uniformPullback_quadratic_upper_of_radiallyLipschitz (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {S : Set E} {β_RL Δ_RL : ℝ}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R)
    (hRL : IsRadiallyLipschitzC1 J R P B S β_RL Δ_RL) {x : E} (hx : x ∈ S) {v : E}
    (hv : v ∈ feasibleTangent M B x) (hvΔ : ‖v‖ ≤ Δ_RL) :
    J.val (uniformRetract R P B S x v) ≤
      J.val x + ⟪riemannianGrad J M B x, v⟫_ℝ + (β_RL / 2) * ‖v‖ ^ 2 := by
  have h := (abs_le.mp (hRL.pullback_sub_le hSf hSb hCoer hP hR hx hv hvΔ)).2
  linarith

/-- Combined existence form of Theorem 5.4 and Proposition 5.2 on bounded `S ⊆ feasibleSet M B`. -/
theorem exists_uniformPullback_quadratic_upper (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {S : Set E} (hSf : S ⊆ feasibleSet M B)
    (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR : IsRetractionUniformlyBounded R) :
    ∃ β_RL > 0, ∃ Δ_RL > 0, Δ_RL < uniformRetractRadius R P B S ∧
      IsRadiallyLipschitzC1 J R P B S β_RL Δ_RL ∧
      ∀ x ∈ S, ∀ v ∈ feasibleTangent M B x, ‖v‖ ≤ Δ_RL →
        |J.val (uniformRetract R P B S x v) - J.val x - ⟪riemannianGrad J M B x, v⟫_ℝ| ≤
          (β_RL / 2) * ‖v‖ ^ 2 ∧
        J.val (uniformRetract R P B S x v) ≤
          J.val x + ⟪riemannianGrad J M B x, v⟫_ℝ + (β_RL / 2) * ‖v‖ ^ 2 := by
  obtain ⟨β_RL, hβRL, hRL⟩ := exists_isRadiallyLipschitzC1 J R P B hSf hSb hCoer hP hR
  exact ⟨β_RL, hβRL, uniformRetractRadius R P B S / 2, hRL.2.1, hRL.2.2.1, hRL,
    fun x hx v hv hvΔ ↦ ⟨hRL.pullback_sub_le hSf hSb hCoer hP hR hx hv hvΔ,
      uniformPullback_quadratic_upper_of_radiallyLipschitz J R P B hSf hSb hCoer hP hR hRL
        hx hv hvΔ⟩⟩

end RadiallyLipschitz

section UniformObjectiveBounds

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Theorem 5.5 (`thm:boundedness of DJ and D^2J`), operator-norm form:
on every bounded subset `S ⊆ feasibleSet M B`, both `‖grad J^B(x)‖` and `‖Hess J_x^B(0)‖` are
uniformly bounded across `x ∈ S`. -/
theorem exists_uniform_grad_hess_opNorm_bounds (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {S : Set E} (hSf : S ⊆ feasibleSet M B)
    (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR_sec : IsRetractionSecondOrderBounded R) :
    ∃ β_g > 0, ∃ β_H > 0, ∀ x ∈ S,
      ‖riemannianGrad J M B x‖ ≤ β_g ∧ ‖pullbackHessOp J R P B x‖ ≤ β_H := by
  have hSM : S ⊆ M.carrier := hSf.trans (feasibleSet_subset M B)
  obtain ⟨K_P, hKP, hPx_bd⟩ := hP.exists_opNorm_le hSM hSb
  obtain ⟨K_L, hKL, hL_bd⟩ := hCoer.exists_opNorm_inverse_le hSf hSb
  obtain ⟨C₃, hC₃, hR_bd⟩ := hR_sec.exists_opNorm_le hSM hSb
  obtain ⟨r_g, hr_g⟩ := isBounded_iff_forall_norm_le.mp (J.grad_boundedOn S hSb)
  obtain ⟨r_H, hr_H⟩ := isBounded_iff_forall_norm_le.mp (J.hess_boundedOn S hSb)
  let β_g := max r_g 1
  let C₂ := max r_H 1
  have hβg : 0 < β_g := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC₂ : 0 < C₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let β_H := C₂ + β_g * (1 + K_L * K_P * ‖B.op‖ ^ 2) * C₃
  have hβH : 0 < β_H := add_pos_of_pos_of_nonneg hC₂ (by positivity)
  refine ⟨β_g, hβg, β_H, hβH, fun x hxS ↦ ?_⟩
  have hxF := hSf hxS
  have hgrad_bd : ‖J.ambGrad x‖ ≤ β_g := by
    rw [J.ambGrad_def]
    exact (hr_g _ (Set.mem_image_of_mem _ hxS)).trans (le_max_left _ _)
  have hhess_bd : ‖J.ambHess x‖ ≤ C₂ := by
    rw [J.ambHess_def]
    exact (hr_H _ (Set.mem_image_of_mem _ hxS)).trans (le_max_left _ _)
  have hriem_bd : ‖riemannianGrad J M B x‖ ≤ β_g := by
    rw [riemannianGrad_def, ← J.ambGrad_def]
    exact (Submodule.norm_starProjection_apply_le _ _).trans hgrad_bd
  have hΛ_bd : ‖ambientCorrectionOp P B x‖ ≤ 1 + K_L * K_P * ‖B.op‖ ^ 2 := by
    rw [ambientCorrectionOp_def]
    have hcomp : ‖(P.proj x).comp (B.op.adjoint.comp ((couplingOp P B x).inverse.comp B.op))‖ ≤
        K_L * K_P * ‖B.op‖ ^ 2 := by
      calc ‖(P.proj x).comp (B.op.adjoint.comp ((couplingOp P B x).inverse.comp B.op))‖
        _ ≤ ‖P.proj x‖ * (‖B.op.adjoint‖ * (‖(couplingOp P B x).inverse‖ * ‖B.op‖)) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
                (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))) (norm_nonneg _))
        _ ≤ K_P * (‖B.op‖ * (K_L * ‖B.op‖)) := by
            gcongr
            · exact hPx_bd x hxS
            · rw [ContinuousLinearMap.adjoint.norm_map]
            · exact (hL_bd x hxS).2
        _ = K_L * K_P * ‖B.op‖ ^ 2 := by ring
    exact (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hcomp)
  have hbilin_bd : ∀ v u : feasibleTangent M B x,
      |⟪pullbackHessOp J R P B x v, u⟫_ℝ| ≤ β_H * ‖v‖ * ‖u‖ := by
    intro v u
    have hvM : (v : E) ∈ M.tangentSpace x := feasibleTangent_le_tangentSpace M B x v.2
    have huM : (u : E) ∈ M.tangentSpace x := feasibleTangent_le_tangentSpace M B x u.2
    rw [inner_pullbackHessOp_eq J R P B hxF (hCoer.isCouplingInvertible x hxF) v u,
      add_apply, inner_add_left,
      inner_pullbackRieszOp_eq J R P B hxF.1 hvM huM]
    have h1 : |⟪J.ambHess x (v : E), (u : E)⟫_ℝ| ≤ C₂ * ‖v‖ * ‖u‖ := by
      calc |⟪J.ambHess x (v : E), (u : E)⟫_ℝ|
        _ ≤ ‖J.ambHess x (v : E)‖ * ‖(u : E)‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖J.ambHess x‖ * ‖(v : E)‖) * ‖(u : E)‖ := by
            gcongr; exact (J.ambHess x).le_opNorm _
        _ ≤ C₂ * ‖v‖ * ‖u‖ := by gcongr <;> rfl
    have h2 : |⟪J.ambGrad x,
          ambientCorrectionOp P B x (R.tangentSecondOrderOp x (v : E) (u : E))⟫_ℝ| ≤
        β_g * (1 + K_L * K_P * ‖B.op‖ ^ 2) * C₃ * ‖v‖ * ‖u‖ := by
      calc |⟪J.ambGrad x,
              ambientCorrectionOp P B x (R.tangentSecondOrderOp x (v : E) (u : E))⟫_ℝ|
        _ ≤ ‖J.ambGrad x‖ *
              ‖ambientCorrectionOp P B x (R.tangentSecondOrderOp x (v : E) (u : E))‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ β_g * (‖ambientCorrectionOp P B x‖ *
              ‖R.tangentSecondOrderOp x (v : E) (u : E)‖) := by
            gcongr; exact (ambientCorrectionOp P B x).le_opNorm _
        _ ≤ β_g * ((1 + K_L * K_P * ‖B.op‖ ^ 2) * (C₃ * ‖v‖ * ‖u‖)) := by
            gcongr
            refine ((R.tangentSecondOrderOp x).le_opNorm₂ _ _).trans ?_
            gcongr <;> first | exact hR_bd x hxS | rfl
        _ = β_g * (1 + K_L * K_P * ‖B.op‖ ^ 2) * C₃ * ‖v‖ * ‖u‖ := by ring
    calc |⟪J.ambHess x (v : E), (u : E)⟫_ℝ + ⟪J.ambGrad x,
            ambientCorrectionOp P B x (R.tangentSecondOrderOp x (v : E) (u : E))⟫_ℝ|
      _ ≤ |⟪J.ambHess x (v : E), (u : E)⟫_ℝ| + |⟪J.ambGrad x,
            ambientCorrectionOp P B x (R.tangentSecondOrderOp x (v : E) (u : E))⟫_ℝ| :=
          abs_add_le _ _
      _ ≤ C₂ * ‖v‖ * ‖u‖ + β_g * (1 + K_L * K_P * ‖B.op‖ ^ 2) * C₃ * ‖v‖ * ‖u‖ :=
          add_le_add h1 h2
      _ = β_H * ‖v‖ * ‖u‖ := by ring
  refine ⟨hriem_bd, ContinuousLinearMap.opNorm_le_bound _ hβH.le fun v ↦ ?_⟩
  let w := pullbackHessOp J R P B x v
  by_cases hw : w = 0
  · change ‖w‖ ≤ β_H * ‖v‖
    rw [hw, norm_zero]
    positivity
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hsq : ‖w‖ * ‖w‖ ≤ β_H * ‖v‖ * ‖w‖ := by
      calc ‖w‖ * ‖w‖
        _ = ⟪w, w⟫_ℝ := (real_inner_self_eq_norm_mul_norm w).symm
        _ ≤ |⟪w, w⟫_ℝ| := le_abs_self _
        _ ≤ β_H * ‖v‖ * ‖w‖ := hbilin_bd v w
    change ‖w‖ ≤ β_H * ‖v‖
    nlinarith

/-- Theorem 5.5 (`thm:boundedness of DJ and D^2J`):
on every bounded subset `S ⊆ feasibleSet M B`, there exist `β_g > 0` and `β_H > 0` bounding
`‖grad J^B(x)‖`, `‖Hess J_x^B(0)‖`, and `|⟪Hess J_x^B(0)[v], u⟫|` uniformly for all `x ∈ S`
and unit feasible tangents `v, u ∈ feasibleTangent M B x`. -/
theorem exists_uniform_grad_hess_bounds (J : CoerciveObjective E)
    {M : EmbeddedHilbertSubmanifold E} (R : GlobalRetraction M) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {S : Set E} (hSf : S ⊆ feasibleSet M B)
    (hSb : Bornology.IsBounded S) (hCoer : IsUniformlyCoercive P B)
    (hP : IsProjBoundedContinuous P) (hR_sec : IsRetractionSecondOrderBounded R) :
    ∃ β_g > 0, ∃ β_H > 0, ∀ x ∈ S,
      ‖riemannianGrad J M B x‖ ≤ β_g ∧
      ‖pullbackHessOp J R P B x‖ ≤ β_H ∧
      ∀ (v : E) (hv : v ∈ feasibleTangent M B x) (u : E) (hu : u ∈ feasibleTangent M B x),
        ‖v‖ = 1 → ‖u‖ = 1 → |⟪pullbackHessOp J R P B x ⟨v, hv⟩, ⟨u, hu⟩⟫_ℝ| ≤ β_H := by
  obtain ⟨β_g, hβg, β_H, hβH, hbd⟩ :=
    exists_uniform_grad_hess_opNorm_bounds J R P B hSf hSb hCoer hP hR_sec
  refine ⟨β_g, hβg, β_H, hβH, fun x hxS ↦ ?_⟩
  obtain ⟨hg_bd, hH_bd⟩ := hbd x hxS
  refine ⟨hg_bd, hH_bd, fun v hv u hu hv1 hu1 ↦ ?_⟩
  let v₀ : feasibleTangent M B x := ⟨v, hv⟩
  let u₀ : feasibleTangent M B x := ⟨u, hu⟩
  calc |⟪pullbackHessOp J R P B x v₀, u₀⟫_ℝ|
    _ ≤ ‖pullbackHessOp J R P B x v₀‖ * ‖u₀‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖pullbackHessOp J R P B x‖ * ‖v₀‖) * ‖u₀‖ := by
        gcongr; exact (pullbackHessOp J R P B x).le_opNorm _
    _ ≤ β_H * 1 * 1 := by
        gcongr
        · exact (show ‖v₀‖ = ‖v‖ from rfl).trans_le hv1.le
        · exact (show ‖u₀‖ = ‖u‖ from rfl).trans_le hu1.le
    _ = β_H := by ring

end UniformObjectiveBounds

end Papers.arxiv_2607_10861
