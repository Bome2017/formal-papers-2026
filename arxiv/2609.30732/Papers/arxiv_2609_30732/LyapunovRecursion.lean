module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Yuchen Fang, Sen Na,
   "TR-SSQP: A Trust-Region Method for Constrained Stochastic Optimization under Heavy-Tailed
   Noise", arXiv:2609.30732, https://arxiv.org/abs/2609.30732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30732.CauchyStep

import PaperLib.Optimization.NonlinearProgramming.MeritFunction

/-!
# Normal–Tangential Contributions and Lyapunov Function Recursion

Formalization of Lemma `lem:normal_tangent_contribution` (`eq:normal_contribution`,
`eq:tangential_contribution`) and Lemma `lem:model_reduction_recursion`
(`equ:local_model_reduction_bound`, `eq:lyapunov_recursion`) of `arXiv:2609.30732`.

## Main declarations

* `Papers.arxiv_2609_30732.normal_tangent_contribution`:
  under `IsRegularity` and penalty parameter `pen > κ_grad_f / Real.sqrt κ₁_G`, there exist
  constants `κ_n > 0` and `κ_t > 0` bounding the normal-step feasibility/objective contribution
  and the tangential-step optimality contribution (`lem:normal_tangent_contribution`).
* `Papers.arxiv_2609_30732.localModelReduction_ge`:
  lower bound on `localModelReduction (gradient prob.f (traj.x k ω))` along `traj.fullStep k ω`
  in terms of `‖kktVector rBar_k c_k‖` (`equ:local_model_reduction_bound`).
* `Papers.arxiv_2609_30732.lyapunov_recursion`:
  one-step Lyapunov descent bound comparing `lyapunovFun prob.f prob.c pen (traj.x (k + 1) ω)` to
  `lyapunovFun prob.f prob.c pen (traj.x k ω)` via `localModelReduction` and true KKT residual
  `‖kktVector (optResidual G_k (gradient prob.f (traj.x k ω))) c_k‖` (`eq:lyapunov_recursion`).

## Source correspondence

* Section 3.2 (`\label{lem:normal_tangent_contribution}`, Appendix C.1):
  `Papers.arxiv_2609_30732.normal_tangent_contribution`.
* Section 3.2 (`\label{lem:model_reduction_recursion}`, Appendix C.2):
  `Papers.arxiv_2609_30732.localModelReduction_ge`,
  `Papers.arxiv_2609_30732.lyapunov_recursion`.

## Formalization Notes

None.
-/

public section

open Matrix MeasureTheory Optimization ProbabilityTheory Set
open scoped Gradient InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2609_30732

section Helpers

private lemma inner_transpose_mulVec_left {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (v : EuclideanSpace ℝ (Fin q)) :
    ⟪(WithLp.toLp 2 (Mᵀ *ᵥ y.ofLp) : EuclideanSpace ℝ (Fin q)), v⟫_ℝ =
      ⟪y, (WithLp.toLp 2 (M *ᵥ v.ofLp) : EuclideanSpace ℝ (Fin p))⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  change v.ofLp ⬝ᵥ (Mᵀ *ᵥ y.ofLp) = (M *ᵥ v.ofLp) ⬝ᵥ y.ofLp
  have hmv : v.ofLp ᵥ* Mᵀ = M *ᵥ v.ofLp := by
    simpa only [Matrix.transpose_transpose] using (Matrix.mulVec_transpose Mᵀ v.ofLp).symm
  rw [dotProduct_mulVec, hmv]

private lemma inner_optResidual_tangent {d m : ℕ} {G : Matrix (Fin m) (Fin d) ℝ}
    {Z : Matrix (Fin d) (Fin (d - m)) ℝ} (hZ : IsNullSpaceBasis G Z)
    (g : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin (d - m))) :
    ⟪optResidual G g, WithLp.toLp 2 (Z *ᵥ u.ofLp)⟫_ℝ =
      ⟪g, WithLp.toLp 2 (Z *ᵥ u.ofLp)⟫_ℝ := by
  have hZt : (WithLp.toLp 2 (Zᵀ *ᵥ (WithLp.toLp 2 (Z *ᵥ u.ofLp) :
      EuclideanSpace ℝ (Fin d)).ofLp) : EuclideanSpace ℝ (Fin (d - m))) = u := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, mulVec_mulVec, hZ.transpose_mul_self, one_mulVec]
  calc ⟪optResidual G g, WithLp.toLp 2 (Z *ᵥ u.ofLp)⟫_ℝ
      = ⟪WithLp.toLp 2 ((Z * Zᵀ) *ᵥ g.ofLp), WithLp.toLp 2 (Z *ᵥ u.ofLp)⟫_ℝ := by
          rw [optResidual_def, hZ.mul_transpose]
    _ = ⟪WithLp.toLp 2 (Z *ᵥ (Zᵀ *ᵥ g.ofLp)), WithLp.toLp 2 (Z *ᵥ u.ofLp)⟫_ℝ := by
          rw [← mulVec_mulVec]
    _ = ⟪WithLp.toLp 2 ((Zᵀ)ᵀ *ᵥ (WithLp.toLp 2 (Zᵀ *ᵥ g.ofLp) :
          EuclideanSpace ℝ (Fin (d - m))).ofLp), WithLp.toLp 2 (Z *ᵥ u.ofLp)⟫_ℝ := by
          rw [Matrix.transpose_transpose, WithLp.ofLp_toLp]
    _ = ⟪(WithLp.toLp 2 (Zᵀ *ᵥ g.ofLp) : EuclideanSpace ℝ (Fin (d - m))),
          (WithLp.toLp 2 (Zᵀ *ᵥ (WithLp.toLp 2 (Z *ᵥ u.ofLp) :
            EuclideanSpace ℝ (Fin d)).ofLp) : EuclideanSpace ℝ (Fin (d - m)))⟫_ℝ :=
          inner_transpose_mulVec_left Zᵀ _ _
    _ = ⟪(WithLp.toLp 2 (Zᵀ *ᵥ g.ofLp) : EuclideanSpace ℝ (Fin (d - m))), u⟫_ℝ := by
          rw [hZt]
    _ = ⟪g, WithLp.toLp 2 (Z *ᵥ u.ofLp)⟫_ℝ :=
          inner_transpose_mulVec_left Z g u

private lemma tangentialSubQuad_eq_inner {d m : ℕ} {G : Matrix (Fin m) (Fin d) ℝ}
    {Z : Matrix (Fin d) (Fin (d - m)) ℝ} (hZ : IsNullSpaceBasis G Z)
    (g w : EuclideanSpace ℝ (Fin d)) (B : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin (d - m))) :
    tangentialSubQuad g B Z w u =
      ⟪optResidual G g, WithLp.toLp 2 (Z *ᵥ u.ofLp)⟫_ℝ +
        ⟪WithLp.toLp 2 (B *ᵥ w.ofLp), WithLp.toLp 2 (Z *ᵥ u.ofLp)⟫_ℝ +
        (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (Z *ᵥ u.ofLp),
          WithLp.toLp 2 (B *ᵥ (WithLp.toLp 2 (Z *ᵥ u.ofLp) :
            EuclideanSpace ℝ (Fin d)).ofLp)⟫_ℝ := by
  let t : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Z *ᵥ u.ofLp)
  rw [tangentialSubQuad_def]
  have hsub := Optimization.quadraticModel_sub_self 0
    (WithLp.toLp 2 (Zᵀ *ᵥ (g + WithLp.toLp 2 (B *ᵥ w.ofLp)).ofLp))
    (Zᵀ * B * Z).toEuclideanLin.toContinuousLinearMap 0 u
  rw [sub_zero, sub_zero] at hsub
  rw [hsub]
  have hlin :
      ⟪(WithLp.toLp 2 (Zᵀ *ᵥ (g + WithLp.toLp 2 (B *ᵥ w.ofLp)).ofLp) :
          EuclideanSpace ℝ (Fin (d - m))), u⟫_ℝ =
        ⟪optResidual G g, t⟫_ℝ + ⟪WithLp.toLp 2 (B *ᵥ w.ofLp), t⟫_ℝ := by
    rw [inner_transpose_mulVec_left Z (g + WithLp.toLp 2 (B *ᵥ w.ofLp)) u, inner_add_left,
      ← inner_optResidual_tangent hZ g u]
  have hquad :
      ⟪u, (Zᵀ * B * Z).toEuclideanLin.toContinuousLinearMap u⟫_ℝ =
        ⟪t, WithLp.toLp 2 (B *ᵥ t.ofLp)⟫_ℝ := by
    have hZBt :
        (Zᵀ * B * Z).toEuclideanLin.toContinuousLinearMap u =
          WithLp.toLp 2 (Zᵀ *ᵥ (WithLp.toLp 2 (B *ᵥ t.ofLp) :
            EuclideanSpace ℝ (Fin d)).ofLp) := by
      apply WithLp.ofLp_injective 2
      change (Zᵀ * B * Z) *ᵥ u.ofLp = Zᵀ *ᵥ (B *ᵥ (Z *ᵥ u.ofLp))
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [hZBt, real_inner_comm, inner_transpose_mulVec_left Z, real_inner_comm]
  rw [hlin, hquad]

end Helpers

section NormalTangential

/-- **Normal and tangential step contributions**:
under `IsRegularity` and `pen > κ_grad_f / Real.sqrt κ₁_G`, there exist constants
`κ_n > 0` and `κ_t > 0` such that for every iteration `k` and sample `ω`,
1. `-⟪∇f(x_k), w_k⟫ + pen * (‖c_k‖ - ‖c_k + G_k Δ̄x_k‖) ≥ κ_n * Δ_k * ‖c_k‖`, and
2. `-⟪∇f(x_k), Z_k u_k⟫ ≥ κ_t * Δ_k * ‖r̄_k‖ - Δ_k * ‖e_k‖ - 3 * κ_B * Δ_k ^ 2`. -/
theorem normal_tangent_contribution {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G pen : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    (hpen : κ_grad_f / Real.sqrt κ₁_G < pen) :
    ∃ κ_n > 0, ∃ κ_t > 0, ∀ (k : ℕ) (ω : Ω),
      -⟪gradient prob.f (traj.x k ω),
          normalStep sched.θ (scheduleRadius sched.Δ₀ sched.a₁ k)
            (jacobianMatrix prob.c (traj.x k ω)) (prob.c (traj.x k ω))⟫_ℝ +
        pen * (‖prob.c (traj.x k ω)‖ -
          ‖prob.c (traj.x k ω) +
            WithLp.toLp 2 (jacobianMatrix prob.c (traj.x k ω) *ᵥ
              (traj.fullStep k ω).ofLp)‖) ≥
          κ_n * scheduleRadius sched.Δ₀ sched.a₁ k * ‖prob.c (traj.x k ω)‖ ∧
      -⟪gradient prob.f (traj.x k ω),
          WithLp.toLp 2 (traj.Z k ω *ᵥ (traj.u k ω).ofLp)⟫_ℝ ≥
        κ_t * scheduleRadius sched.Δ₀ sched.a₁ k *
            ‖optResidual (jacobianMatrix prob.c (traj.x k ω)) (traj.mVec k ω)‖ -
          scheduleRadius sched.Δ₀ sched.a₁ k * ‖traj.trackingError k ω‖ -
          3 * κ_B * scheduleRadius sched.Δ₀ sched.a₁ k ^ 2 := by
  rw [isRegularity_iff] at hreg
  rcases hreg with ⟨_, _, _, _, _, _, _, _, _, hκB, hκc, _, hκ1G, _, hB_le, hc_le, hgf_le, hGram⟩
  let τ : ℝ := pen - κ_grad_f / Real.sqrt κ₁_G
  have hτ : 0 < τ := sub_pos.mpr hpen
  let κ_n : ℝ := τ * min (sched.θ * Real.sqrt κ₁_G / κ_c) (1 / sched.Δ₀)
  have hκn_pos : 0 < κ_n := by
    have h1 : 0 < sched.θ * Real.sqrt κ₁_G / κ_c :=
      div_pos (mul_pos sched.hθ_pos (Real.sqrt_pos.mpr hκ1G)) hκc
    have h2 : 0 < 1 / sched.Δ₀ := div_pos one_pos sched.hΔ₀_pos
    exact mul_pos hτ (lt_min h1 h2)
  let κ_t : ℝ := sched.η * Real.sqrt (1 - sched.θ ^ 2)
  have h1θ : 0 < 1 - sched.θ ^ 2 := by
    nlinarith [sched.hθ_pos, sched.hθ_lt]
  have hκt_pos : 0 < κ_t := mul_pos sched.hη_pos (Real.sqrt_pos.mpr h1θ)
  refine ⟨κ_n, hκn_pos, κ_t, hκt_pos, fun k ω ↦ ?_⟩
  let G_k := jacobianMatrix prob.c (traj.x k ω)
  let c_k := prob.c (traj.x k ω)
  let g_k := gradient prob.f (traj.x k ω)
  let Δ_k := scheduleRadius sched.Δ₀ sched.a₁ k
  let w_k := normalStep sched.θ Δ_k G_k c_k
  let v_k := minNormNormalDir G_k c_k
  let γ_k := relaxationFactor sched.θ Δ_k v_k
  let lam_k := lagrangianMultiplier G_k g_k
  let r_k := optResidual G_k g_k
  let t_k : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (traj.Z k ω *ᵥ (traj.u k ω).ofLp)
  let rBar_k := optResidual G_k (traj.mVec k ω)
  let e_k := traj.trackingError k ω
  let Δt_k := tangentialRadius Δ_k w_k
  have hΔ_pos : 0 < Δ_k := scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k
  have hΔ_le : Δ_k ≤ sched.Δ₀ := scheduleRadius_le sched.hΔ₀_pos sched.ha₁_pos.le k
  have hG_gram : HasGramBounds G_k κ₁_G κ₂_G := hGram k ω
  have hG_inj : Function.Injective G_kᵀ.mulVec :=
    injective_transpose_mulVec_of_hasGramBounds hG_gram
  have hZ := traj.isNullSpaceBasis_Z k ω
  have hw_norm : ‖w_k‖ ≤ Δ_k := by
    have h1 := norm_normalStep_le sched.hθ_pos hΔ_pos G_k c_k
    nlinarith [sched.hθ_lt]
  have hΔt_bounds := tangentialRadius_bounds sched.hθ_pos sched.hθ_lt hΔ_pos G_k c_k
  have hΔt_nn : 0 ≤ Δt_k := by
    have h1 : 0 ≤ Real.sqrt (1 - sched.θ ^ 2) * Δ_k :=
      mul_nonneg (Real.sqrt_nonneg _) hΔ_pos.le
    linarith [hΔt_bounds.1]
  have hcd := traj.isFractionalCauchyDecrease_u k ω
  have hu_norm : ‖traj.u k ω‖ ≤ Δt_k := ((isFractionalCauchyDecrease_iff).mp hcd).1
  have ht_norm : ‖t_k‖ ≤ Δ_k := by
    change ‖(WithLp.toLp 2 (traj.Z k ω *ᵥ (traj.u k ω).ofLp) : EuclideanSpace ℝ (Fin d))‖ ≤ Δ_k
    rw [hZ.norm_mulVec_toLp]
    exact hu_norm.trans hΔt_bounds.2
  constructor
  · have hc_red :
        ‖c_k + WithLp.toLp 2 (G_k *ᵥ (traj.fullStep k ω).ofLp)‖ - ‖c_k‖ = -(γ_k * ‖c_k‖) := by
      rw [traj.fullStep_def]
      simpa only [neg_mul] using
        norm_add_mulVec_fullStep_sub_norm_eq sched.hθ_pos hΔ_pos hG_inj hZ c_k (traj.u k ω)
    have hr_orth : ⟪r_k, w_k⟫_ℝ = 0 := by
      have hGr : G_k *ᵥ r_k.ofLp = 0 := by
        dsimp only [r_k]
        rw [optResidual_def, WithLp.ofLp_toLp, mulVec_mulVec, mul_kerProjector, zero_mulVec]
      dsimp only [w_k, v_k]
      rw [normalStep_def, real_inner_smul_right, minNormNormalDir_def,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      have hdot :
          (WithLp.toLp 2 (-((G_kᵀ * (G_k * G_kᵀ)⁻¹) *ᵥ c_k.ofLp)) :
              EuclideanSpace ℝ (Fin d)).ofLp ⬝ᵥ r_k.ofLp = 0 := by
        rw [WithLp.ofLp_toLp, neg_dotProduct, ← mulVec_mulVec, mulVec_transpose,
          ← dotProduct_mulVec, hGr, dotProduct_zero, neg_zero]
      rw [hdot, mul_zero]
    have hg_eq : g_k = r_k - WithLp.toLp 2 (G_kᵀ *ᵥ lam_k.ofLp) := by
      have h := optResidual_eq_add_transpose_mul_lagrangianMultiplier hG_inj g_k
      exact eq_sub_of_add_eq h.symm
    have hgw : ⟪g_k, w_k⟫_ℝ = γ_k * ⟪lam_k, c_k⟫_ℝ := by
      have hGw : WithLp.toLp 2 (G_k *ᵥ w_k.ofLp) = -γ_k • c_k :=
        mulVec_normalStep sched.θ Δ_k hG_inj c_k
      calc ⟪g_k, w_k⟫_ℝ
          = ⟪r_k, w_k⟫_ℝ - ⟪WithLp.toLp 2 (G_kᵀ *ᵥ lam_k.ofLp), w_k⟫_ℝ := by
              rw [hg_eq, inner_sub_left]
        _ = 0 - ⟪lam_k, WithLp.toLp 2 (G_k *ᵥ w_k.ofLp)⟫_ℝ := by
              rw [hr_orth, inner_transpose_mulVec_left G_k lam_k w_k]
        _ = -⟪lam_k, -γ_k • c_k⟫_ℝ := by rw [zero_sub, hGw]
        _ = γ_k * ⟪lam_k, c_k⟫_ℝ := by
              rw [neg_smul, inner_neg_right, neg_neg, real_inner_smul_right]
    have hlam_norm : ‖lam_k‖ ≤ κ_grad_f / Real.sqrt κ₁_G := by
      calc ‖lam_k‖ ≤ (Real.sqrt κ₁_G)⁻¹ * ‖g_k‖ := norm_lagrangianMultiplier_le hG_gram g_k
        _ ≤ (Real.sqrt κ₁_G)⁻¹ * κ_grad_f :=
            mul_le_mul_of_nonneg_left (hgf_le k ω) (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = κ_grad_f / Real.sqrt κ₁_G := by rw [div_eq_inv_mul, mul_comm]
    have hlamc : ⟪lam_k, c_k⟫_ℝ ≤ (κ_grad_f / Real.sqrt κ₁_G) * ‖c_k‖ :=
      (real_inner_le_norm lam_k c_k).trans (mul_le_mul_of_nonneg_right hlam_norm (norm_nonneg c_k))
    have hγ_nn : 0 ≤ γ_k := (relaxationFactor_pos_and_le_one sched.hθ_pos hΔ_pos v_k).1.le
    have hlhs_ge :
        γ_k * τ * ‖c_k‖ ≤
          -⟪g_k, w_k⟫_ℝ +
            pen * (‖c_k‖ - ‖c_k + WithLp.toLp 2 (G_k *ᵥ (traj.fullStep k ω).ofLp)‖) := by
      have hdiff :
          ‖c_k‖ - ‖c_k + WithLp.toLp 2 (G_k *ᵥ (traj.fullStep k ω).ofLp)‖ = γ_k * ‖c_k‖ := by
        linarith [hc_red]
      rw [hgw, hdiff]
      have hmul : γ_k * (κ_grad_f / Real.sqrt κ₁_G * ‖c_k‖) ≥ γ_k * ⟪lam_k, c_k⟫_ℝ :=
        mul_le_mul_of_nonneg_left hlamc hγ_nn
      dsimp only [τ]
      linarith
    have hv_norm : ‖v_k‖ ≤ κ_c / Real.sqrt κ₁_G := by
      calc ‖v_k‖ = ‖(WithLp.toLp 2 ((G_kᵀ * (G_k * G_kᵀ)⁻¹) *ᵥ c_k.ofLp) :
            EuclideanSpace ℝ (Fin d))‖ := by
            rw [show v_k = WithLp.toLp 2 (-((G_kᵀ * (G_k * G_kᵀ)⁻¹) *ᵥ c_k.ofLp)) from
              minNormNormalDir_def G_k c_k,
              show (WithLp.toLp 2 (-((G_kᵀ * (G_k * G_kᵀ)⁻¹) *ᵥ c_k.ofLp)) :
                EuclideanSpace ℝ (Fin d)) =
                -(WithLp.toLp 2 ((G_kᵀ * (G_k * G_kᵀ)⁻¹) *ᵥ c_k.ofLp)) from rfl,
              norm_neg]
        _ ≤ (Real.sqrt κ₁_G)⁻¹ * ‖c_k‖ := norm_transpose_mul_inv_mul_toLp_le hG_gram c_k
        _ ≤ (Real.sqrt κ₁_G)⁻¹ * κ_c :=
            mul_le_mul_of_nonneg_left (hc_le k ω) (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = κ_c / Real.sqrt κ₁_G := by rw [div_eq_inv_mul, mul_comm]
    have hγ_lower : min (sched.θ * Real.sqrt κ₁_G / κ_c) (1 / sched.Δ₀) * Δ_k ≤ γ_k := by
      dsimp only [γ_k]
      rw [relaxationFactor_def]
      split_ifs with hv0
      · calc min (sched.θ * Real.sqrt κ₁_G / κ_c) (1 / sched.Δ₀) * Δ_k
            ≤ (1 / sched.Δ₀) * Δ_k := mul_le_mul_of_nonneg_right (min_le_right _ _) hΔ_pos.le
          _ ≤ (1 / sched.Δ₀) * sched.Δ₀ :=
              mul_le_mul_of_nonneg_left hΔ_le (div_nonneg zero_le_one sched.hΔ₀_pos.le)
          _ = 1 := div_mul_cancel₀ 1 sched.hΔ₀_pos.ne'
      · have hv_pos : 0 < ‖v_k‖ := norm_pos_iff.mpr hv0
        rcases le_or_gt (sched.θ * Δ_k / ‖v_k‖) 1 with hmin | hmin
        · rw [min_eq_left hmin]
          have h1 : sched.θ * Real.sqrt κ₁_G / κ_c ≤ sched.θ / ‖v_k‖ := by
            calc sched.θ * Real.sqrt κ₁_G / κ_c
                = sched.θ / (κ_c / Real.sqrt κ₁_G) := by
                  field_simp [hκc.ne', (Real.sqrt_pos.mpr hκ1G).ne']
              _ ≤ sched.θ / ‖v_k‖ :=
                  div_le_div_of_nonneg_left sched.hθ_pos.le hv_pos hv_norm
          calc min (sched.θ * Real.sqrt κ₁_G / κ_c) (1 / sched.Δ₀) * Δ_k
              ≤ (sched.θ * Real.sqrt κ₁_G / κ_c) * Δ_k :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) hΔ_pos.le
            _ ≤ (sched.θ / ‖v_k‖) * Δ_k := mul_le_mul_of_nonneg_right h1 hΔ_pos.le
            _ = sched.θ * Δ_k / ‖v_k‖ := by ring
        · rw [min_eq_right hmin.le]
          calc min (sched.θ * Real.sqrt κ₁_G / κ_c) (1 / sched.Δ₀) * Δ_k
              ≤ (1 / sched.Δ₀) * Δ_k := mul_le_mul_of_nonneg_right (min_le_right _ _) hΔ_pos.le
            _ ≤ (1 / sched.Δ₀) * sched.Δ₀ :=
              mul_le_mul_of_nonneg_left hΔ_le (div_nonneg zero_le_one sched.hΔ₀_pos.le)
            _ = 1 := div_mul_cancel₀ 1 sched.hΔ₀_pos.ne'
    have hstep1 : κ_n * Δ_k * ‖c_k‖ ≤ γ_k * τ * ‖c_k‖ := by
      have heq : κ_n * Δ_k =
          (min (sched.θ * Real.sqrt κ₁_G / κ_c) (1 / sched.Δ₀) * Δ_k) * τ := by
        dsimp only [κ_n]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hγ_lower hτ.le) (norm_nonneg c_k)
    exact hstep1.trans hlhs_ge
  · have hq_cp :=
      tangentialSubQuad_cauchyPoint_le_optResidual (traj.mVec k ω) (traj.B k ω) hZ w_k hΔt_nn
    rw [tangentialSubQuad_zero, sub_zero] at hq_cp
    have hq_u := ((isFractionalCauchyDecrease_iff).mp hcd).2
    have hq_bound :
        tangentialSubQuad (traj.mVec k ω) (traj.B k ω) (traj.Z k ω) w_k (traj.u k ω) ≤
          sched.η * (-‖rBar_k + WithLp.toLp 2 (kerProjector G_k *ᵥ (traj.B k ω *ᵥ w_k.ofLp))‖ *
            Δt_k + (1 / 2 : ℝ) * ‖traj.B k ω‖ * Δt_k ^ 2) :=
      hq_u.trans (mul_le_mul_of_nonneg_left hq_cp sched.hη_pos.le)
    have hq_expand :=
      tangentialSubQuad_eq_inner hZ (traj.mVec k ω) w_k (traj.B k ω) (traj.u k ω)
    have hBw_abs : |⟪WithLp.toLp 2 (traj.B k ω *ᵥ w_k.ofLp), t_k⟫_ℝ| ≤ κ_B * Δ_k ^ 2 := by
      calc |⟪WithLp.toLp 2 (traj.B k ω *ᵥ w_k.ofLp), t_k⟫_ℝ|
          ≤ ‖(WithLp.toLp 2 (traj.B k ω *ᵥ w_k.ofLp) : EuclideanSpace ℝ (Fin d))‖ * ‖t_k‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (‖traj.B k ω‖ * ‖w_k‖) * ‖t_k‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mulVec _ _) (norm_nonneg _)
        _ ≤ (κ_B * Δ_k) * Δ_k :=
            mul_le_mul (mul_le_mul (hB_le k ω) hw_norm (norm_nonneg _) hκB.le)
              ht_norm (norm_nonneg _) (mul_nonneg hκB.le hΔ_pos.le)
        _ = κ_B * Δ_k ^ 2 := by ring
    have htBt_abs :
        |(1 / 2 : ℝ) * ⟪t_k, WithLp.toLp 2 (traj.B k ω *ᵥ t_k.ofLp)⟫_ℝ| ≤
          (1 / 2 : ℝ) * κ_B * Δ_k ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc (1 / 2 : ℝ) * |⟪t_k, WithLp.toLp 2 (traj.B k ω *ᵥ t_k.ofLp)⟫_ℝ|
          ≤ (1 / 2 : ℝ) *
              (‖t_k‖ * ‖(WithLp.toLp 2 (traj.B k ω *ᵥ t_k.ofLp) : EuclideanSpace ℝ (Fin d))‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (‖t_k‖ * (‖traj.B k ω‖ * ‖t_k‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec _ _) (norm_nonneg _))
              (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (Δ_k * (κ_B * Δ_k)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul ht_norm
              (mul_le_mul (hB_le k ω) ht_norm (norm_nonneg _) hκB.le)
              (by positivity) hΔ_pos.le) (by norm_num)
        _ = (1 / 2 : ℝ) * κ_B * Δ_k ^ 2 := by ring
    have hηB :
        sched.η * ((1 / 2 : ℝ) * ‖traj.B k ω‖ * Δt_k ^ 2) ≤ (1 / 2 : ℝ) * κ_B * Δ_k ^ 2 := by
      have hΔt_sq : Δt_k ^ 2 ≤ Δ_k ^ 2 :=
        (sq_le_sq₀ hΔt_nn hΔ_pos.le).mpr hΔt_bounds.2
      have h1 : (1 / 2 : ℝ) * ‖traj.B k ω‖ * Δt_k ^ 2 ≤ (1 / 2 : ℝ) * κ_B * Δ_k ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hB_le k ω) (by norm_num)) hΔt_sq
          (sq_nonneg _) (by positivity)
      calc sched.η * ((1 / 2 : ℝ) * ‖traj.B k ω‖ * Δt_k ^ 2)
          ≤ 1 * ((1 / 2 : ℝ) * κ_B * Δ_k ^ 2) :=
            mul_le_mul sched.hη_le h1 (by positivity) zero_le_one
        _ = (1 / 2 : ℝ) * κ_B * Δ_k ^ 2 := one_mul _
    have hPBw :
        ‖(WithLp.toLp 2 (kerProjector G_k *ᵥ (traj.B k ω *ᵥ w_k.ofLp)) :
            EuclideanSpace ℝ (Fin d))‖ ≤ κ_B * Δ_k := by
      calc ‖(WithLp.toLp 2 (kerProjector G_k *ᵥ (traj.B k ω *ᵥ w_k.ofLp)) :
              EuclideanSpace ℝ (Fin d))‖
          = ‖(WithLp.toLp 2 (kerProjector G_k *ᵥ
              (WithLp.toLp 2 (traj.B k ω *ᵥ w_k.ofLp) : EuclideanSpace ℝ (Fin d)).ofLp) :
              EuclideanSpace ℝ (Fin d))‖ := rfl
        _ ≤ ‖kerProjector G_k‖ *
              ‖(WithLp.toLp 2 (traj.B k ω *ᵥ w_k.ofLp) : EuclideanSpace ℝ (Fin d))‖ :=
            Matrix.l2_opNorm_mulVec _ _
        _ ≤ 1 * (‖traj.B k ω‖ * ‖w_k‖) :=
            mul_le_mul (l2_opNorm_kerProjector_le_one G_k)
              (Matrix.l2_opNorm_mulVec _ _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (κ_B * Δ_k) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hB_le k ω) hw_norm (norm_nonneg _) hκB.le) zero_le_one
        _ = κ_B * Δ_k := one_mul _
    have hrBar_tri :
        ‖rBar_k‖ - κ_B * Δ_k ≤
          ‖rBar_k + WithLp.toLp 2 (kerProjector G_k *ᵥ (traj.B k ω *ᵥ w_k.ofLp))‖ := by
      have h1 := norm_add_le
        (rBar_k + WithLp.toLp 2 (kerProjector G_k *ᵥ (traj.B k ω *ᵥ w_k.ofLp)))
        (-WithLp.toLp 2 (kerProjector G_k *ᵥ (traj.B k ω *ᵥ w_k.ofLp)))
      rw [add_neg_cancel_right, norm_neg] at h1
      linarith
    have hrBart : ⟪rBar_k, t_k⟫_ℝ ≤ -(κ_t * Δ_k * ‖rBar_k‖) + 3 * κ_B * Δ_k ^ 2 := by
      have hbase :
          ⟪rBar_k, t_k⟫_ℝ ≤
            -(sched.η * ‖rBar_k + WithLp.toLp 2 (kerProjector G_k *ᵥ (traj.B k ω *ᵥ w_k.ofLp))‖ *
                Δt_k) +
              2 * κ_B * Δ_k ^ 2 := by
        have hlow1 : -(κ_B * Δ_k ^ 2) ≤ ⟪WithLp.toLp 2 (traj.B k ω *ᵥ w_k.ofLp), t_k⟫_ℝ :=
          (abs_le.mp hBw_abs).1
        have hlow2 : -((1 / 2 : ℝ) * κ_B * Δ_k ^ 2) ≤
            (1 / 2 : ℝ) * ⟪t_k, WithLp.toLp 2 (traj.B k ω *ᵥ t_k.ofLp)⟫_ℝ :=
          (abs_le.mp htBt_abs).1
        rw [hq_expand] at hq_bound
        linarith
      have hηΔ : sched.η * (‖rBar_k‖ - κ_B * Δ_k) * Δt_k ≤
          sched.η * ‖rBar_k + WithLp.toLp 2 (kerProjector G_k *ᵥ (traj.B k ω *ᵥ w_k.ofLp))‖ *
            Δt_k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrBar_tri sched.hη_pos.le) hΔt_nn
      have hηΔt : κ_t * Δ_k * ‖rBar_k‖ ≤ sched.η * ‖rBar_k‖ * Δt_k := by
        have heq : κ_t * Δ_k * ‖rBar_k‖ =
            sched.η * ‖rBar_k‖ * (Real.sqrt (1 - sched.θ ^ 2) * Δ_k) := by
          dsimp only [κ_t]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hΔt_bounds.1 (mul_nonneg sched.hη_pos.le (norm_nonneg _))
      have hηκ : sched.η * (κ_B * Δ_k) * Δt_k ≤ κ_B * Δ_k ^ 2 := by
        calc sched.η * (κ_B * Δ_k) * Δt_k ≤ 1 * (κ_B * Δ_k) * Δ_k :=
              mul_le_mul (mul_le_mul_of_nonneg_right sched.hη_le (mul_nonneg hκB.le hΔ_pos.le))
                hΔt_bounds.2 hΔt_nn (mul_nonneg zero_le_one (mul_nonneg hκB.le hΔ_pos.le))
          _ = κ_B * Δ_k ^ 2 := by ring
      linarith
    have het : -(Δ_k * ‖e_k‖) ≤ ⟪e_k, t_k⟫_ℝ := by
      have h1 : |⟪e_k, t_k⟫_ℝ| ≤ Δ_k * ‖e_k‖ := by
        calc |⟪e_k, t_k⟫_ℝ| ≤ ‖e_k‖ * ‖t_k‖ := abs_real_inner_le_norm e_k t_k
          _ ≤ ‖e_k‖ * Δ_k := mul_le_mul_of_nonneg_left ht_norm (norm_nonneg e_k)
          _ = Δ_k * ‖e_k‖ := mul_comm _ _
      exact (abs_le.mp h1).1
    have hgt_eq : ⟪g_k, t_k⟫_ℝ = ⟪rBar_k, t_k⟫_ℝ - ⟪e_k, t_k⟫_ℝ := by
      have hg_sub : g_k = traj.mVec k ω - e_k := by
        dsimp only [e_k]
        rw [traj.trackingError_def, sub_sub_cancel]
      calc ⟪g_k, t_k⟫_ℝ = ⟪traj.mVec k ω - e_k, t_k⟫_ℝ := by rw [hg_sub]
        _ = ⟪traj.mVec k ω, t_k⟫_ℝ - ⟪e_k, t_k⟫_ℝ := inner_sub_left _ _ _
        _ = ⟪rBar_k, t_k⟫_ℝ - ⟪e_k, t_k⟫_ℝ := by rw [inner_optResidual_tangent hZ]
    change -⟪g_k, t_k⟫_ℝ ≥ κ_t * Δ_k * ‖rBar_k‖ - Δ_k * ‖e_k‖ - 3 * κ_B * Δ_k ^ 2
    linarith [hrBart, het, hgt_eq]

end NormalTangential

section ModelReductionAndLyapunov

/-- **Local model reduction lower bound**:
under `IsRegularity` and `pen > κ_grad_f / Real.sqrt κ₁_G`, there exists `κ_l > 0` such that
`localModelReduction (∇f_k) c_k G_k pen (fullStep k ω) ≥
κ_l * Δ_k * ‖kktVector rBar_k c_k‖ - Δ_k * ‖e_k‖ - 3 * κ_B * Δ_k ^ 2`. -/
theorem localModelReduction_ge {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G pen : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    (hpen : κ_grad_f / Real.sqrt κ₁_G < pen) :
    ∃ κ_l > 0, ∀ (k : ℕ) (ω : Ω),
      localModelReduction (gradient prob.f (traj.x k ω)) (prob.c (traj.x k ω))
          (jacobianMatrix prob.c (traj.x k ω)) pen (traj.fullStep k ω) ≥
        κ_l * scheduleRadius sched.Δ₀ sched.a₁ k *
            ‖kktVector (optResidual (jacobianMatrix prob.c (traj.x k ω)) (traj.mVec k ω))
              (prob.c (traj.x k ω))‖ -
          scheduleRadius sched.Δ₀ sched.a₁ k * ‖traj.trackingError k ω‖ -
          3 * κ_B * scheduleRadius sched.Δ₀ sched.a₁ k ^ 2 := by
  obtain ⟨κ_n, hκn, κ_t, hκt, hnt⟩ := normal_tangent_contribution traj hreg hpen
  let κ_l : ℝ := min κ_n κ_t
  refine ⟨κ_l, lt_min hκn hκt, fun k ω ↦ ?_⟩
  obtain ⟨hn_le, ht_le⟩ := hnt k ω
  let G_k := jacobianMatrix prob.c (traj.x k ω)
  let c_k := prob.c (traj.x k ω)
  let Δ_k := scheduleRadius sched.Δ₀ sched.a₁ k
  let w_k := normalStep sched.θ Δ_k G_k c_k
  let t_k : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (traj.Z k ω *ᵥ (traj.u k ω).ofLp)
  let rBar_k := optResidual G_k (traj.mVec k ω)
  have hΔ_nn : 0 ≤ Δ_k := (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le
  have hsplit : traj.fullStep k ω = w_k + t_k := traj.fullStep_def k ω
  have hmod :
      localModelReduction (gradient prob.f (traj.x k ω)) c_k G_k pen (traj.fullStep k ω) =
        (-⟪gradient prob.f (traj.x k ω), w_k⟫_ℝ +
          pen * (‖c_k‖ - ‖c_k + WithLp.toLp 2 (G_k *ᵥ (traj.fullStep k ω).ofLp)‖)) +
          -⟪gradient prob.f (traj.x k ω), t_k⟫_ℝ := by
    rw [localModelReduction_def, hsplit, inner_add_right]
    dsimp only [w_k, t_k, G_k, c_k, Δ_k]
    rw [← traj.fullStep_def k ω]
    ring
  have hkkt := norm_kktVector_le_add rBar_k c_k
  have hcomb : κ_l * Δ_k * ‖kktVector rBar_k c_k‖ ≤ κ_n * Δ_k * ‖c_k‖ + κ_t * Δ_k * ‖rBar_k‖ := by
    have h1 : κ_l * Δ_k * ‖kktVector rBar_k c_k‖ ≤ κ_l * Δ_k * (‖rBar_k‖ + ‖c_k‖) :=
      mul_le_mul_of_nonneg_left hkkt (mul_nonneg (lt_min hκn hκt).le hΔ_nn)
    have h2 : κ_l * Δ_k * ‖rBar_k‖ ≤ κ_t * Δ_k * ‖rBar_k‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hΔ_nn)
        (norm_nonneg _)
    have h3 : κ_l * Δ_k * ‖c_k‖ ≤ κ_n * Δ_k * ‖c_k‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hΔ_nn)
        (norm_nonneg _)
    linarith
  rw [hmod]
  linarith

/-- **One-step Lyapunov descent recursion**:
under `IsRegularity` and `pen > κ_grad_f / Real.sqrt κ₁_G`, there exist constants
`κ_φ₁, κ_φ₂, κ_φ₃ > 0` such that for every `k : ℕ` and `ω : Ω`,
1. `lyapunovFun prob.f prob.c pen (traj.x (k + 1) ω) - lyapunovFun prob.f prob.c pen (traj.x k ω) ≤
    -localModelReduction (gradient prob.f (traj.x k ω)) c_k G_k pen (traj.fullStep k ω) +
      ((L_grad_f + pen * L_G) / 2) * Δ_k ^ 2`, and
2. `lyapunovFun prob.f prob.c pen (traj.x (k + 1) ω) - lyapunovFun prob.f prob.c pen (traj.x k ω) ≤
    -(κ_φ₁ * Δ_k * ‖kktVector r_k c_k‖) + κ_φ₂ * Δ_k * ‖e_k‖ + κ_φ₃ * Δ_k ^ 2`. -/
theorem lyapunov_recursion {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ)
    {S : Set (EuclideanSpace ℝ (Fin d))} {fInf : ℝ} {L_grad_f L_G : ℝ≥0}
    {κ_B κ_c κ_grad_f κ₁_G κ₂_G pen : ℝ}
    (hreg : IsRegularity traj S fInf L_grad_f L_G κ_B κ_c κ_grad_f κ₁_G κ₂_G)
    (hpen : κ_grad_f / Real.sqrt κ₁_G < pen) :
    ∃ κ_φ₁ > 0, ∃ κ_φ₂ > 0, ∃ κ_φ₃ > 0, ∀ (k : ℕ) (ω : Ω),
      lyapunovFun prob.f prob.c pen (traj.x (k + 1) ω) -
          lyapunovFun prob.f prob.c pen (traj.x k ω) ≤
        -localModelReduction (gradient prob.f (traj.x k ω)) (prob.c (traj.x k ω))
            (jacobianMatrix prob.c (traj.x k ω)) pen (traj.fullStep k ω) +
          ((L_grad_f : ℝ) + pen * (L_G : ℝ)) / 2 *
            scheduleRadius sched.Δ₀ sched.a₁ k ^ 2 ∧
      lyapunovFun prob.f prob.c pen (traj.x (k + 1) ω) -
          lyapunovFun prob.f prob.c pen (traj.x k ω) ≤
        -(κ_φ₁ * scheduleRadius sched.Δ₀ sched.a₁ k *
            ‖kktVector
              (optResidual (jacobianMatrix prob.c (traj.x k ω))
                (gradient prob.f (traj.x k ω)))
              (prob.c (traj.x k ω))‖) +
          κ_φ₂ * scheduleRadius sched.Δ₀ sched.a₁ k * ‖traj.trackingError k ω‖ +
          κ_φ₃ * scheduleRadius sched.Δ₀ sched.a₁ k ^ 2 := by
  obtain ⟨κ_l, hκl, hmod_ge⟩ := localModelReduction_ge traj hreg hpen
  rw [isRegularity_iff] at hreg
  rcases hreg with ⟨_, hS_conv, hxS, hf_diff, _, _, hf_lip, hc_diff, hc_lip, hκB, _, hκgf, hκ1G,
    _, _, _, _, _⟩
  have hpen_pos : 0 < pen :=
    (div_pos hκgf (Real.sqrt_pos.mpr hκ1G)).trans hpen
  let κ_φ₁ : ℝ := κ_l
  let κ_φ₂ : ℝ := 1 + κ_l
  let κ_φ₃ : ℝ := 3 * κ_B + ((L_grad_f : ℝ) + pen * (L_G : ℝ)) / 2
  have hκφ₂ : 0 < κ_φ₂ := by linarith
  have hκφ₃ : 0 < κ_φ₃ := by positivity
  refine ⟨κ_φ₁, hκl, κ_φ₂, hκφ₂, κ_φ₃, hκφ₃, fun k ω ↦ ?_⟩
  let x_k := traj.x k ω
  let dx_k := traj.fullStep k ω
  let G_k := jacobianMatrix prob.c x_k
  let c_k := prob.c x_k
  let Δ_k := scheduleRadius sched.Δ₀ sched.a₁ k
  have hx_succ : traj.x (k + 1) ω = x_k + (1 : ℝ) • dx_k := by
    rw [one_smul, traj.x_succ]
    dsimp only [x_k, dx_k]
    rw [traj.fullStep_def]
    abel
  have hdx_norm : ‖dx_k‖ ≤ Δ_k := traj.norm_fullStep_le k ω
  have hdx_sq : ‖dx_k‖ ^ 2 ≤ Δ_k ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le).mpr hdx_norm
  have hf_tay := Optimization.descent_lemma_of_lipschitzOnWith_gradient hS_conv zero_le_one
    (hxS k ω) (hx_succ ▸ hxS (k + 1) ω) hf_diff hf_lip
  rw [← hx_succ, one_mul, one_pow, mul_one] at hf_tay
  have hc_tay := Optimization.norm_sub_fderiv_le_of_lipschitzOnWith_fderiv hS_conv zero_le_one
    (hxS k ω) (hx_succ ▸ hxS (k + 1) ω) hc_diff hc_lip
  rw [← hx_succ, one_smul, one_pow, mul_one, ← jacobianMatrix_mulVec_toLp prob.c x_k dx_k] at hc_tay
  have hc_norm :
      ‖prob.c (traj.x (k + 1) ω)‖ ≤
        ‖c_k + WithLp.toLp 2 (G_k *ᵥ dx_k.ofLp)‖ + ((L_G : ℝ) / 2) * Δ_k ^ 2 := by
    have htri := norm_add_le
      (prob.c (traj.x (k + 1) ω) - c_k - WithLp.toLp 2 (G_k *ᵥ dx_k.ofLp))
      (c_k + WithLp.toLp 2 (G_k *ᵥ dx_k.ofLp))
    have hsum :
        prob.c (traj.x (k + 1) ω) - c_k - WithLp.toLp 2 (G_k *ᵥ dx_k.ofLp) +
            (c_k + WithLp.toLp 2 (G_k *ᵥ dx_k.ofLp)) =
          prob.c (traj.x (k + 1) ω) := by abel
    rw [hsum] at htri
    have hL : ((L_G : ℝ) / 2) * ‖dx_k‖ ^ 2 ≤ ((L_G : ℝ) / 2) * Δ_k ^ 2 :=
      mul_le_mul_of_nonneg_left hdx_sq (by positivity)
    linarith
  have hf_norm :
      prob.f (traj.x (k + 1) ω) ≤
        prob.f x_k + ⟪gradient prob.f x_k, dx_k⟫_ℝ + ((L_grad_f : ℝ) / 2) * Δ_k ^ 2 := by
    have hL : ((L_grad_f : ℝ) / 2) * ‖dx_k‖ ^ 2 ≤ ((L_grad_f : ℝ) / 2) * Δ_k ^ 2 :=
      mul_le_mul_of_nonneg_left hdx_sq (by positivity)
    linarith
  have hfirst :
      lyapunovFun prob.f prob.c pen (traj.x (k + 1) ω) - lyapunovFun prob.f prob.c pen x_k ≤
        -localModelReduction (gradient prob.f x_k) c_k G_k pen dx_k +
          ((L_grad_f : ℝ) + pen * (L_G : ℝ)) / 2 * Δ_k ^ 2 := by
    rw [lyapunovFun_def, lyapunovFun_def, localModelReduction_def]
    have hpen_c : pen * ‖prob.c (traj.x (k + 1) ω)‖ ≤
        pen * (‖c_k + WithLp.toLp 2 (G_k *ᵥ dx_k.ofLp)‖ + ((L_G : ℝ) / 2) * Δ_k ^ 2) :=
      mul_le_mul_of_nonneg_left hc_norm hpen_pos.le
    linarith
  refine ⟨hfirst, ?_⟩
  let r_k := optResidual G_k (gradient prob.f x_k)
  let rBar_k := optResidual G_k (traj.mVec k ω)
  let e_k := traj.trackingError k ω
  have hr_diff : r_k - rBar_k = -WithLp.toLp 2 (kerProjector G_k *ᵥ e_k.ofLp) := by
    apply WithLp.ofLp_injective 2
    dsimp only [r_k, rBar_k, e_k, x_k]
    rw [optResidual_def, optResidual_def, traj.trackingError_def]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_neg, mulVec_sub, neg_sub]
  have hkkt_sub :
      ‖kktVector r_k c_k‖ - ‖kktVector rBar_k c_k‖ ≤ ‖e_k‖ := by
    have hdiff_kkt : kktVector r_k c_k - kktVector rBar_k c_k = kktVector (r_k - rBar_k) 0 := by
      apply WithLp.ofLp_injective 2
      rw [WithLp.ofLp_sub, kktVector_def, kktVector_def, kktVector_def]
      ext <;> simp
    have hnorm_kkt :
        ‖kktVector (r_k - rBar_k) (0 : EuclideanSpace ℝ (Fin m))‖ = ‖r_k - rBar_k‖ := by
      rw [kktVector_def, WithLp.prod_norm_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq (norm_nonneg _)]
    have htri :
        ‖kktVector r_k c_k‖ ≤
          ‖kktVector rBar_k c_k‖ + ‖kktVector (r_k - rBar_k) (0 : EuclideanSpace ℝ (Fin m))‖ := by
      have h := norm_add_le (kktVector rBar_k c_k) (kktVector r_k c_k - kktVector rBar_k c_k)
      rwa [add_sub_cancel, hdiff_kkt] at h
    have hPe : ‖r_k - rBar_k‖ ≤ ‖e_k‖ := by
      rw [hr_diff, norm_neg]
      calc ‖(WithLp.toLp 2 (kerProjector G_k *ᵥ e_k.ofLp) : EuclideanSpace ℝ (Fin d))‖
          ≤ ‖kerProjector G_k‖ * ‖e_k‖ := Matrix.l2_opNorm_mulVec _ _
        _ ≤ 1 * ‖e_k‖ := mul_le_mul_of_nonneg_right (l2_opNorm_kerProjector_le_one G_k)
            (norm_nonneg _)
        _ = ‖e_k‖ := one_mul _
    linarith [hnorm_kkt]
  have hkl_kkt : κ_l * Δ_k * ‖kktVector r_k c_k‖ - κ_l * Δ_k * ‖e_k‖ ≤
      κ_l * Δ_k * ‖kktVector rBar_k c_k‖ := by
    have hΔ_nn : 0 ≤ Δ_k := (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le
    have hmul := mul_le_mul_of_nonneg_left hkkt_sub (mul_nonneg hκl.le hΔ_nn)
    linarith
  have hmod := hmod_ge k ω
  dsimp only [κ_φ₁, κ_φ₂, κ_φ₃]
  linarith

end ModelReductionAndLyapunov

end Papers.arxiv_2609_30732
