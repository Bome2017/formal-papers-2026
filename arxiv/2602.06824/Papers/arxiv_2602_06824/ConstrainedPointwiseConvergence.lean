/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Mohamad Fakhouri, "RanSOM:
   Second-Order Momentum with Randomized Scaling for Constrained and Unconstrained
   Optimization", arXiv:2602.06824 (v3), https://arxiv.org/abs/2602.06824v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06824.PointwiseErrorRecursion
public import Papers.arxiv_2602_06824.TuningAndRestarts
import Papers.arxiv_2602_06824.PointwiseConvergence

/-!
# Pointwise `(L₀, L₁)` Constrained Convergence Rates for RanSOM-B

Formalizes the appendix master theorem, tuning regime, simplified bound, and main-text convergence
theorem for constrained **RanSOM-B** over compact convex domains under standard Lean axioms
(`arXiv:2602.06824v3`).

## Main declarations

- **Constrained RanSOM-B**:
  `ransomb_pointwise_convergence_master`, `ransomb_pointwise_convergence_tuned`,
  `ransomb_simplified_convergence`, `ransomb_main_convergence`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_06824

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

/-! ### Private constrained noise-scale and integrability helpers -/

section PrivateConstrainedHelpers

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma convBSigmaG_zero_one_le {p σg : ℝ} (hp1 : 1 < p) (hσg : 0 ≤ σg) (Gc : ℝ) :
    convBSigmaG p σg 0 Gc 1 ≤ 8 * σg := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  rw [convBSigmaG_def, Nat.cast_one, Real.one_rpow, mul_one, Real.zero_rpow hp0.ne', zero_mul,
    add_zero, one_div, Real.rpow_rpow_inv hσg hp0.ne', ← one_div]
  exact div_le_self (mul_nonneg (by norm_num) hσg) (Real.one_le_rpow hp1.le (by positivity))

private lemma convBSigmaH_zero_one_le {κ D L₀ σh q : ℝ} (hκ : 0 ≤ κ) (hD : 0 ≤ D)
    (hL₀ : 0 ≤ L₀) (hσh : 0 ≤ σh) (hq1 : 1 < q) (Gc : ℝ) :
    convBSigmaH κ D L₀ 0 σh 0 Gc q 1 ≤ 32 * D * effectiveHessH κ L₀ σh := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  rw [convBSigmaH_def, Nat.cast_one, Real.one_rpow, div_one, zero_mul, add_zero,
    Real.zero_rpow hq0.ne', zero_mul, add_zero, one_div q, Real.rpow_rpow_inv hσh hq0.ne',
    betaMwHat_def, Real.rpow_rpow_inv zero_le_two hq0.ne', betaMwsHat_def, ← one_div q]
  have hmws : ((2 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ q + (2 : ℝ) ^ (q / 2))) ^ (1 / q) ≤ 4 := by
    have h1 : (2 : ℝ) ^ (q / 2) ≤ (2 : ℝ) ^ q :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h2 : (2 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ q + (2 : ℝ) ^ (q / 2)) ≤ (2 : ℝ) ^ (2 * q) := by
      calc (2 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ q + (2 : ℝ) ^ (q / 2))
          ≤ (2 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ q + (2 : ℝ) ^ q) :=
              mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) (Real.rpow_nonneg zero_le_two _)
        _ = (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (q + 1) := by
              rw [show (2 : ℝ) ^ q + (2 : ℝ) ^ q = (2 : ℝ) ^ q * (2 : ℝ) ^ (1 : ℝ) by
                rw [Real.rpow_one]; ring, ← Real.rpow_add zero_lt_two]
        _ = (2 : ℝ) ^ (2 * q) := by rw [← Real.rpow_add zero_lt_two]; congr 1; ring
    exact (Real.rpow_le_rpow (by positivity) h2 (by positivity)).trans_eq
      (by rw [← Real.rpow_mul zero_le_two, show 2 * q * (1 / q) = 2 by field_simp [hq0.ne']]
          norm_num)
  have h8 : 8 / q ^ (1 / q) ≤ (8 : ℝ) :=
    div_le_self (by norm_num) (Real.one_le_rpow hq1.le (by positivity))
  have hsum : D * σh * 2 +
      κ * D * L₀ * ((2 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ q + (2 : ℝ) ^ (q / 2))) ^ (1 / q) ≤
      4 * (D * effectiveHessH κ L₀ σh) := by
    rw [effectiveHessH_def]; nlinarith [mul_nonneg (mul_nonneg hκ hD) hL₀, mul_nonneg hD hσh]
  calc 8 / q ^ (1 / q) *
        (D * σh * 2 +
          κ * D * L₀ * ((2 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ q + (2 : ℝ) ^ (q / 2))) ^ (1 / q))
      ≤ 8 * (4 * (D * effectiveHessH κ L₀ σh)) :=
          mul_le_mul h8 hsum (by positivity) (by norm_num)
    _ = 32 * D * effectiveHessH κ L₀ σh := by ring

private lemma ransomb_grad_bound_exists {C : Set E} (hC_comp : IsCompact C)
    {N : Seminorm ℝ E} {κ : ℝ} (hN : HasNormCompatibility N κ) {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ Gc : ℝ, 0 ≤ Gc ∧ ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc := by
  obtain ⟨G0, hG0⟩ := hC_comp.exists_bound_of_continuousOn (continuous_grad_two hf).continuousOn
  exact ⟨max 0 (κ * G0), le_max_left _ _, fun x hx ↦ (hN.2.2.1 _).trans
    ((mul_le_mul_of_nonneg_left (hG0 x hx) (zero_le_one.trans hN.one_le)).trans (le_max_right _ _))⟩

private lemma ransomb_pointwise_error_integrable
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {C : Set E}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ L₀ L₁ D Gc η β p q σg αg σh αh : ℝ} {B : ℕ}
    (hN : HasNormCompatibility N κ) (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (hη0 : 0 < η) (hη_half : η ≤ 1 / 2) (hp1 : 1 < p) (hq1 : 1 < q)
    (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) (hGc : ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x (fun k ω ↦ traj.v k ω - traj.x k ω) traj.gBar traj.hBar)
    (hm0_int : Integrable (fun ω ↦ ‖traj.m 0 ω‖) P)
    (hg_int : ∀ t : ℕ,
      Integrable (fun ω ↦ ‖traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω)‖ ^ p) P)
    (hh_int : ∀ t : ℕ, Integrable (fun ω ↦ ‖traj.hBar (t + 1) ω -
      fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q) P) :
    ∀ t : ℕ, Integrable (fun ω ↦ f (traj.x t ω)) P ∧
      Integrable (fun ω ↦ frankWolfeGapGrad C f (traj.x t ω)) P ∧
      Integrable (fun ω ↦ ‖traj.m t ω - gradient f (traj.x t ω)‖) P := by
  have hx_mem := ransomb_trajectory_feasibility_schedule hC_conv traj
  have hhess_sm : ∀ j, StronglyMeasurable[ℱ (j + 1)]
      (fun ω ↦ fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.v j ω - traj.x j ω)) := fun j ↦
    (((continuous_hess_two hf.contDiff).comp continuous_fst).clm_apply continuous_snd)
      |>.comp_stronglyMeasurable ((traj.x_adapted (j + 1)).prodMk
        (((traj.v_adapted j).sub (traj.x_adapted j)).mono (ℱ.mono (Nat.le_succ j))))
  have hw_sm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (fun ω ↦ (1 - traj.s j ω) / (1 / η - 1)) :=
    fun j ↦ ((measurable_const.sub (traj.s_adapted j)).div_const (1 / η - 1)).stronglyMeasurable
  have hξg_int : ∀ j, Integrable (fun ω ↦ traj.gBar (j + 1) ω -
      gradient f (traj.x (j + 1) ω)) P := fun j ↦ integrable_of_norm_rpow_ge hp1.le
    (((traj.gBar_adapted j).sub ((continuous_grad_two hf.contDiff).comp_stronglyMeasurable
      (traj.x_adapted (j + 1)))).mono (ℱ.le (j + 1))).aestronglyMeasurable (hg_int j)
  have he_int : ∀ t, Integrable (fun ω ↦ ‖traj.m t ω - gradient f (traj.x t ω)‖) P := fun t ↦ by
    induction t with
    | zero =>
      exact (((integrable_norm_iff ((traj.m_adapted 0).mono (ℱ.le 0)).aestronglyMeasurable
        ).1 hm0_int).sub (integrable_of_continuous_comp_ae_mem hC_comp
          (continuous_grad_two hf.contDiff) ((traj.x_adapted 0).mono (ℱ.le 0)) (hx_mem 0))).norm
    | succ j ih =>
      have hej : Integrable (fun ω ↦ traj.m j ω - gradient f (traj.x j ω)) P :=
        (integrable_norm_iff (((traj.m_adapted j).sub ((continuous_grad_two hf.contDiff
          ).comp_stronglyMeasurable (traj.x_adapted j))).mono (ℱ.le j)).aestronglyMeasurable).1 ih
      have horc := ransomb_oracle_residual_moment_le_hat hC_conv hN hdiam traj hGc hnoise
        j hη0 hη_half (hh_int j)
      have hpath := ransomb_path_residual_moment_le_hat hC_conv hN_zero hN hdiam traj hf
        hGc j hη0 hη_half hq1 hnoise.q_le_two
      have hζ_int := integrable_of_norm_rpow_ge hq1.le (((hw_sm j).smul
        ((traj.hBar_adapted j).sub (hhess_sm j))).mono (ℱ.le (j + 1))).aestronglyMeasurable horc.1
      have hstep : ∀ ω, traj.m (j + 1) ω - gradient f (traj.x (j + 1) ω) =
          (1 - β) • (traj.m j ω - gradient f (traj.x j ω)) +
            β • (traj.gBar (j + 1) ω - gradient f (traj.x (j + 1) ω)) +
            (1 - β) • (((1 - traj.s j ω) / (1 / η - 1)) •
              (traj.hBar (j + 1) ω - fderiv ℝ (gradient f)
                (traj.x (j + 1) ω) (traj.v j ω - traj.x j ω)) +
              ransombPathResidual traj f j ω) := fun ω ↦ by
        have hrec := error_recursion_step β (traj.m j ω) (traj.m (j + 1) ω) (traj.gBar (j + 1) ω)
          (((1 - traj.s j ω) / (1 / η - 1)) • traj.hBar (j + 1) ω)
          (gradient f (traj.x j ω)) (gradient f (traj.x (j + 1) ω))
        rw [show traj.m (j + 1) ω - ((1 - β) • (traj.m j ω + ((1 - traj.s j ω) / (1 / η - 1)) •
          traj.hBar (j + 1) ω) + β • traj.gBar (j + 1) ω) = 0 by rw [traj.m_step j ω, sub_self],
          add_zero] at hrec; rw [hrec]; congr 2; rw [smul_sub, sub_add_sub_cancel]
      simp_rw [hstep]
      exact (((hej.smul (1 - β)).add ((hξg_int j).smul β)).add
        ((hζ_int.add hpath.2.1).smul (1 - β))).norm
  exact fun t ↦ ⟨integrable_of_continuous_comp_ae_mem hC_comp hf.contDiff.continuous
      ((traj.x_adapted t).mono (ℱ.le t)) (hx_mem t),
    integrable_of_continuous_comp_ae_mem hC_comp (continuous_frankWolfeGapGrad hC_comp hf.contDiff)
      ((traj.x_adapted t).mono (ℱ.le t)) (hx_mem t), he_int t⟩

end PrivateConstrainedHelpers

/-! ### Constrained RanSOM-B master theorem, tuning, and main-text rate -/

section RansombConvergence

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Master Pointwise `(L₀, L₁)` Convergence Theorem for RanSOM-B (`\label{thm:app:conv-b}`,
`eq:app:master-b`)**: over compact convex `C` of diameter `D` with `sup_C ‖∇f‖_* ≤ Gc`, for any
constant `η, β ∈ (0, 1 / 2]` and `1 ≤ T`, bounds the average Frank-Wolfe gap cleanly without any
self-coupling condition. -/
theorem ransomb_pointwise_convergence_master
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {C : Set E}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ fStar L₀ L₁ D Gc η β p q σg αg σh αh : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2) (hη0 : 0 < η) (hη_half : η ≤ 1 / 2) (hT : 1 ≤ T)
    (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
      (hf_obj : IsWellDefinedObjective f fStar)
    (hGc : ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x (fun k ω ↦ traj.v k ω - traj.x k ω) traj.gBar traj.hBar)
    (hm0_int : Integrable (fun ω ↦ ‖traj.m 0 ω‖) P)
    (hg_int : ∀ t : ℕ,
      Integrable (fun ω ↦ ‖traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω)‖ ^ p) P)
    (hh_int : ∀ t : ℕ, Integrable (fun ω ↦ ‖traj.hBar (t + 1) ω -
      fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q) P) :
    let Δ₀ := ∫ ω, f (traj.x 0 ω) ∂P - fStar
    let e₀ := ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P
    let L := L₀ + L₁ * Gc
    let Gap_avg := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P
    Gap_avg ≤ Δ₀ / (η * (T : ℝ)) + 2 * κ * D * e₀ * min 1 (1 / (β * (T : ℝ))) +
      2 * κ * D * convBSigmaG p σg αg Gc B * β ^ ((p - 1) / p) +
      2 * κ * D * convBSigmaH κ D L₀ L₁ σh αh Gc q B * η * β ^ (-(1 / q)) +
      L * D ^ 2 * η := by
  intro Δ₀ e₀ L Gap_avg
  have hp1 := hnoise.p_gt_one; have hq1 := hnoise.q_gt_one; have hp0 : 0 < p :=
    zero_lt_one.trans hp1
  have hD0 : 0 ≤ D := (constrained_nonempty_diam_grad_nonneg traj hN hdiam hGc).1
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.one_le
  have hall := ransomb_pointwise_error_integrable hC_comp hC_conv hN_zero hN hdiam hη0 hη_half
    hp1 hq1 traj hf hGc hnoise hm0_int hg_int hh_int
  set e_avg : ℝ := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
    ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P
  have hG_desc : Gap_avg ≤ Δ₀ / (η * (T : ℝ)) + 2 * κ * D * e_avg + L * D ^ 2 * η := by
    have htel := telescope_descent_avg_le (cG := η) (cE := 2 * κ * D * η)
      (cQ := L * D ^ 2 * η ^ 2)
      (g := fun t ↦ ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P)
      (e := fun t ↦ ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P)
      hη0 hT hf_obj (hall T).1 fun t _ ↦
        ransomb_descent_pointwise_expectation_le_two hC_comp hC_conv hN_zero hN hdiam traj hf hGc
          t hη0 (by linarith) (hall t).2.2
    refine htel.trans_eq ?_
    dsimp only [Δ₀, e_avg]
    rw [show (2 * κ * D * η) / η = 2 * κ * D by rw [div_eq_iff hη0.ne'],
      show L * D ^ 2 * η ^ 2 / η = L * D ^ 2 * η by rw [div_eq_iff hη0.ne']; ring]
  have herr := ransomb_pointwise_average_error_bound hC_comp hC_conv hN_zero hN hdiam hβ0 hβ12
    hη0 hη_half hT traj hf hGc hnoise hm0_int hg_int hh_int
  rw [show 1 - 1 / p = (p - 1) / p by field_simp [hp0.ne']] at herr
  have h2κD := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 2 * κ * D)
  dsimp only [Gap_avg, Δ₀, e₀, L] at hG_desc h2κD ⊢; linarith

/-- **Tuned RanSOM-B Rate**:
for `0 < D`, `0 < σg`, and `0 < L₀ ∨ 0 < σh`, applying `tuningEta ... (1 / 2) T` and
`tuningBeta ... T` yields the `T ^ (-(A / (2 * A + K)))` rate for all `(p, q)` without coupling. -/
theorem ransomb_pointwise_convergence_tuned
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {C : Set E}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ fStar L₀ L₁ D Gc Δ₀ p q σg αg σh αh : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (hD : 0 < D) (hΔ₀ : 0 < Δ₀) (hσg : 0 < σg) (hσh : 0 ≤ σh) (hLh : 0 < L₀ ∨ 0 < σh)
    (hp1 : 1 < p) (hq1 : 1 < q) (hB : 1 ≤ B) (hT : 1 ≤ T)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
      (hf_obj : IsWellDefinedObjective f fStar)
    (hGc : ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc) :
    let A := (p - 1) / p; let K := 1 / q; let L := L₀ + L₁ * Gc
    let a := Δ₀; let b := 2 * κ * D * convBSigmaG p σg αg Gc B
    let c := 2 * κ * D * convBSigmaH κ D L₀ L₁ σh αh Gc q B; let d := L * D ^ 2
    let β := tuningBeta A K a b c (T : ℝ); let η := tuningEta A K a b c d (1 / 2) (T : ℝ)
    ∀ (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β),
      HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
        traj.s traj.x (fun k ω ↦ traj.v k ω - traj.x k ω) traj.gBar traj.hBar →
      ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀ →
      Integrable (fun ω ↦ ‖traj.m 0 ω‖) P →
      (∀ t : ℕ, Integrable (fun ω ↦ ‖traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω)‖ ^ p) P) →
      (∀ t : ℕ, Integrable (fun ω ↦ ‖traj.hBar (t + 1) ω -
        fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q) P) →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P ≤
        3 * ((a ^ A * b ^ K * c ^ A) ^ (1 / (2 * A + K)) * (T : ℝ) ^ (-(A / (2 * A + K)))) +
          2 * Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / (T : ℝ)) + 2 * Δ₀ / (T : ℝ) +
          2 * κ * D * (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) *
            min 1 (1 / (β * (T : ℝ))) := by
  intro A K L a b c d β η traj hnoise hΔ_le hm0_int hg_int hh_int
  have hp0 : 0 < p := zero_lt_one.trans hp1; have hq0 : 0 < q := zero_lt_one.trans hq1
  have hA : 0 < A := div_pos (sub_pos.2 hp1) hp0; have hK : 0 < K := one_div_pos.2 hq0
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (by omega)
  have hκ0 : 0 < κ := zero_lt_one.trans_le hN.one_le
  have hGc0 : 0 ≤ Gc := (constrained_nonempty_diam_grad_nonneg traj hN hdiam hGc).2
  have hb : 0 < b := by
    have := hnoise.αg_nonneg; dsimp [b]; rw [convBSigmaG_def]; positivity
  have hc : 0 < c := by
    have hmw : 0 < betaMwHat q := by rw [betaMwHat_def]; positivity
    have hmws : 0 < betaMwsHat q := by rw [betaMwsHat_def]; positivity
    have hαh := hnoise.αh_nonneg; have hL₀ := hf.L0_nonneg; have hL₁ := hf.L1_nonneg
    dsimp [c]; rw [convBSigmaH_def]
    rcases hLh with h1 | h2
    · positivity
    · have h1 : 0 < σh ^ q + αh ^ q * Gc ^ q :=
        add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos h2 q) (by positivity)
      have h2' : 0 < (σh ^ q + αh ^ q * Gc ^ q) ^ (1 / q) := Real.rpow_pos_of_pos h1 _
      positivity
  have hd : 0 ≤ d := by
    have := hf.L0_nonneg; have := hf.L1_nonneg; dsimp [d, L]; positivity
  obtain ⟨hβ0, hβ12, hη0, hη_half, _, heval⟩ :=
    tuning_bounded_eval (ηBar := 1 / 2) hA hK hΔ₀ hb hc hd (by norm_num) hTpos
  have hm := ransomb_pointwise_convergence_master hC_comp hC_conv hN_zero hN hdiam hβ0 hβ12
    hη0 hη_half hT traj hf hf_obj hGc hnoise hm0_int hg_int hh_int
  have hΔ_term : (∫ ω, f (traj.x 0 ω) ∂P - fStar) / (η * (T : ℝ)) ≤ a / (η * (T : ℝ)) :=
    div_le_div_of_nonneg_right hΔ_le (mul_nonneg hη0.le hTpos.le)
  have h2Δ : a / ((1 / 2 : ℝ) * (T : ℝ)) = 2 * Δ₀ / (T : ℝ) := by dsimp [a]; ring
  dsimp only [A, K, L, a, b, c, d, β, η] at hm heval hΔ_term h2Δ ⊢
  linarith [hm, heval, hΔ_term, h2Δ]

/-- **Simplified Constrained Fixed-Parameter Bound**:
under `HasGlobalHessianBound N L₀ f`, `αg = αh = 0`, `B = 1`, `η ∈ (0, 1 / 2]`, `β ∈ (0, 1 / 2]`,
bounds the average Frank-Wolfe gap explicitly via `h = effectiveHessH κ L₀ σh`. -/
theorem ransomb_simplified_convergence
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {C : Set E}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ fStar L₀ D η β p q σg σh : ℝ} {T : ℕ}
    (hN : HasNormCompatibility N κ) (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2) (hη0 : 0 < η) (hη_half : η ≤ 1 / 2) (hT : 1 ≤ T)
    (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β)
    {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f) (hf_obj : IsWellDefinedObjective f fStar)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg 0 σh 0 1
      traj.s traj.x (fun k ω ↦ traj.v k ω - traj.x k ω) traj.gBar traj.hBar)
    (hm0_int : Integrable (fun ω ↦ ‖traj.m 0 ω‖) P)
    (hg_int : ∀ t : ℕ,
      Integrable (fun ω ↦ ‖traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω)‖ ^ p) P)
    (hh_int : ∀ t : ℕ, Integrable (fun ω ↦ ‖traj.hBar (t + 1) ω -
      fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q) P) :
    let h := effectiveHessH κ L₀ σh
    let Δ₀ := ∫ ω, f (traj.x 0 ω) ∂P - fStar
    let e₀ := ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P ≤
      Δ₀ / (η * (T : ℝ)) + 2 * κ * D * e₀ * min 1 (1 / (β * (T : ℝ))) +
        16 * κ * D * σg * β ^ ((p - 1) / p) +
        64 * κ * D ^ 2 * h * η * β ^ (-(1 / q)) + L₀ * D ^ 2 * η := by
  intro h Δ₀ e₀
  have hf_pw := (hasGlobalHessianBound_iff_pointwise N L₀ f).1 hf
  obtain ⟨Gc, _, hGc⟩ := ransomb_grad_bound_exists hC_comp hN hf_pw.contDiff
  have hbase := ransomb_pointwise_convergence_master hC_comp hC_conv hN_zero hN hdiam hβ0 hβ12
    hη0 hη_half hT traj hf_pw hf_obj hGc hnoise hm0_int hg_int hh_int
  have hp1 := hnoise.p_gt_one; have hq1 := hnoise.q_gt_one
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.one_le
  have hD0 : 0 ≤ D := (constrained_nonempty_diam_grad_nonneg traj hN hdiam hGc).1
  have hg_le := convBSigmaG_zero_one_le hp1 hnoise.σg_nonneg Gc
  have hh_le := convBSigmaH_zero_one_le hκ0 hD0 hf.1 hnoise.σh_nonneg hq1 Gc
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_le
    (by positivity : 0 ≤ 2 * κ * D)) (Real.rpow_nonneg hβ0.le ((p - 1) / p))
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh_le (by positivity : 0 ≤ 2 * κ * D)) hη0.le)
    (Real.rpow_nonneg hβ0.le (-(1 / q)))
  dsimp only [Δ₀, e₀] at hbase h1 h2 ⊢
  rw [zero_mul, add_zero] at hbase; linarith

/-- **Main-Text Constrained Convergence**:
unifying `0 < σg` and `σg = 0` under `η ≤ 1 / 2`, proves the 4-term finite-horizon Frank-Wolfe gap
bound with outer factor `κ`, effective Hessian scale `h = effectiveHessH κ L₀ σh`, and `Δ₀ / T`. -/
theorem ransomb_main_convergence
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {C : Set E}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ fStar L₀ D Δ₀ p q σg σh : ℝ} {T : ℕ}
    (hN : HasNormCompatibility N κ) (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (hD : 0 < D) (hΔ₀ : 0 < Δ₀) (hσg : 0 ≤ σg) (hσh : 0 ≤ σh) (hLh : 0 < L₀ ∨ 0 < σh)
    (hp1 : 1 < p) (hq1 : 1 < q) (hT : 1 ≤ T)
    {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f) (hf_obj : IsWellDefinedObjective f fStar) :
    let h := effectiveHessH κ L₀ σh; let A := (p - 1) / p; let K := 1 / q
    let D₀ := 2 * A + K; let r := A / D₀; let a := Δ₀; let b := 16 * κ * D * σg
    let c := 64 * κ * D ^ 2 * h; let d := L₀ * D ^ 2
    let β := if 0 < σg then tuningBeta A K a b c (T : ℝ) else (1 / 2 : ℝ)
    let η := if 0 < σg then tuningEta A K a b c d (1 / 2) (T : ℝ) else
      min (1 / 2 : ℝ) (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * (T : ℝ))))
    ∀ (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β),
      HasAffineHeavyTailedNoise P ℱ N f p q σg 0 σh 0 1
        traj.s traj.x (fun k ω ↦ traj.v k ω - traj.x k ω) traj.gBar traj.hBar →
      ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀ →
      Integrable (fun ω ↦ ‖traj.m 0 ω‖) P →
      (∀ t : ℕ, Integrable (fun ω ↦ ‖traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω)‖ ^ p) P) →
      (∀ t : ℕ, Integrable (fun ω ↦ ‖traj.hBar (t + 1) ω -
        fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q) P) →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P ≤
        192 * κ * Δ₀ ^ r * (D * σg) ^ (K / D₀) * (D ^ 2 * h) ^ r * (T : ℝ) ^ (-r) +
          24 * D * Real.sqrt (Δ₀ * (L₀ + κ * h) / (T : ℝ)) + 2 * Δ₀ / (T : ℝ) +
          2 * κ * D * (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) *
            min 1 (1 / (β * (T : ℝ))) := by
  intro h A K D₀ r a b c d β η traj hnoise hΔ_le hm0_int hg_int hh_int
  have hp0 : 0 < p := zero_lt_one.trans hp1; have hq0 : 0 < q := zero_lt_one.trans hq1
  have hA : 0 < A := div_pos (sub_pos.2 hp1) hp0; have hK : 0 < K := one_div_pos.2 hq0
  have hD₀ : 0 < D₀ := by dsimp [D₀]; linarith
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hκ0 : 0 < κ := zero_lt_one.trans_le hN.one_le
  have hh_pos : 0 < h := by
    dsimp [h]; rw [effectiveHessH_def]
    rcases hLh with h1 | h2 <;> [linarith [mul_pos hκ0 h1]; linarith [mul_nonneg hκ0.le hf.1]]
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 ≤ d := by dsimp [d]; have := hf.1; positivity
  have hcd : 0 < (2 : ℝ) ^ K * c + d :=
    add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos zero_lt_two K) hc) hd
  have hQ_env : 2 * Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / (T : ℝ)) ≤
      24 * D * Real.sqrt (Δ₀ * (L₀ + κ * h) / (T : ℝ)) := by
    have h2K : (2 : ℝ) ^ K ≤ 2 := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two
        (show K ≤ 1 by dsimp [K]; rw [div_le_one hq0]; exact hq1.le)
    have h1 : (2 : ℝ) ^ K * (64 * κ * D ^ 2 * h) + L₀ * D ^ 2 ≤ 128 * (D ^ 2 * (L₀ + κ * h)) := by
      nlinarith [mul_nonneg (mul_nonneg hκ0.le (sq_nonneg D)) hh_pos.le,
        mul_nonneg hf.1 (sq_nonneg D)]
    have hMR : a * ((2 : ℝ) ^ K * c + d) / (T : ℝ) ≤
        128 * (D ^ 2 * (Δ₀ * (L₀ + κ * h) / (T : ℝ))) := by
      dsimp [a, c, d]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hΔ₀.le) hTpos.le).trans_eq
        (by ring)
    have hsc := tuning_Q_scale_le (S := 12) (by norm_num) (by norm_num) hMR (by norm_num)
    have hsq : Real.sqrt (D ^ 2 * (Δ₀ * (L₀ + κ * h) / (T : ℝ))) =
        D * Real.sqrt (Δ₀ * (L₀ + κ * h) / (T : ℝ)) := by
      rw [Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD.le]
    rw [hsq] at hsc; linarith
  have h2Δ : a / ((1 / 2 : ℝ) * (T : ℝ)) = 2 * Δ₀ / (T : ℝ) := by dsimp [a]; ring
  rcases eq_or_lt_of_le hσg with rfl | hσg_pos
  · have hβ_eq : β = 1 / 2 := by
      dsimp only [β]; split_ifs with h0 <;> [exact absurd h0 (lt_irrefl 0); rfl]
    have hη_eq : η = min (1 / 2 : ℝ) (Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * (T : ℝ)))) := by
      dsimp only [η]; split_ifs with h0 <;> [exact absurd h0 (lt_irrefl 0); rfl]
    obtain ⟨hη0', hη_half', heval⟩ :=
      tuning_zero_grad_eval (ηCap := 1 / 2) hΔ₀ hcd (by norm_num) hTpos
    have hη0 : 0 < η := hη_eq ▸ hη0'; have hη_half : η ≤ 1 / 2 := hη_eq ▸ hη_half'
    have hbase := ransomb_simplified_convergence hC_comp hC_conv hN_zero hN hdiam
      (by rw [hβ_eq]; norm_num) (by rw [hβ_eq]) hη0 hη_half hT traj hf hf_obj hnoise
      hm0_int hg_int hh_int
    have hΔ_le' : (∫ ω, f (traj.x 0 ω) ∂P - fStar) / (η * (T : ℝ)) ≤ a / (η * (T : ℝ)) :=
      div_le_div_of_nonneg_right hΔ_le (mul_nonneg hη0.le hTpos.le)
    have heval' : a / (η * (T : ℝ)) + c * η * β ^ (-K) + d * η ≤
        a / ((1 / 2 : ℝ) * (T : ℝ)) + 2 * Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / (T : ℝ)) := by
      rw [hβ_eq, hη_eq]; exact heval
    rw [mul_zero, Real.zero_rpow (div_pos hK hD₀).ne', mul_zero, zero_mul, zero_mul, zero_add]
    dsimp only [h, A, K, c, d] at hbase heval' hQ_env h2Δ ⊢
    simp only [mul_zero, zero_mul, add_zero] at hbase; linarith [hbase, hΔ_le', heval', hQ_env, h2Δ]
  · have hβ_eq : β = tuningBeta A K a b c (T : ℝ) := by
      dsimp only [β]; split_ifs with h0 <;> [rfl; exact absurd hσg_pos h0]
    have hη_eq : η = tuningEta A K a b c d (1 / 2) (T : ℝ) := by
      dsimp only [η]; split_ifs with h0 <;> [rfl; exact absurd hσg_pos h0]
    have hb_pos : 0 < b := by dsimp only [b]; positivity
    obtain ⟨hβ0, hβ12, hη0, hη_half, _, heval⟩ :=
      tuning_bounded_eval (ηBar := 1 / 2) hA hK hΔ₀ hb_pos hc hd (by norm_num) hTpos
    rw [← hβ_eq] at hβ0 hβ12 heval; rw [← hη_eq] at hη0 hη_half heval
    have hbase := ransomb_simplified_convergence hC_comp hC_conv hN_zero hN hdiam hβ0 hβ12
      hη0 hη_half hT traj hf hf_obj hnoise hm0_int hg_int hh_int
    have hΔ_le' : (∫ ω, f (traj.x 0 ω) ∂P - fStar) / (η * (T : ℝ)) ≤ a / (η * (T : ℝ)) :=
      div_le_div_of_nonneg_right hΔ_le (mul_nonneg hη0.le hTpos.le)
    have hS_env := tuning_S_scale_le (c₁ := 16) (c₂ := 64) hA hK hκ0 hΔ₀.le
      (mul_nonneg hD.le hσg_pos.le) (mul_nonneg (sq_nonneg D) hh_pos.le) (by norm_num) (by norm_num)
      (by norm_num)
    have hκ_exp : κ ^ ((A + K) / D₀) ≤ κ := by
      conv_rhs => rw [← Real.rpow_one κ]
      exact Real.rpow_le_rpow_of_exponent_le hN.one_le
        ((div_le_one hD₀).2 (by dsimp [D₀]; linarith))
    have hS_T : 3 * ((a ^ A * b ^ K * c ^ A) ^ (1 / D₀) * (T : ℝ) ^ (-r)) ≤
        192 * κ * Δ₀ ^ r * (D * σg) ^ (K / D₀) * (D ^ 2 * h) ^ r * (T : ℝ) ^ (-r) := by
      dsimp only [D₀, r, a, b, c] at hS_env ⊢
      have h1 : (Δ₀ ^ A * (16 * κ * (D * σg)) ^ K * (64 * κ * (D ^ 2 * h)) ^ A) ^
            (1 / (2 * A + K)) ≤
          64 * κ * Δ₀ ^ (A / (2 * A + K)) * (D * σg) ^ (K / (2 * A + K)) *
            (D ^ 2 * h) ^ (A / (2 * A + K)) := by
        refine hS_env.trans ?_
        have hrhs : 0 ≤ Δ₀ ^ (A / (2 * A + K)) * (D * σg) ^ (K / (2 * A + K)) *
            (D ^ 2 * h) ^ (A / (2 * A + K)) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hκ_exp (by norm_num : (0 : ℝ) ≤ 64)]
      rw [show 16 * κ * D * σg = 16 * κ * (D * σg) by ring,
        show 64 * κ * D ^ 2 * h = 64 * κ * (D ^ 2 * h) by ring]
      have := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hTpos.le (-(A / (2 * A + K))))
      linarith
    dsimp only [h, A, K, D₀, r, b, c, d] at hbase heval hQ_env hS_T h2Δ ⊢
    linarith [hbase, hΔ_le', heval, hQ_env, hS_T, h2Δ]

end RansombConvergence

end Papers.arxiv_2602_06824
