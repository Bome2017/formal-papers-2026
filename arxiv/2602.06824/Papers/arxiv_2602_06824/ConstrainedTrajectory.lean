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

public import Papers.arxiv_2602_06824.Smoothness
public import Papers.arxiv_2602_06824.SteinIdentities
public import Papers.arxiv_2602_06824.ErrorRecursion
public import Papers.arxiv_2602_06824.Convergence

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# End-to-End Trajectory Convergence Analysis for Constrained RanSOM-B (`HasLocalL0L1HessianBound`)

Wires `RanSombTrajectory` (Algorithm 2) to almost-sure Beta feasibility, trajectory integrability,
one-step Frank–Wolfe gap descent, Beta Stein martingale-difference properties, unconditional Hessian
residual moment bounds, and end-to-end convergence bounds under `HasLocalL0L1HessianBound`.

Pointwise `(L_0, L_1)` constrained results matching `\label{lem:app:descent-b}`, and
`\label{thm:betasom_convergence}` of `arXiv:2602.06824v3` live in `PointwiseDescent.lean`,
`PointwiseConstrainedNoise.lean`, `PointwiseErrorRecursion.lean`, and `PointwiseConvergence.lean`.

## Main declarations

- `ransomb_trajectory_feasibility`: almost-sure feasibility `x_t ∈ C` along Beta steps.
- `ransomb_trajectory_integrable`: integrability of objective values, dual gradient norms,
  Frank–Wolfe gap, LMO inner products, momentum error, and centered Hessian residuals.
- `ransomb_trajectory_descent`: trajectory-level Frank–Wolfe gap descent inequality.
- `ransomb_hess_corr_isMartingaleDifference`: martingale-difference property of weighted
  RanSOM-B Hessian correction residuals via `ransomb_stein_condExp_eq_zero`.
- `ransomb_hessian_error_moment_split_le`: unconditional `q`-th moment bound on RanSOM-B's
  centered Hessian residual `Ψ_{j+1}` separating mini-batch HVP noise from Stein error.
- `ransomb_trajectory_convergence` and `ransomb_trajectory_convergence_finite_variance`:
  end-to-end convergence guarantees over compact convex sets under local `(L_0, L_1)`
  smoothness and affine heavy-tailed noise.

## Source correspondence

Supports Section 4.4 and Appendix C.7/C.11 of
`preprint.tex` and `appendix_body.tex` (`arXiv:2602.06824v3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_06824

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

section Helpers

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma contDiff_gradient_two [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hf.fderiv_right (m := 1) (by decide))

private lemma continuous_gradient_of_two [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (gradient f) :=
  (contDiff_gradient_two hf).continuous

private lemma continuous_fderiv_gradient_of_two [CompleteSpace E] {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (fderiv ℝ (gradient f)) :=
  (contDiff_gradient_two hf).continuous_fderiv (by decide)

private lemma lipschitzWith_dualNorm_aux {N : Seminorm ℝ E} {κ : ℝ}
    (hN : HasNormCompatibility N κ) : LipschitzWith (Real.toNNReal κ) (dualNorm N) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro g₁ g₂
  rw [Real.coe_toNNReal κ (zero_le_one.trans hN.one_le), Real.dist_eq, dist_eq_norm, abs_le]
  have h12 : dualNorm N g₁ - dualNorm N g₂ ≤ κ * ‖g₁ - g₂‖ :=
    (sub_dualNorm_le (hN.bddAbove g₂) (hN.bddAbove (g₁ - g₂))).trans (hN.dualNorm_le (g₁ - g₂))
  have h21 : dualNorm N g₂ - dualNorm N g₁ ≤ κ * ‖g₁ - g₂‖ := by
    rw [← norm_neg, neg_sub]
    exact (sub_dualNorm_le (hN.bddAbove g₁) (hN.bddAbove (g₂ - g₁))).trans
      (hN.dualNorm_le (g₂ - g₁))
  exact ⟨by linarith, h12⟩

private lemma continuous_dualNorm_of_compat {N : Seminorm ℝ E} {κ : ℝ}
    (hN : HasNormCompatibility N κ) : Continuous (dualNorm N) :=
  (lipschitzWith_dualNorm_aux hN).continuous

private lemma continuous_frankWolfeGapGrad [CompleteSpace E] {C : Set E} (hC : IsCompact C)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (frankWolfeGapGrad C f) := by
  have hcont : Continuous
      (Function.uncurry fun x s : E ↦ inner ℝ (gradient f x) (x - s)) :=
    ((continuous_gradient_of_two hf).comp continuous_fst).inner
      (continuous_fst.sub continuous_snd)
  have hsup := IsCompact.continuous_sSup (f := fun x s ↦ inner ℝ (gradient f x) (x - s)) hC hcont
  refine hsup.congr fun x ↦ ?_
  exact (frankWolfeGapGrad_def C f x).symm

private lemma condExp_eq_zero_of_postStep_eq_zero [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {s : ℕ → Ω → ℝ} {j : ℕ}
    (hs_meas : Measurable[ℱ (j + 1)] (s j))
    {X : Ω → E}
    (hpost : P[X | postStepFiltration ℱ s j] =ᵐ[P] 0) :
    P[X | ℱ j] =ᵐ[P] 0 := by
  have hle₁ : ℱ j ≤ postStepFiltration ℱ s j := le_postStepFiltration ℱ s j
  have hle₂ : postStepFiltration ℱ s j ≤ mΩ := postStepFiltration_le ℱ s j hs_meas
  have h1 : P[P[X | postStepFiltration ℱ s j] | ℱ j] =ᵐ[P] P[X | ℱ j] :=
    MeasureTheory.condExp_condExp_of_le hle₁ hle₂
  have h2 : P[P[X | postStepFiltration ℱ s j] | ℱ j] =ᵐ[P] P[(0 : Ω → E) | ℱ j] :=
    MeasureTheory.condExp_congr_ae hpost
  have h3 : P[(0 : Ω → E) | ℱ j] = (0 : Ω → E) := MeasureTheory.condExp_zero
  exact h1.symm.trans (h2.trans (ae_of_all _ fun ω ↦ congr_fun h3 ω))

private lemma hasLaw_ae_mem_Icc_beta
    {P : Measure Ω} {s : Ω → ℝ} {η : ℝ}
    (hs_law : HasLaw s (ProbabilityTheory.betaMeasure 1 (1 / η - 1)) P) :
    ∀ᵐ ω ∂P, s ω ∈ Set.Icc (0 : ℝ) 1 := by
  have hae : ∀ᵐ x ∂(Measure.map s P), x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hs_law.map_eq]
    exact TauCeti.Probability.ae_mem_Icc_betaMeasure 1 (1 / η - 1)
  exact MeasureTheory.ae_of_ae_map hs_law.aemeasurable hae

private lemma integrable_of_continuous_comp_ae_mem
    {α F : Type*} {mα : MeasurableSpace α} {P : Measure α} [IsProbabilityMeasure P]
    {X_sp : Type*} [TopologicalSpace X_sp] [NormedAddCommGroup F]
    {C : Set X_sp} (hC : IsCompact C) {φ : X_sp → F} (hφ : Continuous φ)
    {X : α → X_sp} (hX_sm : StronglyMeasurable X) (hX_ae : ∀ᵐ ω ∂P, X ω ∈ C) :
    Integrable (fun ω ↦ φ (X ω)) P := by
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hφ.continuousOn
  refine Integrable.of_bound (hφ.comp_stronglyMeasurable hX_sm).aestronglyMeasurable M ?_
  filter_upwards [hX_ae] with ω hω
  exact hM (X ω) hω

private lemma effective_smoothness_sSup [CompleteSpace E]
    {N : Seminorm ℝ E} {κ L₀ L₁ : ℝ}
    (hN : HasNormCompatibility N κ) {C : Set E} (hC_comp : IsCompact C) (hC_ne : C.Nonempty)
    {f : E → ℝ} (hf : HasLocalL0L1HessianBound N L₀ L₁ f) :
    let G_C := sSup ((fun x : E ↦ dualNorm N (gradient f x)) '' C)
    0 ≤ G_C ∧ (∀ x ∈ C, dualNorm N (gradient f x) ≤ G_C) ∧
      0 ≤ L₀ + L₁ * G_C ∧
      ∀ z ∈ C, geomOpNorm N (fderiv ℝ (gradient f) z) ≤ L₀ + L₁ * G_C := by
  intro G_C
  obtain ⟨M, _, hM_bd, _⟩ := hf.exists_effective_smoothness_on_compact hN hC_comp hC_ne
  have hbdd : BddAbove ((fun x : E ↦ dualNorm N (gradient f x)) '' C) := by
    refine ⟨M, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    exact hM_bd x hx
  have hle : ∀ x ∈ C, dualNorm N (gradient f x) ≤ G_C :=
    fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hC_ne
  have hnn : 0 ≤ G_C := (dualNorm_nonneg (hN.bddAbove _)).trans (hle x₀ hx₀)
  have hLnn : 0 ≤ L₀ + L₁ * G_C := add_nonneg hf.1 (mul_nonneg hf.2.1 hnn)
  refine ⟨hnn, hle, hLnn, fun z hz ↦ ?_⟩
  have hzz : L₁ * N (z - z) ≤ 1 := by simp
  have hloc := hf.2.2.2 z z hzz
  exact hloc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hle z hz) hf.2.1))

end Helpers

private lemma set_nonempty_of_ranSomb {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {C : Set E}
    {η : ℕ → ℝ} {β : ℝ} (traj : RanSombTrajectory P ℱ C η β) : C.Nonempty := by
  have huniv : (Set.univ : Set Ω).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hm := measure_univ (μ := P)
    rw [h, measure_empty] at hm
    exact zero_ne_one hm
  obtain ⟨ω₀, _⟩ := huniv
  exact ⟨traj.x 0 ω₀, traj.x_init ω₀⟩

private lemma integrable_of_norm_rpow {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] {g : Ω → E} {r : ℝ} (hr : 1 ≤ r)
    (hsm : StronglyMeasurable g) (hgr : Integrable (fun ω ↦ ‖g ω‖ ^ r) P) : Integrable g P := by
  refine ((integrable_const (1 : ℝ)).add hgr).mono'
    hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply]
  by_cases h1 : ‖g ω‖ ≤ 1
  · linarith [Real.rpow_nonneg (norm_nonneg (g ω)) r]
  · push Not at h1
    have hle := Real.rpow_le_rpow_of_exponent_le h1.le hr
    rw [Real.rpow_one] at hle
    linarith

private lemma beta_weight_abs_le_inv {K s : ℝ} (hK : 0 < K) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |(1 - s) / K| ≤ 1 / K := by
  rw [abs_div, abs_of_pos hK, abs_of_nonneg (sub_nonneg.2 hs.2)]
  exact div_le_div_of_nonneg_right (sub_le_self 1 hs.1) hK.le

section FeasibilityAndIntegrability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- **Constrained Trajectory Feasibility (Appendix D.2, Eq. 1055)**:
for a `RanSombTrajectory` over a convex set `C`, every iterate `x_t`
remains in `C` almost surely. -/
theorem ransomb_trajectory_feasibility {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC : Convex ℝ C)
    {η β : ℝ}
    (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β) :
    ∀ t : ℕ, ∀ᵐ ω ∂P, traj.x t ω ∈ C := by
  intro t
  induction t with
  | zero => exact ae_of_all P traj.x_init
  | succ k ih =>
    filter_upwards [ih, hasLaw_ae_mem_Icc_beta (traj.step_law k)] with ω hxk hsk
    rw [traj.x_step k ω]
    have hcombo : traj.x k ω + traj.s k ω • (traj.v k ω - traj.x k ω) =
        (1 - traj.s k ω) • traj.x k ω + traj.s k ω • traj.v k ω := by module
    rw [hcombo]
    exact hC hxk (traj.lmo_spec k ω).1 (sub_nonneg.2 hsk.2) hsk.1 (sub_add_cancel 1 (traj.s k ω))

private lemma stronglyMeasurable_fderiv_grad_diff {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {C : Set E} {η : ℕ → ℝ} {β : ℝ} (traj : RanSombTrajectory P ℱ C η β)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (t : ℕ) :
    StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)) :=
  (((continuous_fderiv_gradient_of_two hf).comp continuous_fst).clm_apply
    continuous_snd).comp_stronglyMeasurable
    ((traj.x_adapted (t + 1)).prodMk
      (((traj.v_adapted t).sub (traj.x_adapted t)).mono (ℱ.mono (Nat.le_succ t))))

private lemma stronglyMeasurable_ransomb_hess_residual {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {C : Set E} {η β : ℝ} (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (t : ℕ) :
    StronglyMeasurable[ℱ (t + 1)] (fun ω ↦
      ((1 - traj.s t ω) / (1 / η - 1)) • traj.hBar (t + 1) ω -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))) := by
  have hs_sm : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ (1 - traj.s t ω) / (1 / η - 1)) :=
    ((measurable_const.sub (traj.s_adapted t)).div_const (1 / η - 1)).stronglyMeasurable
  exact (hs_sm.smul (traj.hBar_adapted t)).sub
    (((continuous_gradient_of_two hf).comp_stronglyMeasurable (traj.x_adapted (t + 1))).sub
      ((continuous_gradient_of_two hf).comp_stronglyMeasurable
        ((traj.x_adapted t).mono (ℱ.mono (Nat.le_succ t)))))

private lemma ransomb_stein_term_bound {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {η β : ℝ}
    (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (t : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ ω ∂P,
      ‖((1 - traj.s t ω) / (1 / η - 1)) •
          fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω) -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))‖ ≤ M := by
  let K : ℝ := 1 / η - 1
  let ψ : (E × E × E) × ℝ → E := fun q ↦
    ((1 - q.2) / K) • fderiv ℝ (gradient f) q.1.2.1 (q.1.2.2 - q.1.1) -
      (gradient f q.1.2.1 - gradient f q.1.1)
  have hψ_cont : Continuous ψ := by
    have hdir : Continuous (fun q : (E × E × E) × ℝ ↦ q.1.2.2 - q.1.1) :=
      (continuous_snd.comp (continuous_snd.comp continuous_fst)).sub
        (continuous_fst.comp continuous_fst)
    have hfx1 : Continuous (fun q : (E × E × E) × ℝ ↦ q.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_fst)
    have hfx0 : Continuous (fun q : (E × E × E) × ℝ ↦ q.1.1) :=
      continuous_fst.comp continuous_fst
    exact ((((continuous_const.sub continuous_snd).div_const K).smul
      (((continuous_fderiv_gradient_of_two hf).comp hfx1).clm_apply hdir)).sub
      (((continuous_gradient_of_two hf).comp hfx1).sub
        ((continuous_gradient_of_two hf).comp hfx0)))
  have hcomp_set : IsCompact ((C ×ˢ C ×ˢ C) ×ˢ Set.Icc (0 : ℝ) 1) :=
    (hC_comp.prod (hC_comp.prod hC_comp)).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp_set.exists_bound_of_continuousOn hψ_cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  filter_upwards [ransomb_trajectory_feasibility hC_conv traj t,
    ransomb_trajectory_feasibility hC_conv traj (t + 1),
    hasLaw_ae_mem_Icc_beta (traj.step_law t)] with ω hx0 hx1 hs
  exact (hM ((traj.x t ω, traj.x (t + 1) ω, traj.v t ω), traj.s t ω)
    ⟨⟨hx0, hx1, (traj.lmo_spec t ω).1⟩, hs⟩).trans (le_max_left _ _)

private lemma ransomb_stein_term_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {η β : ℝ}
    (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (t : ℕ) :
    Integrable (fun ω ↦
      ((1 - traj.s t ω) / (1 / η - 1)) •
          fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω) -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))) P := by
  obtain ⟨M, _, hae⟩ := ransomb_stein_term_bound hC_comp hC_conv traj hf t
  have hs_sm : StronglyMeasurable (fun ω ↦ (1 - traj.s t ω) / (1 / η - 1)) :=
    (((measurable_const.sub (traj.s_adapted t)).div_const (1 / η - 1)).mono
      (ℱ.le (t + 1)) le_rfl).stronglyMeasurable
  have hsm : StronglyMeasurable (fun ω ↦
      ((1 - traj.s t ω) / (1 / η - 1)) •
          fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω) -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))) :=
    (hs_sm.smul ((stronglyMeasurable_fderiv_grad_diff traj hf t).mono (ℱ.le (t + 1)))).sub
      (((continuous_gradient_of_two hf).comp_stronglyMeasurable
        ((traj.x_adapted (t + 1)).mono (ℱ.le (t + 1)))).sub
        ((continuous_gradient_of_two hf).comp_stronglyMeasurable
          ((traj.x_adapted t).mono (ℱ.le t))))
  exact Integrable.of_bound hsm.aestronglyMeasurable M hae

private lemma ransomb_hess_residual_rpow_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {η β q : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hq1 : 1 < q)
    (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (t : ℕ)
    (hh_int : Integrable (fun ω ↦ ‖traj.hBar (t + 1) ω -
      fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q) P) :
    Integrable (fun ω ↦ ‖((1 - traj.s t ω) / (1 / η - 1)) • traj.hBar (t + 1) ω -
      (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))‖ ^ q) P := by
  have hK : 0 < 1 / η - 1 := sub_pos.2 (one_lt_one_div hη0 hη1)
  have hq0 : 0 < q := zero_lt_one.trans hq1
  let K : ℝ := 1 / η - 1
  let T₁ : Ω → E := fun ω ↦ ((1 - traj.s t ω) / K) •
    (traj.hBar (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω))
  let T₂ : Ω → E := fun ω ↦
    ((1 - traj.s t ω) / K) • fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω) -
      (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))
  obtain ⟨M, _, hT₂_ae⟩ := ransomb_stein_term_bound hC_comp hC_conv traj hf t
  have hΨ_sm : StronglyMeasurable (fun ω ↦ ((1 - traj.s t ω) / K) • traj.hBar (t + 1) ω -
      (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))) :=
    (stronglyMeasurable_ransomb_hess_residual traj hf t).mono (ℱ.le (t + 1))
  have hdom : Integrable (fun ω ↦ (2 : ℝ) ^ (q - 1) * ((1 / K) ^ q *
      ‖traj.hBar (t + 1) ω -
        fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q +
      M ^ q)) P :=
    ((hh_int.const_mul ((1 / K) ^ q)).add (integrable_const (M ^ q))).const_mul _
  refine hdom.mono'
    ((Real.continuous_rpow_const hq0.le).comp_stronglyMeasurable hΨ_sm.norm).aestronglyMeasurable ?_
  filter_upwards [hasLaw_ae_mem_Icc_beta (traj.step_law t), hT₂_ae] with ω hsω hT₂ω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
  have hsplit : ((1 - traj.s t ω) / K) • traj.hBar (t + 1) ω -
      (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω)) = T₁ ω + T₂ ω := by
    dsimp [T₁, T₂]; rw [smul_sub, sub_add_sub_cancel]
  rw [hsplit]
  have hT₁q : ‖T₁ ω‖ ^ q ≤ (1 / K) ^ q *
      ‖traj.hBar (t + 1) ω -
        fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q := by
    dsimp [T₁]
    rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (beta_weight_abs_le_inv hK hsω) hq0.le)
      (Real.rpow_nonneg (norm_nonneg _) q)
  have hT₂q : ‖T₂ ω‖ ^ q ≤ M ^ q := Real.rpow_le_rpow (norm_nonneg _) hT₂ω hq0.le
  calc
    ‖T₁ ω + T₂ ω‖ ^ q ≤ (‖T₁ ω‖ + ‖T₂ ω‖) ^ q :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hq0.le
    _ ≤ (2 : ℝ) ^ (q - 1) * (‖T₁ ω‖ ^ q + ‖T₂ ω‖ ^ q) :=
      add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hq1.le
    _ ≤ (2 : ℝ) ^ (q - 1) * ((1 / K) ^ q *
        ‖traj.hBar (t + 1) ω -
          fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q +
        M ^ q) :=
      mul_le_mul_of_nonneg_left (add_le_add hT₁q hT₂q) (by positivity)

omit [CompleteSpace E] in
private lemma ransomb_obj_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {η β : ℝ}
    (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (t : ℕ) :
    Integrable (fun ω ↦ f (traj.x t ω)) P :=
  integrable_of_continuous_comp_ae_mem hC_comp hf.continuous
    ((traj.x_adapted t).mono (ℱ.le t)) (ransomb_trajectory_feasibility hC_conv traj t)

private lemma ransomb_gap_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {η β : ℝ}
    (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (t : ℕ) :
    Integrable (fun ω ↦ frankWolfeGapGrad C f (traj.x t ω)) P :=
  integrable_of_continuous_comp_ae_mem hC_comp (continuous_frankWolfeGapGrad hC_comp hf)
    ((traj.x_adapted t).mono (ℱ.le t)) (ransomb_trajectory_feasibility hC_conv traj t)

private lemma ransomb_inner_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {η β : ℝ}
    (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (t : ℕ) :
    Integrable (fun ω ↦ inner ℝ (gradient f (traj.x t ω)) (traj.v t ω - traj.x t ω)) P := by
  have hcont : Continuous (fun p : E × E ↦ inner ℝ (gradient f p.1) (p.2 - p.1)) :=
    ((continuous_gradient_of_two hf).comp continuous_fst).inner (continuous_snd.sub continuous_fst)
  have hae : ∀ᵐ ω ∂P, (traj.x t ω, traj.v t ω) ∈ C ×ˢ C := by
    filter_upwards [ransomb_trajectory_feasibility hC_conv traj t] with ω hx
    exact ⟨hx, (traj.lmo_spec t ω).1⟩
  exact integrable_of_continuous_comp_ae_mem (hC_comp.prod hC_comp) hcont
    (((traj.x_adapted t).mono (ℱ.le t)).prodMk ((traj.v_adapted t).mono (ℱ.le t))) hae

/-- **Trajectory Integrability for RanSOM-B**:
on compact convex `C` with `0 < η < 1`, `ContDiff ℝ 2 f`, `HasNormCompatibility N κ`,
initial momentum integrability, and `(p, q)`-th oracle moment integrability (`1 < p`, `1 < q`),
every objective evaluation, dual gradient norm, Frank–Wolfe gap, LMO inner product, momentum
error norm, and centered Hessian residual `q`-th power along `traj` is `P`-integrable. -/
theorem ransomb_trajectory_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E}
    {κ η β p q : ℝ} (hN : HasNormCompatibility N κ) (hη0 : 0 < η) (hη1 : η < 1)
    (hp1 : 1 < p) (hq1 : 1 < q)
    (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hm0_int : Integrable (fun ω ↦ ‖traj.m 0 ω‖) P)
    (hg_int : ∀ t : ℕ,
      Integrable (fun ω ↦ ‖traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω)‖ ^ p) P)
    (hh_int : ∀ t : ℕ, Integrable (fun ω ↦
      ‖traj.hBar (t + 1) ω -
        fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q) P) :
    ∀ t : ℕ,
      Integrable (fun ω ↦ f (traj.x t ω)) P ∧
      Integrable (fun ω ↦ f (traj.x (t + 1) ω)) P ∧
      Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω))) P ∧
      Integrable (fun ω ↦ frankWolfeGapGrad C f (traj.x t ω)) P ∧
      Integrable (fun ω ↦ inner ℝ (gradient f (traj.x t ω)) (traj.v t ω - traj.x t ω)) P ∧
      Integrable (fun ω ↦ ‖traj.m t ω - gradient f (traj.x t ω)‖) P ∧
      Integrable (fun ω ↦ ‖((1 - traj.s t ω) / (1 / η - 1)) • traj.hBar (t + 1) ω -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))‖ ^ q) P := by
  have he_int : ∀ t : ℕ, Integrable (fun ω ↦ ‖traj.m t ω - gradient f (traj.x t ω)‖) P := by
    intro t
    induction t with
    | zero =>
      have hg0_int : Integrable (fun ω ↦ ‖gradient f (traj.x 0 ω)‖) P :=
        (integrable_of_continuous_comp_ae_mem hC_comp (continuous_gradient_of_two hf)
          ((traj.x_adapted 0).mono (ℱ.le 0))
          (ransomb_trajectory_feasibility hC_conv traj 0)).norm
      have hsm0 : StronglyMeasurable (fun ω ↦ ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖) :=
        (((traj.m_adapted 0).mono (ℱ.le 0)).sub
          ((continuous_gradient_of_two hf).comp_stronglyMeasurable
            ((traj.x_adapted 0).mono (ℱ.le 0)))).norm
      refine (hm0_int.add hg0_int).mono' hsm0.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_sub_le _ _
    | succ k ih =>
      have hξ_sm : StronglyMeasurable
          (fun ω ↦ traj.gBar (k + 1) ω - gradient f (traj.x (k + 1) ω)) :=
        ((traj.gBar_adapted k).mono (ℱ.le (k + 1))).sub
          ((continuous_gradient_of_two hf).comp_stronglyMeasurable
            ((traj.x_adapted (k + 1)).mono (ℱ.le (k + 1))))
      have hξ1 : Integrable
          (fun ω ↦ ‖traj.gBar (k + 1) ω - gradient f (traj.x (k + 1) ω)‖) P :=
        (integrable_of_norm_rpow hp1.le hξ_sm (hg_int k)).norm
      have hΨ_sm : StronglyMeasurable (fun ω ↦
          ((1 - traj.s k ω) / (1 / η - 1)) • traj.hBar (k + 1) ω -
            (gradient f (traj.x (k + 1) ω) - gradient f (traj.x k ω))) :=
        (stronglyMeasurable_ransomb_hess_residual traj hf k).mono (ℱ.le (k + 1))
      have hΨq := ransomb_hess_residual_rpow_integrable hC_comp hC_conv hη0 hη1 hq1 traj hf k
        (hh_int k)
      have hΨ1 : Integrable (fun ω ↦ ‖((1 - traj.s k ω) / (1 / η - 1)) • traj.hBar (k + 1) ω -
          (gradient f (traj.x (k + 1) ω) - gradient f (traj.x k ω))‖) P :=
        (integrable_of_norm_rpow hq1.le hΨ_sm hΨq).norm
      have he_sm : StronglyMeasurable
          (fun ω ↦ ‖traj.m (k + 1) ω - gradient f (traj.x (k + 1) ω)‖) :=
        (((traj.m_adapted (k + 1)).mono (ℱ.le (k + 1))).sub
          ((continuous_gradient_of_two hf).comp_stronglyMeasurable
            ((traj.x_adapted (k + 1)).mono (ℱ.le (k + 1))))).norm
      have hdom : Integrable
          (((fun ω ↦ |1 - β| * ‖traj.m k ω - gradient f (traj.x k ω)‖) +
            (fun ω ↦ |β| * ‖traj.gBar (k + 1) ω - gradient f (traj.x (k + 1) ω)‖)) +
            (fun ω ↦ |1 - β| * ‖((1 - traj.s k ω) / (1 / η - 1)) • traj.hBar (k + 1) ω -
              (gradient f (traj.x (k + 1) ω) - gradient f (traj.x k ω))‖)) P :=
        ((ih.const_mul _).add (hξ1.const_mul _)).add (hΨ1.const_mul _)
      refine hdom.mono' he_sm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hrec := error_recursion_step β (traj.m k ω) (traj.m (k + 1) ω)
        (traj.gBar (k + 1) ω) (((1 - traj.s k ω) / (1 / η - 1)) • traj.hBar (k + 1) ω)
        (gradient f (traj.x k ω)) (gradient f (traj.x (k + 1) ω))
      rw [traj.m_step k ω, sub_self, add_zero] at hrec
      rw [← traj.m_step k ω] at hrec
      rw [hrec]
      simp only [Pi.add_apply]
      calc
        ‖(1 - β) • (traj.m k ω - gradient f (traj.x k ω)) +
            β • (traj.gBar (k + 1) ω - gradient f (traj.x (k + 1) ω)) +
            (1 - β) • (((1 - traj.s k ω) / (1 / η - 1)) • traj.hBar (k + 1) ω -
              (gradient f (traj.x (k + 1) ω) - gradient f (traj.x k ω)))‖
          ≤ (‖(1 - β) • (traj.m k ω - gradient f (traj.x k ω))‖ +
              ‖β • (traj.gBar (k + 1) ω - gradient f (traj.x (k + 1) ω))‖) +
            ‖(1 - β) • (((1 - traj.s k ω) / (1 / η - 1)) • traj.hBar (k + 1) ω -
              (gradient f (traj.x (k + 1) ω) - gradient f (traj.x k ω)))‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = |1 - β| * ‖traj.m k ω - gradient f (traj.x k ω)‖ +
            |β| * ‖traj.gBar (k + 1) ω - gradient f (traj.x (k + 1) ω)‖ +
            |1 - β| * ‖((1 - traj.s k ω) / (1 / η - 1)) • traj.hBar (k + 1) ω -
              (gradient f (traj.x (k + 1) ω) - gradient f (traj.x k ω))‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
  intro t
  refine ⟨ransomb_obj_integrable hC_comp hC_conv traj hf t,
    ransomb_obj_integrable hC_comp hC_conv traj hf (t + 1), ?_,
    ransomb_gap_integrable hC_comp hC_conv traj hf t,
    ransomb_inner_integrable hC_comp hC_conv traj hf t,
    he_int t,
    ransomb_hess_residual_rpow_integrable hC_comp hC_conv hη0 hη1 hq1 traj hf t (hh_int t)⟩
  exact integrable_of_continuous_comp_ae_mem hC_comp
    ((continuous_dualNorm_of_compat hN).comp (continuous_gradient_of_two hf))
    ((traj.x_adapted t).mono (ℱ.le t)) (ransomb_trajectory_feasibility hC_conv traj t)

end FeasibilityAndIntegrability

/-! ### Trajectory-level Frank–Wolfe descent (Lemma 4.8 / D.3) -/

section TrajectoryDescent

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Trajectory-Level Constrained Descent Inequality (Lemma 4.8 / D.3)**:
for a `RanSombTrajectory` over compact convex `C` of `N`-diameter `≤ D`,
`0 < η < 1`, and local `(L₀, L₁)` Hessian smoothness,
`E[f(x_{t+1})] - E[f(x_t)] ≤ -η E[G_C(x_t)] + 2 κ D η E[‖e_t‖] + (2 D^2 (L₀ + L₁ G_C) / 2) η^2`.
-/
theorem ransomb_trajectory_descent {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ L₀ L₁ D η β : ℝ} (hN : HasNormCompatibility N κ) (hη0 : 0 < η) (hη1 : η < 1)
    (hD : 0 ≤ D) (hdiam : ∀ y ∈ C, ∀ z ∈ C, N (y - z) ≤ D)
    (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β)
    {f : E → ℝ} (hf : HasLocalL0L1HessianBound N L₀ L₁ f) (t : ℕ)
    (he_int : Integrable (fun ω ↦ ‖traj.m t ω - gradient f (traj.x t ω)‖) P) :
    let G_C := sSup ((fun x : E ↦ dualNorm N (gradient f x)) '' C)
    ∫ ω, f (traj.x (t + 1) ω) ∂P - ∫ ω, f (traj.x t ω) ∂P ≤
      -η * ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P +
        2 * κ * D * η * ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P +
        (2 * D ^ 2 * (L₀ + L₁ * G_C) / 2) * η ^ 2 := by
  intro G_C
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.1
  obtain ⟨_, _, hLeff_nn, hH⟩ := effective_smoothness_sSup hN hC_comp
    (set_nonempty_of_ranSomb traj) hf
  have hquad : ∀ x ∈ C, ∀ y ∈ C,
      f y ≤ f x + inner ℝ (gradient f x) (y - x) + ((L₀ + L₁ * G_C) / 2) * N (y - x) ^ 2 :=
    fun x hx y hy ↦
      quad_bound_of_hessian_bound_on_convex hN_zero hN hLeff_nn hC_conv hf.2.2.1 hH hx hy
  have hK : 0 < 1 / η - 1 := sub_pos.2 (one_lt_one_div hη0 hη1)
  have hlaw := traj.step_law t
  have hs_int : Integrable (traj.s t) P := hlaw.integrable_comp (f := fun x : ℝ ↦ x)
    (by simpa only [pow_one] using TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one hK 1)
  have hs2_int : Integrable (fun ω ↦ traj.s t ω ^ 2) P :=
    hlaw.integrable_comp (TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one hK 2)
  have hs_mean : ∫ ω, traj.s t ω ∂P = η := by
    have hcomp : ∫ ω, traj.s t ω ∂P = ∫ s, s ∂(ProbabilityTheory.betaMeasure 1 (1 / η - 1)) :=
      hlaw.integral_comp (f := id) aestronglyMeasurable_id
    rw [hcomp, betaMeasure_one_first_moment hη0 hη1]
  have hs_sec : ∫ ω, traj.s t ω ^ 2 ∂P ≤ 2 * η ^ 2 := by
    have hdes := betaMeasure_one_descentConst_le_two hK
    rw [descentConst_def, show (1 + (1 / η - 1))⁻¹ = η by field_simp [hη0.ne']; ring,
      div_le_iff₀ (sq_pos_of_pos hη0)] at hdes
    have hcomp : ∫ ω, traj.s t ω ^ 2 ∂P =
        ∫ s, s ^ 2 ∂(ProbabilityTheory.betaMeasure 1 (1 / η - 1)) :=
      hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
    rwa [hcomp]
  let Y₁ : Ω → ℝ := fun ω ↦ inner ℝ (gradient f (traj.x t ω)) (traj.v t ω - traj.x t ω)
  have hY₁_meas : Measurable[ℱ t] Y₁ :=
    ((((continuous_gradient_of_two hf.2.2.1).comp continuous_fst).inner
      (continuous_snd.sub continuous_fst)).comp_stronglyMeasurable
      ((traj.x_adapted t).prodMk (traj.v_adapted t))).measurable
  have hind₁ : IndepFun (traj.s t) Y₁ P := traj.step_indepFun_of_measurable hY₁_meas
  have hfx_int := ransomb_obj_integrable hC_comp hC_conv traj hf.2.2.1 t
  have hfxn_int := ransomb_obj_integrable hC_comp hC_conv traj hf.2.2.1 (t + 1)
  have hgap_int := ransomb_gap_integrable hC_comp hC_conv traj hf.2.2.1 t
  have hY₁_int : Integrable Y₁ P :=
    ransomb_inner_integrable hC_comp hC_conv traj hf.2.2.1 t
  have hsY₁_int : Integrable (fun ω ↦ traj.s t ω * Y₁ ω) P := hind₁.integrable_mul hs_int hY₁_int
  have hsY₁_mean : ∫ ω, traj.s t ω * Y₁ ω ∂P = η * ∫ ω, Y₁ ω ∂P := by
    rw [hind₁.integral_fun_mul_eq_mul_integral
      hs_int.aestronglyMeasurable hY₁_int.aestronglyMeasurable, hs_mean]
  let L_eff : ℝ := L₀ + L₁ * G_C
  have hmono : ∫ ω, f (traj.x (t + 1) ω) ∂P ≤
      ∫ ω, (f (traj.x t ω) + traj.s t ω * Y₁ ω + (L_eff / 2 * D ^ 2) * traj.s t ω ^ 2) ∂P := by
    refine integral_mono_ae hfxn_int ((hfx_int.add hsY₁_int).add (hs2_int.const_mul _)) ?_
    filter_upwards [ransomb_trajectory_feasibility hC_conv traj t,
      ransomb_trajectory_feasibility hC_conv traj (t + 1)] with ω hx0 hx1
    have hq := hquad (traj.x t ω) hx0 (traj.x (t + 1) ω) hx1
    have hdiff : traj.x (t + 1) ω - traj.x t ω = traj.s t ω • (traj.v t ω - traj.x t ω) := by
      rw [traj.x_step t ω, add_sub_cancel_left]
    rw [hdiff, inner_smul_right, map_smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs] at hq
    have hNd2 : N (traj.v t ω - traj.x t ω) ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (apply_nonneg N _) (hdiam _ (traj.lmo_spec t ω).1 _ hx0) 2
    have hquad_le : L_eff / 2 * (traj.s t ω ^ 2 * N (traj.v t ω - traj.x t ω) ^ 2) ≤
        (L_eff / 2 * D ^ 2) * traj.s t ω ^ 2 := by
      dsimp only [L_eff, G_C]
      rw [mul_left_comm, mul_comm (_ * D ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hNd2 (div_nonneg hLeff_nn zero_le_two))
        (sq_nonneg (traj.s t ω))
    change f (traj.x (t + 1) ω) ≤
      f (traj.x t ω) + traj.s t ω * Y₁ ω + (L_eff / 2 * D ^ 2) * traj.s t ω ^ 2
    dsimp [Y₁, L_eff] at hq ⊢
    linarith
  rw [integral_add (f := fun ω ↦ f (traj.x t ω) + traj.s t ω * Y₁ ω)
      (g := fun ω ↦ (L_eff / 2 * D ^ 2) * traj.s t ω ^ 2) (hfx_int.add hsY₁_int)
      (hs2_int.const_mul _),
    integral_add hfx_int hsY₁_int, hsY₁_mean, integral_const_mul] at hmono
  have hY₁_ae : ∀ᵐ ω ∂P, Y₁ ω ≤ -frankWolfeGapGrad C f (traj.x t ω) +
      κ * D * ‖traj.m t ω - gradient f (traj.x t ω)‖ := by
    filter_upwards [ransomb_trajectory_feasibility hC_conv traj t] with ω hx0
    have hlmo := (traj.lmo_spec t ω).inner_true_grad_sub_le_frankWolfeGapGrad
      hN_zero hN hdiam (f := f) hx0
    have hdual := hN.dualNorm_le (traj.m t ω - gradient f (traj.x t ω))
    have h1 : dualNorm N (traj.m t ω - gradient f (traj.x t ω)) * D ≤
        κ * D * ‖traj.m t ω - gradient f (traj.x t ω)‖ := by nlinarith
    dsimp [Y₁]
    linarith
  have hY₁_int_le : ∫ ω, Y₁ ω ∂P ≤ -∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P +
      κ * D * ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P := by
    have h1 := integral_mono_ae hY₁_int (hgap_int.neg.add (he_int.const_mul (κ * D))) hY₁_ae
    dsimp only [Pi.add_apply, Pi.neg_apply] at h1
    rwa [integral_add (f := fun ω ↦ -frankWolfeGapGrad C f (traj.x t ω))
        (g := fun ω ↦ κ * D * ‖traj.m t ω - gradient f (traj.x t ω)‖)
        hgap_int.neg (he_int.const_mul _),
      integral_neg (f := fun ω ↦ frankWolfeGapGrad C f (traj.x t ω)),
      integral_const_mul] at h1
  have hinner_mul : η * ∫ ω, Y₁ ω ∂P ≤ -η * ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P +
      κ * D * η * ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P := by
    have h1 := mul_le_mul_of_nonneg_left hY₁_int_le hη0.le
    linarith
  have hsec_mul : (L_eff / 2 * D ^ 2) * ∫ ω, traj.s t ω ^ 2 ∂P ≤
      (2 * D ^ 2 * L_eff / 2) * η ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hs_sec (by positivity : 0 ≤ L_eff / 2 * D ^ 2)
    linarith
  have he_nn : 0 ≤ κ * D * η * ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  dsimp only [L_eff] at hmono hsec_mul
  linarith [hmono, hinner_mul, hsec_mul, he_nn]

end TrajectoryDescent

/-! ### Martingale differences and unconditional Hessian error bounds -/

section MartingaleAndHessian

private lemma ransomb_grad_noise_isMartingaleDifference
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} {N : Seminorm ℝ E} {η : ℕ → ℝ} {β : ℝ}
    (traj : RanSombTrajectory P ℱ C η β) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {p q σg αg σh αh : ℝ} {B : ℕ}
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x (fun t ω ↦ traj.v t ω - traj.x t ω) traj.gBar traj.hBar)
    (hint : ∀ j, Integrable (fun ω ↦ traj.gBar (j + 1) ω - gradient f (traj.x (j + 1) ω)) P)
    (n : ℕ) (c : ℕ → ℝ) :
    MeasureTheory.IsMartingaleDifference (fun j ω ↦ if j < n then
      (c j) • (traj.gBar (j + 1) ω - gradient f (traj.x (j + 1) ω)) else 0) ℱ P := by
  have hbase : MeasureTheory.IsMartingaleDifference
      (fun j ω ↦ traj.gBar (j + 1) ω - gradient f (traj.x (j + 1) ω)) ℱ P := by
    rw [MeasureTheory.isMartingaleDifference_iff]
    exact ⟨fun j ↦ (traj.gBar_adapted j).sub
      ((continuous_gradient_of_two hf).comp_stronglyMeasurable (traj.x_adapted (j + 1))),
      hint, fun j ↦ condExp_eq_zero_of_postStep_eq_zero (traj.s_adapted j) (hnoise.grad_unbiased j)⟩
  have hsmul := hbase.smul_deterministic (fun j ↦ if j < n then c j else 0)
  rwa [← (by ext j ω; split_ifs <;> simp :
    (fun j ω ↦ (if j < n then c j else 0) •
      (traj.gBar (j + 1) ω - gradient f (traj.x (j + 1) ω))) =
    fun j ω ↦ if j < n then (c j) • (traj.gBar (j + 1) ω - gradient f (traj.x (j + 1) ω)) else 0)]

/-- **Martingale-Difference Property of Weighted RanSOM-B Hessian Correction Residuals**:
for a `RanSombTrajectory` over compact convex `C` with `0 < η < 1`,
`j ↦ if j < n then c j • (((1 - s_j) / (1 / η - 1)) • h̄_{j+1} - (∇f(x_{j+1}) - ∇f(x_j))) else 0`
is an `ℱ`-martingale difference via `HasAffineHeavyTailedNoise.hess_unbiased` and
`ransomb_stein_condExp_eq_zero`. -/
theorem ransomb_hess_corr_isMartingaleDifference
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} {η β : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {p q σg αg σh αh : ℝ} {B : ℕ}
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x (fun t ω ↦ traj.v t ω - traj.x t ω) traj.gBar traj.hBar)
    (hh_int : ∀ j, Integrable (fun ω ↦ traj.hBar (j + 1) ω -
      fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.v j ω - traj.x j ω)) P)
    (n : ℕ) (c : ℕ → ℝ) :
    MeasureTheory.IsMartingaleDifference (fun j ω ↦ if j < n then
      (c j) • (((1 - traj.s j ω) / (1 / η - 1)) • traj.hBar (j + 1) ω -
        (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))) else 0) ℱ P := by
  have hK : 0 < 1 / η - 1 := sub_pos.2 (one_lt_one_div hη0 hη1)
  let K : ℝ := 1 / η - 1
  have hstep : ∀ j : ℕ,
      Integrable (fun ω ↦ ((1 - traj.s j ω) / K) • traj.hBar (j + 1) ω -
        (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))) P ∧
      P[fun ω ↦ ((1 - traj.s j ω) / K) • traj.hBar (j + 1) ω -
          (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω)) | ℱ j] =ᵐ[P] 0 := by
    intro j
    let w : Ω → ℝ := fun ω ↦ (1 - traj.s j ω) / K
    let diff : Ω → E := fun ω ↦ traj.hBar (j + 1) ω -
      fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.v j ω - traj.x j ω)
    let T₁ : Ω → E := fun ω ↦ w ω • diff ω
    let T₂ : Ω → E := fun ω ↦
      w ω • fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.v j ω - traj.x j ω) -
        (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))
    have hw_post : Measurable[postStepFiltration ℱ traj.s j] w :=
      ((measurable_const.sub (comap_measurable (traj.s j))).div_const K).mono le_sup_right le_rfl
    have hw_mΩ : Measurable w :=
      hw_post.mono (postStepFiltration_le ℱ traj.s j (traj.s_adapted j)) le_rfl
    have hdiff_sm : StronglyMeasurable diff :=
      ((traj.hBar_adapted j).sub (stronglyMeasurable_fderiv_grad_diff traj hf j)).mono
        (ℱ.le (j + 1))
    have hT₁_int : Integrable T₁ P := by
      refine ((hh_int j).norm.const_mul (1 / K)).mono'
        (hw_mΩ.stronglyMeasurable.smul hdiff_sm).aestronglyMeasurable ?_
      filter_upwards [hasLaw_ae_mem_Icc_beta (traj.step_law j)] with ω hsω
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (beta_weight_abs_le_inv hK hsω) (norm_nonneg _)
    have hT₂_int : Integrable T₂ P :=
      ransomb_stein_term_integrable hC_comp hC_conv traj hf j
    have heq : (fun ω ↦ w ω • traj.hBar (j + 1) ω -
        (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))) = T₁ + T₂ := by
      ext ω; dsimp [T₁, T₂, w, diff]; rw [smul_sub, sub_add_sub_cancel]
    refine ⟨heq ▸ hT₁_int.add hT₂_int, ?_⟩
    have hT₁_post : P[T₁ | postStepFiltration ℱ traj.s j] =ᵐ[P] 0 := by
      have hpull := MeasureTheory.condExp_smul_of_aestronglyMeasurable_left (μ := P)
        (m := postStepFiltration ℱ traj.s j) hw_post.stronglyMeasurable.aestronglyMeasurable
        hT₁_int (hh_int j)
      filter_upwards [hpull, hnoise.hess_unbiased j] with ω h1 h2
      change P[T₁ | postStepFiltration ℱ traj.s j] ω = 0
      have h1' : P[T₁ | postStepFiltration ℱ traj.s j] ω =
          w ω • P[diff | postStepFiltration ℱ traj.s j] ω := h1
      have h2' : P[diff | postStepFiltration ℱ traj.s j] ω = 0 := h2
      rw [h1', h2', smul_zero]
    rw [heq]
    filter_upwards [MeasureTheory.condExp_add hT₁_int hT₂_int (ℱ j),
      condExp_eq_zero_of_postStep_eq_zero (traj.s_adapted j) hT₁_post,
      ransomb_stein_condExp_eq_zero traj hη0 hη1 hf j hT₂_int] with ω hadd h1 h2
    simp only [Pi.add_apply, Pi.zero_apply] at hadd h1 h2 ⊢
    rw [hadd, h1, h2, add_zero]
  have hbase : MeasureTheory.IsMartingaleDifference (fun j ω ↦
      ((1 - traj.s j ω) / K) • traj.hBar (j + 1) ω -
        (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))) ℱ P :=
    (MeasureTheory.isMartingaleDifference_iff.2
      ⟨fun j ↦ stronglyMeasurable_ransomb_hess_residual traj hf j,
       fun j ↦ (hstep j).1, fun j ↦ (hstep j).2⟩)
  have hsmul := hbase.smul_deterministic (fun j ↦ if j < n then c j else 0)
  rwa [← (by ext j ω; split_ifs <;> simp :
    (fun j ω ↦ (if j < n then c j else 0) • (((1 - traj.s j ω) / K) • traj.hBar (j + 1) ω -
      (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω)))) =
    fun j ω ↦ if j < n then (c j) • (((1 - traj.s j ω) / K) • traj.hBar (j + 1) ω -
      (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))) else 0)]

/-- **Batch-Resolved Unconditional `q`-th Moment Bound on RanSOM-B Hessian Correction Error**:
on compact convex `C` with `N`-diameter `≤ D` and `0 < η ≤ 1 / 2`, bounds
`E[‖Ψ_{j+1}‖^q]` via `betaMeasure_one_steinWeightMoment_le` (`M_w ≤ 4`),
`betaMeasure_one_steinPlusStepMoment_le` (`M_{ws} ≤ 7`), and `C_δ = correctionConst q 4 7`,
separating mini-batch HVP variance from single-step Stein discretization error. -/
theorem ransomb_hessian_error_moment_split_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ L₀ L₁ D η β p q σg αg σh αh : ℝ} {B : ℕ}
    (hN : HasNormCompatibility N κ) (hη0 : 0 < η) (hη_half : η ≤ 1 / 2)
    (hD : 0 ≤ D) (hdiam : ∀ y ∈ C, ∀ z ∈ C, N (y - z) ≤ D)
    (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β)
    {f : E → ℝ} (hf : HasLocalL0L1HessianBound N L₀ L₁ f)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x (fun t ω ↦ traj.v t ω - traj.x t ω) traj.gBar traj.hBar)
    (j : ℕ) (hh_int : Integrable (fun ω ↦
      ‖traj.hBar (j + 1) ω -
        fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.v j ω - traj.x j ω)‖ ^ q) P) :
    let G_C := sSup ((fun x : E ↦ dualNorm N (gradient f x)) '' C)
    ∫ ω, ‖((1 - traj.s j ω) / (1 / η - 1)) • traj.hBar (j + 1) ω -
        (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))‖ ^ q ∂P ≤
      (2 : ℝ) ^ (2 - q) * (correctionConst q 4 7 ^ q * η ^ q *
        (effectiveHessSigmaSplit κ D σh (L₀ + L₁ * G_C) q B ^ q +
          (D * αh / (B : ℝ) ^ ((q - 1) / q)) ^ q * G_C ^ q)) := by
  intro G_C
  have hη1 : η < 1 := lt_of_le_of_lt hη_half (by norm_num)
  have hK : 0 < 1 / η - 1 := sub_pos.2 (one_lt_one_div hη0 hη1)
  have hq1 := hnoise.q_gt_one
  have hq2 := hnoise.q_le_two
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hBpos : (0 : ℝ) < (B : ℝ) :=
    Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hnoise.batch_pos)
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.1
  obtain ⟨hG_nn, hG_le, hLeff_nn, hH⟩ := effective_smoothness_sSup hN hC_comp
    (set_nonempty_of_ranSomb traj) hf
  let K : ℝ := 1 / η - 1
  let L_eff : ℝ := L₀ + L₁ * G_C
  let w : Ω → ℝ := fun ω ↦ (1 - traj.s j ω) / K
  let diff : Ω → E := fun ω ↦ traj.hBar (j + 1) ω -
    fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.v j ω - traj.x j ω)
  let T₁ : Ω → E := fun ω ↦ w ω • diff ω
  let T₂ : Ω → E := fun ω ↦
    w ω • fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.v j ω - traj.x j ω) -
      (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))
  have hw_post : Measurable[postStepFiltration ℱ traj.s j] w :=
    ((measurable_const.sub (comap_measurable (traj.s j))).div_const K).mono le_sup_right le_rfl
  have hw_mΩ : Measurable w :=
    hw_post.mono (postStepFiltration_le ℱ traj.s j (traj.s_adapted j)) le_rfl
  have hdiff_sm : StronglyMeasurable diff :=
    ((traj.hBar_adapted j).sub (stronglyMeasurable_fderiv_grad_diff traj hf.2.2.1 j)).mono
      (ℱ.le (j + 1))
  have hT₁_norm_eq : ∀ ω, ‖T₁ ω‖ ^ q = |w ω| ^ q * ‖diff ω‖ ^ q := fun ω ↦ by
    dsimp [T₁]
    rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
  have hT₁_int : Integrable (fun ω ↦ ‖T₁ ω‖ ^ q) P := by
    refine (hh_int.const_mul ((1 / K) ^ q)).mono'
      ((Real.continuous_rpow_const hq0.le).comp_stronglyMeasurable
        (hw_mΩ.stronglyMeasurable.smul hdiff_sm).norm).aestronglyMeasurable ?_
    filter_upwards [hasLaw_ae_mem_Icc_beta (traj.step_law j)] with ω hsω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q), hT₁_norm_eq]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (beta_weight_abs_le_inv hK hsω) hq0.le)
      (Real.rpow_nonneg (norm_nonneg _) q)
  have hT₂_int : Integrable (fun ω ↦ ‖T₂ ω‖ ^ q) P := by
    obtain ⟨M, _, hT₂_ae⟩ := ransomb_stein_term_bound hC_comp hC_conv traj hf.2.2.1 j
    have hT₂_sm : StronglyMeasurable T₂ :=
      (hw_mΩ.stronglyMeasurable.smul
        ((stronglyMeasurable_fderiv_grad_diff traj hf.2.2.1 j).mono (ℱ.le (j + 1)))).sub
        (((continuous_gradient_of_two hf.2.2.1).comp_stronglyMeasurable
          ((traj.x_adapted (j + 1)).mono (ℱ.le (j + 1)))).sub
          ((continuous_gradient_of_two hf.2.2.1).comp_stronglyMeasurable
            ((traj.x_adapted j).mono (ℱ.le j))))
    refine Integrable.of_bound
      ((Real.continuous_rpow_const hq0.le).comp_stronglyMeasurable hT₂_sm.norm).aestronglyMeasurable
      (M ^ q) ?_
    filter_upwards [hT₂_ae] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
    exact Real.rpow_le_rpow (norm_nonneg _) hω hq0.le
  have hPsi_int : Integrable (fun ω ↦ ‖T₁ ω + T₂ ω‖ ^ q) P := by
    rw [show (fun ω ↦ ‖T₁ ω + T₂ ω‖ ^ q) = fun ω ↦ ‖((1 - traj.s j ω) / K) • traj.hBar (j + 1) ω -
        (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))‖ ^ q by
      ext ω; dsimp [T₁, T₂, w, diff]; rw [smul_sub, sub_add_sub_cancel]]
    exact ransomb_hess_residual_rpow_integrable hC_comp hC_conv hη0 hη1 hq1 traj hf.2.2.1 j hh_int
  have hcomb : ∫ ω, ‖T₁ ω + T₂ ω‖ ^ q ∂P ≤
      (2 : ℝ) ^ (q - 1) * (∫ ω, ‖T₁ ω‖ ^ q ∂P + ∫ ω, ‖T₂ ω‖ ^ q ∂P) := by
    have hm := integral_mono hPsi_int ((hT₁_int.add hT₂_int).const_mul ((2 : ℝ) ^ (q - 1)))
      fun ω ↦ (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hq0.le).trans
        (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hq1.le)
    simpa only [Pi.add_apply, integral_const_mul, integral_add hT₁_int hT₂_int] using hm
  have hwq_int : Integrable (fun ω ↦ |w ω| ^ q) P := by
    refine Integrable.of_bound
      (((continuous_abs.measurable.comp hw_mΩ).pow_const
        q).stronglyMeasurable).aestronglyMeasurable ((1 / K) ^ q) ?_
    filter_upwards [hasLaw_ae_mem_Icc_beta (traj.step_law j)] with ω hsω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    exact Real.rpow_le_rpow (abs_nonneg _) (beta_weight_abs_le_inv hK hsω) hq0.le
  have hwq_bound : ∫ ω, |w ω| ^ q ∂P ≤ 4 * η ^ q := by
    have hrew : (fun ω ↦ |w ω| ^ q) =
        fun ω ↦ η ^ q * |((1 - traj.s j ω) / K) / η| ^ q := by
      ext ω
      dsimp [w]
      have h1 : η ^ q * |((1 - traj.s j ω) / K) / η| ^ q =
          (η * |((1 - traj.s j ω) / K) / η|) ^ q :=
        (Real.mul_rpow hη0.le (abs_nonneg _)).symm
      have h2 : η * |((1 - traj.s j ω) / K) / η| = |(1 - traj.s j ω) / K| := by
        rw [abs_div, abs_of_pos hη0, mul_div_cancel₀ _ hη0.ne']
      rw [h1, h2]
    have hcont_w : Continuous (fun s : ℝ ↦ |((1 - s) / K) / η| ^ q) :=
      (((continuous_const.sub continuous_id).div_const K).div_const η).abs.rpow_const
        fun _ ↦ Or.inr hq0.le
    have hcomp : ∫ ω, |((1 - traj.s j ω) / K) / η| ^ q ∂P =
        ∫ s, |((1 - s) / K) / η| ^ q ∂(ProbabilityTheory.betaMeasure 1 K) :=
      (traj.step_law j).integral_comp hcont_w.aestronglyMeasurable
    rw [hrew, integral_const_mul, hcomp]
    have hmw := betaMeasure_one_steinWeightMoment_le hη0 hη1 hq1
    have h1η_pos : 0 < 1 - η := sub_pos.2 hη1
    have hinv_le : (1 - η)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ h1η_pos zero_lt_two]
      linarith
    have h4 : (1 - η) ^ (-q) ≤ 4 := by
      rw [Real.rpow_neg h1η_pos.le, ← Real.inv_rpow h1η_pos.le]
      exact (Real.rpow_le_rpow (inv_nonneg.2 h1η_pos.le) hinv_le hq0.le).trans
        ((Real.rpow_le_rpow_of_exponent_le one_le_two hq2).trans (by norm_num))
    calc
      η ^ q * ∫ s, |((1 - s) / K) / η| ^ q ∂(ProbabilityTheory.betaMeasure 1 K) ≤
          η ^ q * (1 - η) ^ (-q) :=
        mul_le_mul_of_nonneg_left hmw (Real.rpow_nonneg hη0.le q)
      _ ≤ η ^ q * 4 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hη0.le q)
      _ = 4 * η ^ q := by ring
  let c0 : ℝ := (2 : ℝ) ^ (2 - q) / (B : ℝ) ^ (q - 1)
  have hc0_nn : 0 ≤ c0 := div_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hBpos.le _)
  let Bq : ℝ := (B : ℝ) ^ ((q - 1) / q)
  have hBq_pos : 0 < Bq := Real.rpow_pos_of_pos hBpos _
  have hBq_pow : Bq ^ q = (B : ℝ) ^ (q - 1) := by
    dsimp [Bq]; rw [← Real.rpow_mul hBpos.le, div_mul_cancel₀ _ hq0.ne']
  have hT₁_mom : ∫ ω, ‖T₁ ω‖ ^ q ∂P ≤ 4 * (2 : ℝ) ^ (2 - q) * (η ^ q * ((D * σh / Bq) ^ q +
      (D * αh / Bq) ^ q * G_C ^ q)) := by
    have hm𝒢 := postStepFiltration_le ℱ traj.s j (traj.s_adapted j)
    have hmul_int : Integrable ((fun ω ↦ |w ω| ^ q) * fun ω ↦ ‖diff ω‖ ^ q) P :=
      hT₁_int.congr (ae_of_all _ fun ω ↦ hT₁_norm_eq ω)
    have hpull := MeasureTheory.condExp_mul_of_aestronglyMeasurable_left (μ := P)
      (m := postStepFiltration ℱ traj.s j)
      ((continuous_abs.measurable.comp hw_post).pow_const q).stronglyMeasurable.aestronglyMeasurable
      hmul_int hh_int
    have hσh_nn := hnoise.σh_nonneg
    have hαh_nn := hnoise.αh_nonneg
    have hcond_ae : P[fun ω ↦ ‖T₁ ω‖ ^ q | postStepFiltration ℱ traj.s j] ≤ᵐ[P]
        fun ω ↦ |w ω| ^ q * (c0 * (σh ^ q + αh ^ q * G_C ^ q) * D ^ q) := by
      filter_upwards [hpull, hnoise.hess_moment j,
        ransomb_trajectory_feasibility hC_conv traj (j + 1),
        ransomb_trajectory_feasibility hC_conv traj j] with ω hp hhess hx1 hx0
      change P[fun ω' ↦ ‖T₁ ω'‖ ^ q | postStepFiltration ℱ traj.s j] ω ≤ _
      have hp' : P[fun ω' ↦ |w ω'| ^ q * ‖diff ω'‖ ^ q | postStepFiltration ℱ traj.s j] ω =
          |w ω| ^ q * P[fun ω' ↦ ‖diff ω'‖ ^ q | postStepFiltration ℱ traj.s j] ω := hp
      simp_rw [hT₁_norm_eq]; rw [hp']
      have hgrad_le := Real.rpow_le_rpow (dualNorm_nonneg (hN.bddAbove _)) (hG_le _ hx1) hq0.le
      have hNd_le := Real.rpow_le_rpow (apply_nonneg N _)
        (hdiam _ (traj.lmo_spec j ω).1 _ hx0) hq0.le
      have hbase_le : c0 * (σh ^ q + αh ^ q * dualNorm N (gradient f (traj.x (j + 1) ω)) ^ q) *
            N (traj.v j ω - traj.x j ω) ^ q ≤ c0 * (σh ^ q + αh ^ q * G_C ^ q) * D ^ q := by
        gcongr
      exact mul_le_mul_of_nonneg_left (hhess.trans hbase_le) (Real.rpow_nonneg (abs_nonneg _) q)
    have hint_cond : ∫ ω, ‖T₁ ω‖ ^ q ∂P ≤
        (∫ ω, |w ω| ^ q ∂P) * (c0 * (σh ^ q + αh ^ q * G_C ^ q) * D ^ q) := by
      rw [← integral_condExp hm𝒢]
      exact (integral_mono_ae integrable_condExp (hwq_int.mul_const _) hcond_ae).trans_eq
        (integral_mul_const _ _)
    have hrew : (4 * η ^ q) * (c0 * (σh ^ q + αh ^ q * G_C ^ q) * D ^ q) =
        4 * (2 : ℝ) ^ (2 - q) * (η ^ q * ((D * σh / Bq) ^ q + (D * αh / Bq) ^ q * G_C ^ q)) := by
      dsimp [c0]
      rw [Real.div_rpow (mul_nonneg hD hnoise.σh_nonneg) hBq_pos.le,
        Real.div_rpow (mul_nonneg hD hnoise.αh_nonneg) hBq_pos.le,
        Real.mul_rpow hD hnoise.σh_nonneg, Real.mul_rpow hD hnoise.αh_nonneg, hBq_pow]
      field_simp [hBpos.ne']
    exact hint_cond.trans ((mul_le_mul_of_nonneg_right hwq_bound (by positivity)).trans_eq hrew)
  have hT₂_mom : ∫ ω, ‖T₂ ω‖ ^ q ∂P ≤ 7 * (η ^ q * (κ * D * L_eff) ^ q) := by
    let φ : ℝ → ℝ := fun u ↦ |((1 - u) / K) / η + u / η| ^ q
    have hφ_cont : Continuous φ :=
      ((((continuous_const.sub continuous_id).div_const K).div_const η).add
        (continuous_id.div_const η)).abs.rpow_const fun _ ↦ Or.inr hq0.le
    have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 K) :=
      ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hK
    have hφ_beta : Integrable φ (ProbabilityTheory.betaMeasure 1 K) := by
      refine Integrable.of_bound hφ_cont.aestronglyMeasurable ((1 / (1 - η) + 1 / η) ^ q) ?_
      filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure 1 K] with s hs
      have h1η : 0 < 1 - η := sub_pos.2 hη1
      have hKη : K * η = 1 - η := by dsimp [K]; field_simp [hη0.ne']
      have hpos : 0 ≤ ((1 - s) / K) / η + s / η :=
        add_nonneg (div_nonneg (div_nonneg (sub_nonneg.2 hs.2) hK.le) hη0.le)
          (div_nonneg hs.1 hη0.le)
      dsimp [φ]
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q), abs_of_nonneg hpos]
      rw [div_div, hKη] at hpos ⊢
      exact Real.rpow_le_rpow hpos (add_le_add (div_le_div_of_nonneg_right (sub_le_self 1 hs.1)
        h1η.le) (div_le_div_of_nonneg_right hs.2 hη0.le)) hq0.le
    have hφ_int : Integrable (fun ω ↦ φ (traj.s j ω)) P := (traj.step_law j).integrable_comp hφ_beta
    have hpt_ae : ∀ᵐ ω ∂P, ‖T₂ ω‖ ^ q ≤ (η ^ q * (κ * D * L_eff) ^ q) * φ (traj.s j ω) := by
      filter_upwards [ransomb_trajectory_feasibility hC_conv traj j,
        ransomb_trajectory_feasibility hC_conv traj (j + 1),
        hasLaw_ae_mem_Icc_beta (traj.step_law j)] with ω hx0 hx1 hs
      have hNd : N (traj.v j ω - traj.x j ω) ≤ D := hdiam _ (traj.lmo_spec j ω).1 _ hx0
      have h1 : ‖w ω • fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.v j ω - traj.x j ω)‖ ≤
          |w ω| * (κ * D * L_eff) := by
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc
          ‖fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.v j ω - traj.x j ω)‖ ≤
              κ * dualNorm N (fderiv ℝ (gradient f) (traj.x (j + 1) ω)
                (traj.v j ω - traj.x j ω)) := hN.norm_le_mul_dualNorm _
          _ ≤ κ * (geomOpNorm N (fderiv ℝ (gradient f) (traj.x (j + 1) ω)) *
                N (traj.v j ω - traj.x j ω)) :=
              mul_le_mul_of_nonneg_left (dualNorm_apply_le_geomOpNorm hN_zero hN _ _) hκ0
          _ ≤ κ * (L_eff * D) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (hH _ hx1) hNd (apply_nonneg N _) hLeff_nn) hκ0
          _ = κ * D * L_eff := by ring
      have h2 : ‖gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω)‖ ≤
          |traj.s j ω| * (κ * D * L_eff) := by
        have hg := grad_sub_norm_le_of_hessian_bound_on_convex hN_zero hN hLeff_nn hC_conv
          hf.2.2.1 hH hx0 hx1
        rw [show traj.x (j + 1) ω - traj.x j ω = traj.s j ω • (traj.v j ω - traj.x j ω) by
          rw [traj.x_step j ω, add_sub_cancel_left], map_smul_eq_mul, Real.norm_eq_abs] at hg
        calc
          ‖gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω)‖ ≤
              κ * L_eff * (|traj.s j ω| * N (traj.v j ω - traj.x j ω)) := hg
          _ ≤ κ * L_eff * (|traj.s j ω| * D) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hNd (abs_nonneg (traj.s j ω)))
                (mul_nonneg hκ0 hLeff_nn)
          _ = |traj.s j ω| * (κ * D * L_eff) := by ring
      have hnorm : ‖T₂ ω‖ ≤ (|w ω| + |traj.s j ω|) * (κ * D * L_eff) :=
        (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      have hw_nn : 0 ≤ w ω := div_nonneg (sub_nonneg.2 hs.2) hK.le
      rw [show |w ω| + |traj.s j ω| = η * |((1 - traj.s j ω) / K) / η + traj.s j ω / η| by
        rw [abs_of_nonneg hw_nn, abs_of_nonneg hs.1,
          abs_of_nonneg (add_nonneg (div_nonneg hw_nn hη0.le) (div_nonneg hs.1 hη0.le))]
        dsimp [w]; field_simp [hη0.ne']] at hnorm
      have hrpow := Real.rpow_le_rpow (norm_nonneg _) hnorm hq0.le
      rw [mul_assoc, Real.mul_rpow hη0.le (by positivity),
        Real.mul_rpow (abs_nonneg _) (by positivity)] at hrpow
      exact hrpow.trans_eq (by dsimp [φ]; ring)
    have hseven : (5 - 4 * η) / (1 - η ^ 2) ≤ 7 := by
      rw [div_le_iff₀ (by nlinarith)]; nlinarith [sq_nonneg η]
    have hbeta_le := (betaMeasure_one_steinPlusStepMoment_le hη0 hη1 hq1 hq2).trans hseven
    rw [← (traj.step_law j).integral_comp hφ_cont.aestronglyMeasurable] at hbeta_le
    have hmono := integral_mono_ae hT₂_int (hφ_int.const_mul _) hpt_ae
    rw [integral_const_mul] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_left hbeta_le (by positivity)).trans_eq (by ring))
  have hsig_rpow : (D * σh / Bq) ^ q + (κ * D * L_eff) ^ q ≤
      effectiveHessSigmaSplit κ D σh L_eff q B ^ q := by
    refine (rpow_add_rpow_le_add_rpow (div_nonneg (mul_nonneg hD hnoise.σh_nonneg) hBq_pos.le)
      (mul_nonneg (mul_nonneg hκ0 hD) hLeff_nn) hq1.le).trans_eq ?_
    congr 1; dsimp [Bq]; rw [effectiveHessSigmaSplit_def]; ring
  have h2q1 : 4 * (2 : ℝ) ^ (2 - q) ≤ 28 := by
    have h2 : (2 : ℝ) ^ (2 - q) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    linarith [show (2 : ℝ) ^ (1 : ℝ) = 2 by norm_num]
  have hstep1 : ∫ ω, ‖T₁ ω‖ ^ q ∂P + ∫ ω, ‖T₂ ω‖ ^ q ∂P ≤
      28 * (η ^ q * (effectiveHessSigmaSplit κ D σh L_eff q B ^ q +
        (D * αh / Bq) ^ q * G_C ^ q)) := by
    have hσh_nn := hnoise.σh_nonneg
    have hαh_nn := hnoise.αh_nonneg
    have hT₁_28 := hT₁_mom.trans (mul_le_mul_of_nonneg_right h2q1 (by positivity))
    have hT₂_28 := hT₂_mom.trans
      (mul_le_mul_of_nonneg_right (by norm_num : (7 : ℝ) ≤ 28) (by positivity))
    calc
      ∫ ω, ‖T₁ ω‖ ^ q ∂P + ∫ ω, ‖T₂ ω‖ ^ q ∂P ≤
          28 * (η ^ q * ((D * σh / Bq) ^ q + (D * αh / Bq) ^ q * G_C ^ q)) +
            28 * (η ^ q * (κ * D * L_eff) ^ q) := add_le_add hT₁_28 hT₂_28
      _ = 28 * (η ^ q * (((D * σh / Bq) ^ q + (κ * D * L_eff) ^ q) +
            (D * αh / Bq) ^ q * G_C ^ q)) := by ring
      _ ≤ 28 * (η ^ q * (effectiveHessSigmaSplit κ D σh L_eff q B ^ q +
            (D * αh / Bq) ^ q * G_C ^ q)) := by gcongr
  have hconst : (2 : ℝ) ^ (q - 1) * 28 = (2 : ℝ) ^ (2 - q) * correctionConst q 4 7 ^ q := by
    rw [correctionConst_def,
      max_eq_right (Real.rpow_le_rpow (by norm_num) (by norm_num) (one_div_nonneg.2 hq0.le)),
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow zero_le_two (by positivity),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7),
      one_div_mul_cancel hq0.ne', Real.rpow_one,
      show (1 - 1 / q) * q = q - 1 by field_simp [hq0.ne']]
    have h4 : (2 : ℝ) ^ (2 - q) * (2 : ℝ) ^ q = 4 := by
      rw [← Real.rpow_add zero_lt_two, show (2 - q) + q = (2 : ℝ) by ring]; norm_num
    calc
      (2 : ℝ) ^ (q - 1) * 28 = 4 * ((2 : ℝ) ^ (q - 1) * 7) := by ring
      _ = ((2 : ℝ) ^ (2 - q) * (2 : ℝ) ^ q) * ((2 : ℝ) ^ (q - 1) * 7) := by rw [h4]
      _ = (2 : ℝ) ^ (2 - q) * ((2 : ℝ) ^ q * (2 : ℝ) ^ (q - 1) * 7) := by ring
  rw [show (fun ω ↦ ‖((1 - traj.s j ω) / K) • traj.hBar (j + 1) ω -
      (gradient f (traj.x (j + 1) ω) - gradient f (traj.x j ω))‖ ^ q) =
      fun ω ↦ ‖T₁ ω + T₂ ω‖ ^ q by
    ext ω; dsimp [T₁, T₂, w, diff]; rw [smul_sub, sub_add_sub_cancel]]
  have hstep2 := (hcomb.trans (mul_le_mul_of_nonneg_left hstep1 (by positivity))).trans_eq
    (by ring : (2 : ℝ) ^ (q - 1) * (28 * (η ^ q * (effectiveHessSigmaSplit κ D σh L_eff q B ^ q +
        (D * αh / Bq) ^ q * G_C ^ q))) =
      ((2 : ℝ) ^ (q - 1) * 28) * (η ^ q * (effectiveHessSigmaSplit κ D σh L_eff q B ^ q +
        (D * αh / Bq) ^ q * G_C ^ q)))
  rw [hconst] at hstep2
  exact hstep2.trans_eq (by dsimp [Bq, L_eff]; ring)

end MartingaleAndHessian

/-! ### End-to-end 3-rate convergence for constrained RanSOM-B -/

section ConstrainedConvergence

private lemma ransomb_convergence_bounded_moments_of_eta_bar
    {p q C_init_gap C_init_mom c₁ c₂ C_smooth η_bar : ℝ}
    {T : ℕ} (hT : 1 ≤ T) (hp1 : 1 < p) (hq1 : 1 < q)
    (hgap : 0 < C_init_gap) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hsm : 0 < C_smooth) (hηb : 0 < η_bar) :
    let A := (p - 1) / p
    let K := 1 / q
    let C_mom := (c₁ ^ K * c₂ ^ A) ^ (1 / (A + K))
    let η₁ := (C_init_gap / (2 * C_mom * (T : ℝ))) ^ ((A + K) / (2 * A + K))
    let η₂ := Real.sqrt (C_init_gap / (C_smooth * (T : ℝ)))
    let η := min η₁ (min η₂ η_bar)
    let β := (c₂ * η / c₁) ^ (1 / (A + K))
    ∀ {Gap_avg : ℝ},
      Gap_avg ≤ C_init_gap / ((T : ℝ) * η) + C_init_mom / ((T : ℝ) * β) +
        c₁ * β ^ A + c₂ * η * β ^ (-K) + C_smooth * η →
      C_init_mom / ((T : ℝ) * β) ≤ C_init_gap / ((T : ℝ) * η) →
      Gap_avg ≤
        3 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
          (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) +
        3 * Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
        (2 * C_init_gap / η_bar) * (T : ℝ) ^ (-1 : ℝ) := by
  intro A K C_mom η₁ η₂ η β Gap_avg hmaster hinit
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hA : 0 < A := div_pos (sub_pos.2 hp1) hp0
  have hK : 0 < K := one_div_pos.2 hq0
  have hAK : 0 < A + K := add_pos hA hK
  have h2AK : 0 < 2 * A + K := by linarith
  have hCmom : 0 < C_mom := Real.rpow_pos_of_pos (by positivity) _
  have hη₁ : 0 < η₁ := Real.rpow_pos_of_pos (by positivity) _
  have hη₂ : 0 < η₂ := Real.sqrt_pos.2 (by positivity)
  have hcor := ransome_convergence_bounded_moments (η_bar := η_bar) hT hp1 hq1 hgap hc₁ hc₂ hsm hηb
    (G_avg := Gap_avg - C_init_gap / ((T : ℝ) * η)) (by linarith)
  have hmin_split : 1 / η ≤ 1 / η₁ + 1 / η₂ + 1 / η_bar := by
    dsimp [η]
    have s1 := one_div_min_le_add hη₁ (lt_min hη₂ hηb)
    have s2 := one_div_min_le_add hη₂ hηb
    linarith
  have hdrift_split : C_init_gap / ((T : ℝ) * η) ≤
      C_init_gap / ((T : ℝ) * η₁) + C_init_gap / ((T : ℝ) * η₂) +
        C_init_gap / ((T : ℝ) * η_bar) := by
    have hmul := mul_le_mul_of_nonneg_left hmin_split (by positivity : 0 ≤ C_init_gap / (T : ℝ))
    have hrew : ∀ x : ℝ, C_init_gap / (T : ℝ) * (1 / x) = C_init_gap / ((T : ℝ) * x) := fun x ↦ by
      field_simp
    simpa only [mul_add, hrew] using hmul
  have hrate1 : C_init_gap / ((T : ℝ) * η₁) =
      C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
        (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) := by
    dsimp [η₁]
    rw [div_mul_eq_div_div, ← div_div, Real.div_rpow (by positivity) hTpos.le, div_eq_mul_inv,
      div_eq_mul_inv, inv_div, div_eq_mul_inv, ← Real.rpow_neg (by positivity),
      show -((A + K) / (2 * A + K)) = -(A + K) / (2 * A + K) by ring]
    have hTexp : (T : ℝ)⁻¹ * (T : ℝ) ^ ((A + K) / (2 * A + K)) =
        (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) := by
      conv_lhs => rw [← Real.rpow_neg_one (T : ℝ), ← Real.rpow_add hTpos]
      congr 1; dsimp [A, K]; field_simp [hp0.ne', hq0.ne', h2AK.ne']; ring
    rw [← hTexp]; ring
  have hrate2 : C_init_gap / ((T : ℝ) * η₂) =
      Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp [η₂]
    rw [Real.sqrt_div hgap.le, Real.sqrt_mul hsm.le]
    have hgap_half : C_init_gap / Real.sqrt C_init_gap = Real.sqrt C_init_gap := by
      rw [div_eq_iff (Real.sqrt_ne_zero'.2 hgap), Real.mul_self_sqrt hgap.le]
    rw [show C_init_gap / ((T : ℝ) * (Real.sqrt C_init_gap /
          (Real.sqrt C_smooth * Real.sqrt (T : ℝ)))) =
        (C_init_gap / Real.sqrt C_init_gap) * Real.sqrt C_smooth *
          ((T : ℝ)⁻¹ * Real.sqrt (T : ℝ)) by
        simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring,
      hgap_half, ← Real.sqrt_mul hgap.le, ← Real.rpow_neg_one, Real.sqrt_eq_rpow (T : ℝ),
      ← Real.rpow_add hTpos]
    congr 2; norm_num
  have hrate3 : C_init_gap / ((T : ℝ) * η_bar) = (C_init_gap / η_bar) * (T : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; ring
  have htot : Gap_avg ≤
      (2 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
          (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) +
        2 * Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
        (C_init_gap / η_bar) * (T : ℝ) ^ (-1 : ℝ)) +
      C_init_gap / ((T : ℝ) * η) := by
    have hcor' : Gap_avg - C_init_gap / ((T : ℝ) * η) ≤
        2 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
          (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) +
        2 * Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
        (C_init_gap / η_bar) * (T : ℝ) ^ (-1 : ℝ) := hcor
    linarith [hcor']
  have h2eta : (2 * C_init_gap / η_bar) * (T : ℝ) ^ (-1 : ℝ) =
      2 * ((C_init_gap / η_bar) * (T : ℝ) ^ (-1 : ℝ)) := by ring
  linarith [htot, hdrift_split, hrate1, hrate2, hrate3, h2eta]

private lemma hasAffineHeavyTailedNoise_on_compact {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} {f : E → ℝ} {κ η β p q σg αg σh αh G_C : ℝ} {B : ℕ}
    (hN : HasNormCompatibility N κ) (hG : 0 ≤ G_C)
    (hG_le : ∀ x ∈ C, dualNorm N (gradient f x) ≤ G_C)
    (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x (fun t ω ↦ traj.v t ω - traj.x t ω) traj.gBar traj.hBar) :
    HasAffineHeavyTailedNoise P ℱ N f p q (σg + αg * G_C) 0 (σh + αh * G_C) 0 B
      traj.s traj.x (fun t ω ↦ traj.v t ω - traj.x t ω) traj.gBar traj.hBar := by
  have hp0 := zero_lt_one.trans hnoise.p_gt_one
  have hq0 := zero_lt_one.trans hnoise.q_gt_one
  have hpow : ∀ {r σ α : ℝ} (hr1 : 1 ≤ r) (hσ : 0 ≤ σ) (hα : 0 ≤ α) {g : ℝ},
      0 ≤ g → g ≤ G_C → σ ^ r + α ^ r * g ^ r ≤ (σ + α * G_C) ^ r := by
    intro r σ α hr1 hσ hα g hg0 hgG
    have hm : α ^ r * g ^ r ≤ (α * G_C) ^ r := by
      rw [Real.mul_rpow hα hG]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hg0 hgG (zero_le_one.trans hr1))
        (by positivity)
    linarith [rpow_add_rpow_le_add_rpow hσ (mul_nonneg hα hG) hr1]
  refine ⟨hnoise.batch_pos, hnoise.p_gt_one, hnoise.p_le_two, hnoise.q_gt_one, hnoise.q_le_two,
    add_nonneg hnoise.σg_nonneg (mul_nonneg hnoise.αg_nonneg hG), le_rfl,
    add_nonneg hnoise.σh_nonneg (mul_nonneg hnoise.αh_nonneg hG), le_rfl,
    hnoise.grad_unbiased, hnoise.hess_unbiased, fun t ↦ ?_, fun t ↦ ?_⟩
  · filter_upwards [hnoise.grad_moment t,
      ransomb_trajectory_feasibility hC_conv traj (t + 1)] with ω hω hx
    refine hω.trans ?_; simp only [Real.zero_rpow hp0.ne', zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (hpow hnoise.p_gt_one.le hnoise.σg_nonneg hnoise.αg_nonneg
      (dualNorm_nonneg (hN.bddAbove _)) (hG_le _ hx)) (by positivity)
  · filter_upwards [hnoise.hess_moment t,
      ransomb_trajectory_feasibility hC_conv traj (t + 1)] with ω hω hx
    refine hω.trans ?_; simp only [Real.zero_rpow hq0.ne', zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow hnoise.q_gt_one.le
      hnoise.σh_nonneg hnoise.αh_nonneg (dualNorm_nonneg (hN.bddAbove _)) (hG_le _ hx))
      (by positivity)) (Real.rpow_nonneg (apply_nonneg N _) q)

/-- **End-to-End 3-Rate Convergence for Constrained RanSOM-B
(Theorem 4.9 / D.4, Eq. 1029)**:
for a `RanSombTrajectory` over a compact convex set `C` of `N`-diameter `≤ D`,
`HasLocalL0L1HessianBound N L₀ L₁ f`, and `HasAffineHeavyTailedNoise`, the average Frank–Wolfe gap
satisfies the 3-rate convergence bound with effective constants over `C` and `C_δ =
  correctionConst q 4 7`. -/
theorem ransomb_trajectory_convergence
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ fStar L₀ L₁ D Δ₀ p q σg αg σh αh : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hΔ₀ : 0 < Δ₀) (hL₀ : 0 < L₀) (hD_pos : 0 < D)
    (hσg : 0 < σg) (hαg : 0 ≤ αg) (hσh : 0 ≤ σh) (hαh : 0 ≤ αh)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hq2 : q ≤ 2) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (hdiam : ∀ y ∈ C, ∀ z ∈ C, N (y - z) ≤ D)
    {f : E → ℝ} (hf_obj : IsWellDefinedObjective f fStar)
    (hf : HasLocalL0L1HessianBound N L₀ L₁ f) :
    let A := (p - 1) / p
    let K := 1 / q
    let G_C := sSup ((fun x : E ↦ dualNorm N (gradient f x)) '' C)
    let L_eff := L₀ + L₁ * G_C
    let σg_eff := σg + αg * G_C
    let σh_eff := σh + αh * G_C
    let C_δ := correctionConst q 4 7
    let sigmaEff := effectiveHessSigmaSplit κ D σh_eff L_eff q B
    let c₁ := 2 * κ * D * 4 * σg_eff / (B : ℝ) ^ A
    let c₂ := 2 * κ * D * 4 * C_δ * sigmaEff
    let C_smooth := D ^ 2 * L_eff
    let C_mom := (c₁ ^ K * c₂ ^ A) ^ (1 / (A + K))
    let η₁ := (Δ₀ / (2 * C_mom * (T : ℝ))) ^ ((A + K) / (2 * A + K))
    let η₂ := Real.sqrt (Δ₀ / (C_smooth * (T : ℝ)))
    let η_bar := min (1 / 2) (c₁ / c₂)
    let η := min η₁ (min η₂ η_bar)
    let β := (c₂ * η / c₁) ^ (1 / (A + K))
    ∀ (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β),
      HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
        traj.s traj.x (fun t ω ↦ traj.v t ω - traj.x t ω) traj.gBar traj.hBar →
      ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀ →
      (2 * κ * D * ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) / ((T : ℝ) * β) ≤
        Δ₀ / ((T : ℝ) * η) →
      Integrable (fun ω ↦ ‖traj.m 0 ω‖) P →
      (∀ t, Integrable (fun ω ↦ ‖traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω)‖ ^ p) P) →
      (∀ t, Integrable (fun ω ↦
        ‖traj.hBar (t + 1) ω -
          fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q) P) →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P ≤
        3 * Δ₀ * (Δ₀ / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
          (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) +
        3 * Real.sqrt (Δ₀ * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
        (2 * Δ₀ / η_bar) * (T : ℝ) ^ (-1 : ℝ) := by
  intro A K G_C L_eff σg_eff σh_eff C_δ sigmaEff c₁ c₂ C_smooth C_mom η₁ η₂ η_bar η β
    traj hnoise hΔ_le he0_supp hm0_int hg_int hh_int
  have hκpos := zero_lt_one.trans_le hN.1
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hA : 0 < A := div_pos (sub_pos.2 hp1) hp0
  have hK : 0 < K := one_div_pos.2 hq0
  obtain ⟨hG_nn, hG_le, _, _⟩ := effective_smoothness_sSup hN hC_comp
    (set_nonempty_of_ranSomb traj) hf
  have hLeff_pos : 0 < L_eff := add_pos_of_pos_of_nonneg hL₀ (mul_nonneg hf.2.1 hG_nn)
  have hσg_eff : 0 < σg_eff := add_pos_of_pos_of_nonneg hσg (mul_nonneg hαg hG_nn)
  have hσh_eff : 0 ≤ σh_eff := add_nonneg hσh (mul_nonneg hαh hG_nn)
  have hCδ : 0 < C_δ := by dsimp [C_δ]; rw [correctionConst_def]; positivity
  have hsig : 0 < sigmaEff := by
    dsimp [sigmaEff]; rw [effectiveHessSigmaSplit_def]
    exact mul_pos hD_pos (add_pos_of_nonneg_of_pos (div_nonneg hσh_eff (by positivity))
      (mul_pos hκpos hLeff_pos))
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  have hsm : 0 < C_smooth := by dsimp [C_smooth]; positivity
  have hηb : 0 < η_bar := lt_min (by norm_num) (div_pos hc₁ hc₂)
  have hη0 : 0 < η := lt_min (Real.rpow_pos_of_pos (by positivity) _)
    (lt_min (Real.sqrt_pos.2 (by positivity)) hηb)
  have hη_half : η ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη1 : η < 1 := lt_of_le_of_lt hη_half (by norm_num)
  have hη_ratio : η ≤ c₁ / c₂ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hβ0 : 0 < β := Real.rpow_pos_of_pos (by positivity) _
  have hβ1 : β ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ (one_div_nonneg.2 (add_pos hA hK).le)
    rw [div_le_one hc₁]
    exact (mul_le_mul_of_nonneg_left hη_ratio hc₂.le).trans_eq (mul_div_cancel₀ c₁ hc₂.ne')
  have hint_all := ransomb_trajectory_integrable hC_comp hC_conv hN hη0 hη1 hp1 hq1 traj
    hf.2.2.1 hm0_int hg_int hh_int
  have hnoise_eff := hasAffineHeavyTailedNoise_on_compact hC_conv hN hG_nn hG_le traj hnoise
  have hdesc_sum : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P ≤
      Δ₀ / ((T : ℝ) * η) + 2 * κ * D * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P) + C_smooth * η := by
    have hsum := Finset.sum_le_sum (s := Finset.range T) fun t _ ↦
      ransomb_trajectory_descent hC_comp hC_conv hN_zero hN hη0 hη1 hD_pos.le hdiam traj
        hf t (hint_all t).2.2.2.2.2.1
    rw [Finset.sum_range_sub (fun t ↦ ∫ ω, f (traj.x t ω) ∂P) T] at hsum
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum
    have hfT : fStar ≤ ∫ ω, f (traj.x T ω) ∂P := by
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono (integrable_const fStar) (hint_all T).1 (fun ω ↦ hf_obj (traj.x T ω))
    have hscaled : η * ∑ t ∈ Finset.range T, ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P ≤
        Δ₀ + 2 * κ * D * η *
          ∑ t ∈ Finset.range T, ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P +
          (T : ℝ) * C_smooth * η ^ 2 := by dsimp [C_smooth]; linarith [hsum, hfT, hΔ_le]
    have hdiv := div_le_div_of_nonneg_right hscaled (mul_pos hTpos hη0).le
    rw [show (η * ∑ t ∈ Finset.range T, ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P) /
          ((T : ℝ) * η) =
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P by
        field_simp [hTpos.ne', hη0.ne'],
      show (Δ₀ + 2 * κ * D * η *
            ∑ t ∈ Finset.range T, ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P +
            (T : ℝ) * C_smooth * η ^ 2) / ((T : ℝ) * η) =
          Δ₀ / ((T : ℝ) * η) + 2 * κ * D * ((1 / (T : ℝ)) *
            ∑ t ∈ Finset.range T, ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P) +
            C_smooth * η by field_simp [hTpos.ne', hη0.ne']] at hdiv
    exact hdiv
  let e : ℕ → Ω → E := fun k ω ↦ traj.m k ω - gradient f (traj.x k ω)
  let ξ : ℕ → Ω → E := fun k ω ↦ traj.gBar k ω - gradient f (traj.x k ω)
  let Ψ : ℕ → Ω → E := fun k ω ↦ ((1 - traj.s (k - 1) ω) / (1 / η - 1)) • traj.hBar k ω -
    (gradient f (traj.x k ω) - gradient f (traj.x (k - 1) ω))
  have hξ_int_single : ∀ j, Integrable (fun ω ↦ traj.gBar (j + 1) ω -
      gradient f (traj.x (j + 1) ω)) P := fun j ↦ integrable_of_norm_rpow hp1.le
    (((traj.gBar_adapted j).sub ((continuous_gradient_of_two hf.2.2.1).comp_stronglyMeasurable
      (traj.x_adapted (j + 1)))).mono (ℱ.le (j + 1))) (hg_int j)
  have hh_int_single : ∀ j, Integrable (fun ω ↦ traj.hBar (j + 1) ω -
      fderiv ℝ (gradient f) (traj.x (j + 1) ω) (traj.v j ω - traj.x j ω)) P := fun j ↦
    integrable_of_norm_rpow hq1.le (((traj.hBar_adapted j).sub
      (stronglyMeasurable_fderiv_grad_diff traj hf.2.2.1 j)).mono (ℱ.le (j + 1))) (hh_int j)
  have hstep_bound : ∀ t < T - 1, ∫ ω, ‖e (t + 1) ω‖ ∂P ≤
      (1 - β) ^ (t + 1) * ∫ ω, ‖e 0 ω‖ ∂P +
        4 * β ^ (1 - 1 / p) / (B : ℝ) ^ ((p - 1) / p) * σg_eff +
        4 * β * 0 / (B : ℝ) ^ ((p - 1) / p) *
          ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * (0 : ℝ) +
        4 * (1 - β) * η * β ^ (-(1 / q)) * C_δ * sigmaEff +
        4 * (1 - β) * η * C_δ * 0 * ∑ j ∈ Finset.range (t + 1), (1 - β) ^ (t - j) * (0 : ℝ) := by
    intro t _
    have hstep_rec : ∀ k ≤ t, ∀ ω, e (k + 1) ω =
        (1 - β) • e k ω + β • ξ (k + 1) ω + (1 - β) • Ψ (k + 1) ω := fun k _ ω ↦ by
      have hr := error_recursion_step β (traj.m k ω) (traj.m (k + 1) ω) (traj.gBar (k + 1) ω)
        (((1 - traj.s k ω) / (1 / η - 1)) • traj.hBar (k + 1) ω)
        (gradient f (traj.x k ω)) (gradient f (traj.x (k + 1) ω))
      rw [traj.m_step k ω, sub_self, add_zero, ← traj.m_step k ω] at hr
      simpa only [e, ξ, Ψ, Nat.add_sub_cancel] using hr
    have hξ_mom : ∀ j < t + 1, ∫ ω, ‖ξ (j + 1) ω‖ ^ p ∂P ≤ (2 : ℝ) ^ (2 - p) * (B : ℝ) ^ (1 - p) *
        (σg_eff ^ p + (0 : ℝ) ^ p * ∫ ω, (0 : ℝ) ^ p ∂P) := fun j _ ↦ by
      rw [Real.zero_rpow hp0.ne', zero_mul, add_zero, ← show (2 : ℝ) ^ (2 - p) / (B : ℝ) ^ (p - 1) =
          (2 : ℝ) ^ (2 - p) * (B : ℝ) ^ (1 - p) by
            rw [div_eq_mul_inv, ← Real.rpow_neg hBpos.le, neg_sub],
        ← integral_condExp (postStepFiltration_le ℱ traj.s j (traj.s_adapted j))]
      have hae : P[fun ω ↦ ‖ξ (j + 1) ω‖ ^ p | postStepFiltration ℱ traj.s j] ≤ᵐ[P]
          fun _ ↦ (2 : ℝ) ^ (2 - p) / (B : ℝ) ^ (p - 1) * σg_eff ^ p := by
        filter_upwards [hnoise_eff.grad_moment j] with ω hω
        simpa [ξ, Real.zero_rpow hp0.ne'] using hω
      simpa using integral_mono_ae integrable_condExp (integrable_const _) hae
    have hΨ_mom : ∀ j < t + 1, ∫ ω, ‖Ψ (j + 1) ω‖ ^ q ∂P ≤ (2 : ℝ) ^ (2 - q) * (C_δ ^ q * η ^ q *
        (sigmaEff ^ q + (0 : ℝ) ^ q * ∫ ω, (0 : ℝ) ^ q ∂P)) := fun j _ ↦ by
      have hmom := ransomb_hessian_error_moment_split_le hC_comp hC_conv hN_zero hN hη0 hη_half
        hD_pos.le hdiam traj hf hnoise_eff j (hh_int j)
      simpa [Ψ, Real.zero_rpow hq0.ne', C_δ, sigmaEff, L_eff, G_C] using hmom
    have hm := momentum_error_bound_split_of_moment_le hβ0 hβ1 hη0 hσg_eff.le le_rfl hsig.le
      le_rfl hCδ.le hp1 hp2 hq1 hq2 hB (gNorm := fun _ _ ↦ (0 : ℝ)) hstep_rec
      (hint_all 0).2.2.2.2.2.1 (hint_all (t + 1)).2.2.2.2.2.1
      (ransomb_grad_noise_isMartingaleDifference traj hf.2.2.1 hnoise_eff hξ_int_single (t + 1)
        (fun j ↦ β * (1 - β) ^ (t - j)))
      (ransomb_hess_corr_isMartingaleDifference hC_comp hC_conv hη0 hη1 traj hf.2.2.1 hnoise_eff
        hh_int_single (t + 1) (fun j ↦ (1 - β) ^ (t + 1 - j)))
      (fun j _ ↦ hg_int j) (fun j _ ↦ (hint_all j).2.2.2.2.2.2) (fun _ _ _ ↦ le_rfl)
      hξ_mom hΨ_mom
    simpa [Real.zero_rpow hq0.ne'] using hm
  have havg := average_error_bound_split hβ0 hβ1 hη0 hσg_eff.le le_rfl hsig.le le_rfl hCδ.le
    hp1 hq1 hB hT (eNorm := fun k ↦ ∫ ω, ‖e k ω‖ ∂P) (gNormExp := fun _ ↦ (0 : ℝ))
    (integral_nonneg fun _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) hstep_bound
  rw [show 1 - 1 / p = A by dsimp [A]; field_simp [hp0.ne']] at havg
  simp only [zero_mul, zero_div, mul_zero, add_zero] at havg
  have hcomb_err : 2 * κ * D * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖e t ω‖ ∂P) ≤
      (2 * κ * D * ∫ ω, ‖e 0 ω‖ ∂P) / ((T : ℝ) * β) + c₁ * β ^ A + c₂ * η * β ^ (-K) := by
    have hmul := mul_le_mul_of_nonneg_left havg (by positivity : 0 ≤ 2 * κ * D)
    have h1β : 1 - β ≤ 1 := by linarith
    have hle : 2 * κ * D * ((∫ ω, ‖e 0 ω‖ ∂P) / (β * (T : ℝ)) +
          4 * β ^ A / (B : ℝ) ^ ((p - 1) / p) * σg_eff +
          4 * (1 - β) * η * β ^ (-(1 / q)) * C_δ * sigmaEff) ≤
        (2 * κ * D * ∫ ω, ‖e 0 ω‖ ∂P) / ((T : ℝ) * β) + c₁ * β ^ A + c₂ * η * β ^ (-K) := by
      have hterm_nn : 0 ≤ 2 * κ * D * (4 * η * β ^ (-(1 / q)) * C_δ * sigmaEff) := by positivity
      have hterm_le := mul_le_of_le_one_left hterm_nn h1β
      have hl : 2 * κ * D * ((∫ ω, ‖e 0 ω‖ ∂P) / (β * (T : ℝ)) +
            4 * β ^ A / (B : ℝ) ^ ((p - 1) / p) * σg_eff +
            4 * (1 - β) * η * β ^ (-(1 / q)) * C_δ * sigmaEff) =
          (2 * κ * D * ∫ ω, ‖e 0 ω‖ ∂P) / ((T : ℝ) * β) + c₁ * β ^ A +
            (1 - β) * (2 * κ * D * (4 * η * β ^ (-(1 / q)) * C_δ * sigmaEff)) := by
        dsimp [c₁, A]; ring
      have hr : (2 * κ * D * ∫ ω, ‖e 0 ω‖ ∂P) / ((T : ℝ) * β) + c₁ * β ^ A + c₂ * η * β ^ (-K) =
          (2 * κ * D * ∫ ω, ‖e 0 ω‖ ∂P) / ((T : ℝ) * β) + c₁ * β ^ A +
            2 * κ * D * (4 * η * β ^ (-(1 / q)) * C_δ * sigmaEff) := by
        dsimp [c₂, K]; ring
      rw [hl, hr]
      linarith [hterm_le]
    exact hmul.trans hle
  have hmaster : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P ≤
      Δ₀ / ((T : ℝ) * η) + (2 * κ * D * ∫ ω, ‖e 0 ω‖ ∂P) / ((T : ℝ) * β) +
        c₁ * β ^ A + c₂ * η * β ^ (-K) + C_smooth * η := by
    change (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P ≤ _ at hdesc_sum
    linarith [hdesc_sum, hcomb_err]
  exact ransomb_convergence_bounded_moments_of_eta_bar hT hp1 hq1 hΔ₀ hc₁ hc₂ hsm hηb
    hmaster he0_supp

/-- **Finite-Variance Specialization `p = q = 2` for Constrained RanSOM-B
(Corollary D.5, Eq. 1078)**:
recovers the `O(T^{-1/3})` Frank–Wolfe gap convergence rate under finite variance (`p = q = 2`). -/
theorem ransomb_trajectory_convergence_finite_variance
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} (hN_zero : ∀ x : E, N x = 0 → x = 0)
    {κ fStar L₀ L₁ D Δ₀ σg αg σh αh : ℝ} {B T : ℕ}
    (hN : HasNormCompatibility N κ) (hΔ₀ : 0 < Δ₀) (hL₀ : 0 < L₀) (hD_pos : 0 < D)
    (hσg : 0 < σg) (hαg : 0 ≤ αg) (hσh : 0 ≤ σh) (hαh : 0 ≤ αh)
    (hB : 1 ≤ B) (hT : 1 ≤ T)
    (hdiam : ∀ y ∈ C, ∀ z ∈ C, N (y - z) ≤ D)
    {f : E → ℝ} (hf_obj : IsWellDefinedObjective f fStar)
    (hf : HasLocalL0L1HessianBound N L₀ L₁ f) :
    let G_C := sSup ((fun x : E ↦ dualNorm N (gradient f x)) '' C)
    let L_eff := L₀ + L₁ * G_C
    let σg_eff := σg + αg * G_C
    let σh_eff := σh + αh * G_C
    let C_δ := correctionConst 2 4 7
    let sigmaEff := effectiveHessSigmaSplit κ D σh_eff L_eff 2 B
    let c₁ := 2 * κ * D * 4 * σg_eff / (B : ℝ) ^ (1 / 2 : ℝ)
    let c₂ := 2 * κ * D * 4 * C_δ * sigmaEff
    let C_smooth := D ^ 2 * L_eff
    let C_mom := Real.sqrt (c₁ * c₂)
    let η₁ := (Δ₀ / (2 * C_mom * (T : ℝ))) ^ (2 / 3 : ℝ)
    let η₂ := Real.sqrt (Δ₀ / (C_smooth * (T : ℝ)))
    let η_bar := min (1 / 2) (c₁ / c₂)
    let η := min η₁ (min η₂ η_bar)
    let β := c₂ * η / c₁
    ∀ (traj : RanSombTrajectory P ℱ C (fun _ ↦ η) β),
      HasAffineHeavyTailedNoise P ℱ N f 2 2 σg αg σh αh B
        traj.s traj.x (fun t ω ↦ traj.v t ω - traj.x t ω) traj.gBar traj.hBar →
      ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀ →
      (2 * κ * D * ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) / ((T : ℝ) * β) ≤
        Δ₀ / ((T : ℝ) * η) →
      Integrable (fun ω ↦ ‖traj.m 0 ω‖) P →
      (∀ t, Integrable (fun ω ↦
        ‖traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω)‖ ^ (2 : ℝ)) P) →
      (∀ t, Integrable (fun ω ↦
        ‖traj.hBar (t + 1) ω -
          fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ (2 : ℝ)) P) →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, frankWolfeGapGrad C f (traj.x t ω) ∂P ≤
        3 * Δ₀ * (Δ₀ / (2 * C_mom)) ^ (-(2 / 3 : ℝ)) * (T : ℝ) ^ (-(1 / 3 : ℝ)) +
        3 * Real.sqrt (Δ₀ * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
        (2 * Δ₀ / η_bar) * (T : ℝ) ^ (-1 : ℝ) := by
  intro G_C L_eff σg_eff σh_eff C_δ sigmaEff c₁ c₂ C_smooth C_mom η₁ η₂ η_bar η β
  have hcor := ransomb_trajectory_convergence (P := P) (ℱ := ℱ) hC_comp hC_conv hN_zero hN hΔ₀
    hL₀ hD_pos hσg hαg hσh hαh one_lt_two le_rfl one_lt_two le_rfl hB hT hdiam hf_obj hf
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.1
  have hG_nn : 0 ≤ G_C := by
    by_cases hne : C.Nonempty
    · exact (effective_smoothness_sSup hN hC_comp hne hf).1
    · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [G_C, hne]
  have hc₁_nn : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂_nn : 0 ≤ c₂ := by
    dsimp [c₂, C_δ, sigmaEff]; rw [correctionConst_def, effectiveHessSigmaSplit_def]
    have hLeff : 0 ≤ L_eff := add_nonneg hf.1 (mul_nonneg hf.2.1 hG_nn)
    positivity
  have hCmom_eq :
      (2 * κ * D * 4 * (σg + αg * sSup ((fun x : E ↦ dualNorm N (gradient f x)) '' C)) /
          (B : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
        (2 * κ * D * 4 * correctionConst 2 4 7 *
          effectiveHessSigmaSplit κ D
            (σh + αh * sSup ((fun x : E ↦ dualNorm N (gradient f x)) '' C))
            (L₀ + L₁ * sSup ((fun x : E ↦ dualNorm N (gradient f x)) '' C)) 2 B) ^
          (1 / 2 : ℝ) = C_mom := by
    dsimp only [C_mom, c₁, c₂, σg_eff, σh_eff, L_eff, G_C, C_δ, sigmaEff]
    rw [← Real.mul_rpow hc₁_nn hc₂_nn, Real.sqrt_eq_rpow]
  have he1 : ((2 : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  have he2 : (1 / 2 + 1 / 2 : ℝ) = 1 := by norm_num
  have he3 : (1 / 2 + 1 / 2 : ℝ) / (2 * (1 / 2) + 1 / 2) = 2 / 3 := by norm_num
  have he4 : -((1 / 2 + 1 / 2 : ℝ)) / (2 * (1 / 2) + 1 / 2) = -(2 / 3 : ℝ) := by norm_num
  have he5 : -((2 : ℝ) * (2 - 1) / (2 * 2 * (2 - 1) + 2)) = -(1 / 3 : ℝ) := by norm_num
  dsimp only at hcor
  rw [he1, he3, he4, he5, he2, div_one, hCmom_eq, Real.rpow_one, Real.rpow_one] at hcor
  exact hcor

end ConstrainedConvergence

end Papers.arxiv_2602_06824
