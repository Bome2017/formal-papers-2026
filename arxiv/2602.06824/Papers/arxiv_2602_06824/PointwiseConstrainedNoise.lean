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

public import Papers.arxiv_2602_06824.PointwiseDescent

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Constrained Pointwise `(L₀, L₁)` Hessian-Noise Bounds for RanSOM-B

Formalizes the constrained path-residual, batched oracle-residual, and full centered
Hessian-noise conditional $q$-th moment bounds for **RanSOM-B** (Algorithm 2):

- **Path-residual bounds**: `ransombPathResidual`, `ransomb_path_residual_moment_le_of_bound`,
  `ransomb_path_residual_moment_le`, and `ransomb_path_residual_moment_le_hat`.
- **Oracle-residual bounds**: `ransomb_oracle_residual_moment_le_of_bound`,
  `ransomb_oracle_residual_moment_le`, and `ransomb_oracle_residual_moment_le_hat`.
- **Full Hessian-noise bounds**: `ransomb_hessian_noise_bound_pointwise_of_bound`,
  `ransomb_hessian_noise_bound_pointwise`, and `ransomb_hessian_noise_bound_pointwise_hat`.

## Source correspondence

Formalizes Appendix C.6 (`\label{lem:app:hess-noise-b}`, `eq:app:T2-b`, `eq:app:hess-noise-b`)
and Appendix C.8 of
`appendix_body.tex` (`arXiv:2602.06824v3`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_06824

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Constrained RanSOM-B path residual
`((1 - s_t)/(1/η_t - 1)) ∇²f(x_{t+1})(v_t - x_t) - (∇f(x_{t+1}) - ∇f(x_t))`. -/
abbrev ransombPathResidual {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {C : Set E}
    {η : ℕ → ℝ} {β : ℝ} (traj : RanSombTrajectory P ℱ C η β) (f : E → ℝ) (t : ℕ)
    (ω : Ω) : E :=
  ((1 - traj.s t ω) / (1 / η t - 1)) •
      fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω) -
    (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))

section Helpers

private lemma condExp_const_mul_ae {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω}
    (c : ℝ) (g : Ω → ℝ) :
    P[fun ω ↦ c * g ω | m] =ᵐ[P] fun ω ↦ c * P[g | m] ω := by
  have h := MeasureTheory.condExp_smul (μ := P) c g m
  have hl : (c • g) = fun ω ↦ c * g ω := funext fun ω ↦ smul_eq_mul c (g ω)
  have hr : (c • P[g | m]) = fun ω ↦ c * P[g | m] ω :=
    funext fun ω ↦ smul_eq_mul c (P[g | m] ω)
  rwa [hl, hr] at h

private lemma condExp_mul_const_ae {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω}
    (c : ℝ) (g : Ω → ℝ) :
    P[fun ω ↦ g ω * c | m] =ᵐ[P] fun ω ↦ P[g | m] ω * c := by
  have h := condExp_const_mul_ae (P := P) (m := m) c g
  have hl : (fun ω ↦ c * g ω) = fun ω ↦ g ω * c := funext fun ω ↦ mul_comm c (g ω)
  have hr : (fun ω ↦ c * P[g | m] ω) = fun ω ↦ P[g | m] ω * c :=
    funext fun ω ↦ mul_comm c (P[g | m] ω)
  rwa [hl, hr] at h

private lemma condExp_add_ae {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    P[fun ω ↦ f ω + g ω | m] =ᵐ[P] fun ω ↦ P[f | m] ω + P[g | m] ω :=
  MeasureTheory.condExp_add hf hg m

private lemma integrable_const_mul_add {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    (c : ℝ) {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun ω ↦ c * (f ω + g ω)) P :=
  (hf.add hg).const_mul c

private lemma betaMeasure_one_steinWeight_rpow_nonneg {η q : ℝ} :
    0 ≤ ∫ s, |((1 - s) / (1 / η - 1)) / η| ^ q ∂(ProbabilityTheory.betaMeasure 1 (1 / η - 1)) :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q

private lemma beta_weight_abs_le_inv_cn {K s : ℝ} (hK : 0 < K) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |(1 - s) / K| ≤ 1 / K := by
  rw [abs_div, abs_of_pos hK, abs_of_nonneg (sub_nonneg.2 hs.2)]
  exact div_le_div_of_nonneg_right (sub_le_self 1 hs.1) hK.le

private lemma ransomb_oracle_residual_condExp_le_aux
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} {κ D Gc β q σh αh cB Mw : ℝ} {η : ℕ → ℝ}
    (hN : HasNormCompatibility N κ)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (traj : RanSombTrajectory P ℱ C η β) {f : E → ℝ}
    (hGc : ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc)
    (t : ℕ) (hη0 : 0 < η t) (hη1 : η t < 1) (hq1 : 1 < q)
    (hσh : 0 ≤ σh) (hαh : 0 ≤ αh) (hcB : 0 ≤ cB)
    (hMw : ∫ s, |((1 - s) / (1 / η t - 1)) / η t| ^ q
        ∂(ProbabilityTheory.betaMeasure 1 (1 / η t - 1)) ≤ Mw)
    {h : ℕ → Ω → E}
    (hh_int : Integrable (fun ω ↦
      ‖h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q) P)
    (hh_mom : P[fun ω ↦
        ‖h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q |
        postStepFiltration ℱ traj.s t] ≤ᵐ[P] fun ω ↦
      cB * (σh ^ q + αh ^ q * dualNorm N (gradient f (traj.x (t + 1) ω)) ^ q) *
        N (traj.v t ω - traj.x t ω) ^ q) :
    Integrable (fun ω ↦ ‖((1 - traj.s t ω) / (1 / η t - 1)) •
        (h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω))‖ ^ q)
        P ∧
      P[fun ω ↦ ‖((1 - traj.s t ω) / (1 / η t - 1)) •
          (h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω))‖ ^ q |
          ℱ t] ≤ᵐ[P] fun _ ↦
        cB * Mw * η t ^ q * D ^ q * (σh ^ q + αh ^ q * Gc ^ q) := by
  obtain ⟨hD, hGc_nn⟩ := constrained_nonempty_diam_grad_nonneg traj hN hdiam hGc
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hK : 0 < 1 / η t - 1 := sub_pos.2 (one_lt_one_div hη0 hη1)
  have _ : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 (1 / η t - 1)) :=
    ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hK
  have hx_mem := ransomb_trajectory_feasibility_schedule hC_conv traj
  let K : ℝ := 1 / η t - 1
  let w : Ω → ℝ := fun ω ↦ (1 - traj.s t ω) / K
  let diff : Ω → E := fun ω ↦
    h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)
  let T1 : Ω → E := fun ω ↦ w ω • diff ω
  have hT1_eq : ∀ ω, ‖T1 ω‖ ^ q = |w ω| ^ q * ‖diff ω‖ ^ q := fun ω ↦ by
    dsimp only [T1]; rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
  have hw_post : Measurable[postStepFiltration ℱ traj.s t] w :=
    ((measurable_const.sub (comap_measurable (traj.s t))).div_const K).mono le_sup_right le_rfl
  have hs_meas : Measurable (traj.s t) := (traj.s_adapted t).mono (ℱ.le (t + 1)) le_rfl
  have hw_mΩ : Measurable w := hw_post.mono (postStepFiltration_le ℱ traj.s t (traj.s_adapted t))
    le_rfl
  have hT1_aesm : AEStronglyMeasurable (fun ω ↦ ‖T1 ω‖ ^ q) P :=
    ((((continuous_abs.measurable.comp hw_mΩ).pow_const q).stronglyMeasurable
      |>.aestronglyMeasurable).mul hh_int.1).congr (ae_of_all _ fun ω ↦ (hT1_eq ω).symm)
  have hT1_int : Integrable (fun ω ↦ ‖T1 ω‖ ^ q) P := by
    refine (hh_int.const_mul ((1 / K) ^ q)).mono' hT1_aesm ?_
    filter_upwards [hasLaw_ae_mem_Icc_beta (traj.step_law t)] with ω hsω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q), hT1_eq]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (beta_weight_abs_le_inv_cn hK hsω) hq0.le)
      (Real.rpow_nonneg (norm_nonneg _) q)
  refine ⟨hT1_int, ?_⟩
  let c0 : ℝ := cB * (σh ^ q + αh ^ q * Gc ^ q) * D ^ q
  have hc0_nn : 0 ≤ c0 := by positivity
  have hwq_int : Integrable (fun ω ↦ |w ω| ^ q) P := by
    refine Integrable.of_bound
      ((continuous_abs.measurable.comp hw_mΩ).pow_const q).stronglyMeasurable.aestronglyMeasurable
      ((1 / K) ^ q) ?_
    filter_upwards [hasLaw_ae_mem_Icc_beta (traj.step_law t)] with ω hsω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    exact Real.rpow_le_rpow (abs_nonneg _) (beta_weight_abs_le_inv_cn hK hsω) hq0.le
  have hmul_int : Integrable ((fun ω ↦ |w ω| ^ q) * fun ω ↦ ‖diff ω‖ ^ q) P :=
    hT1_int.congr (ae_of_all _ fun ω ↦ hT1_eq ω)
  have hpull := MeasureTheory.condExp_mul_of_aestronglyMeasurable_left (μ := P)
    (m := postStepFiltration ℱ traj.s t)
    ((continuous_abs.measurable.comp hw_post).pow_const q).stronglyMeasurable.aestronglyMeasurable
    hmul_int hh_int
  have hce_post : P[fun ω ↦ ‖T1 ω‖ ^ q | postStepFiltration ℱ traj.s t] ≤ᵐ[P]
      fun ω ↦ |w ω| ^ q * c0 := by
    filter_upwards [hpull, hh_mom, hx_mem (t + 1), hx_mem t] with ω hp hω hx1 hx0
    have hp' : P[fun ω' ↦ |w ω'| ^ q * ‖diff ω'‖ ^ q | postStepFiltration ℱ traj.s t] ω =
        |w ω| ^ q * P[fun ω' ↦ ‖diff ω'‖ ^ q | postStepFiltration ℱ traj.s t] ω := hp
    simp_rw [hT1_eq]; rw [hp']
    have hgrad_le := Real.rpow_le_rpow (dualNorm_nonneg (hN.bddAbove _)) (hGc _ hx1) hq0.le
    have hNd_le := Real.rpow_le_rpow (apply_nonneg N _)
      (hdiam _ (traj.lmo_spec t ω).1 _ hx0) hq0.le
    have hbase_le : cB * (σh ^ q + αh ^ q * dualNorm N (gradient f (traj.x (t + 1) ω)) ^ q) *
          N (traj.v t ω - traj.x t ω) ^ q ≤ c0 := by dsimp [c0]; gcongr
    exact mul_le_mul_of_nonneg_left (hω.trans hbase_le) (Real.rpow_nonneg (abs_nonneg _) q)
  have htower := MeasureTheory.condExp_condExp_of_le (μ := P)
    (f := fun ω ↦ ‖T1 ω‖ ^ q)
    (le_postStepFiltration ℱ traj.s t) (postStepFiltration_le ℱ traj.s t (traj.s_adapted t))
  have hwq_c0_int : Integrable (fun ω ↦ |w ω| ^ q * c0) P := hwq_int.mul_const c0
  have hmono := MeasureTheory.condExp_mono integrable_condExp hwq_c0_int hce_post
    (m := ℱ t)
  have hsmul_c0 := condExp_mul_const_ae (P := P) (m := ℱ t) c0 (fun ω ↦ |w ω| ^ q)
  let ψ : ℝ → ℝ := fun s ↦ |((1 - s) / K) / η t| ^ q
  have hψ_meas : Measurable ψ :=
    ((((continuous_const.sub continuous_id).div_const K).div_const (η t)).abs.rpow_const
      fun _ ↦ Or.inr hq0.le).measurable
  have hψ_ce := condExp_indep_comp_eq_integral (traj.step_law t) hs_meas (ℱ t) (ℱ.le t)
    (traj.step_indep t) hψ_meas (φ := ψ)
  have hwq_eq : (fun ω ↦ |w ω| ^ q) = fun ω ↦ η t ^ q * ψ (traj.s t ω) := by
    ext ω; dsimp only [w, ψ]
    rw [← Real.mul_rpow hη0.le (abs_nonneg _)]
    congr 1
    rw [abs_div ((1 - traj.s t ω) / K) (η t), abs_of_pos hη0, mul_div_cancel₀ _ hη0.ne']
  have hsmul_η := condExp_const_mul_ae (P := P) (m := ℱ t) (η t ^ q) (fun ω ↦ ψ (traj.s t ω))
  filter_upwards [htower, hmono, hsmul_c0, hsmul_η, hψ_ce] with ω htw hm hsm0 hsm1 hpsi
  rw [← htw]; refine hm.trans ?_
  have hsm0' : P[fun ω' ↦ |w ω'| ^ q * c0 | ℱ t] ω = P[fun ω' ↦ |w ω'| ^ q | ℱ t] ω * c0 := hsm0
  have hsm1' : P[fun ω' ↦ η t ^ q * ψ (traj.s t ω') | ℱ t] ω =
      η t ^ q * P[fun ω' ↦ ψ (traj.s t ω') | ℱ t] ω := hsm1
  rw [hsm0', hwq_eq, hsm1', hpsi]
  have h1 := mul_le_mul_of_nonneg_left hMw (Real.rpow_nonneg hη0.le q)
  exact (mul_le_mul_of_nonneg_right h1 hc0_nn).trans_eq (by dsimp [c0]; ring)

end Helpers

/-- **Constrained Path-Residual Moment Bound (parametric `Mws`, `eq:app:T2-b` /
`rem:app:avg-error-b`)**. -/
theorem ransomb_path_residual_moment_le_of_bound
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ D Gc β q Mws : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (traj : RanSombTrajectory P ℱ C η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hGc : ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc)
    (t : ℕ) (hη0 : 0 < η t) (hη1 : η t < 1) (hq1 : 1 < q)
    (hMws : ∫ s, |((1 - s) / (1 / η t - 1)) / η t + s / η t| ^ q
        ∂(ProbabilityTheory.betaMeasure 1 (1 / η t - 1)) ≤ Mws) :
    let L := L₀ + L₁ * Gc
    let T2B : Ω → E := ransombPathResidual traj f t
    Integrable (fun ω ↦ ‖T2B ω‖ ^ q) P ∧ Integrable T2B P ∧
      P[fun ω ↦ ‖T2B ω‖ ^ q | ℱ t] ≤ᵐ[P] fun _ ↦ κ ^ q * D ^ q * L ^ q * Mws * η t ^ q := by
  intro L T2B
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.one_le
  obtain ⟨hD, hGc_nn⟩ := constrained_nonempty_diam_grad_nonneg traj hN hdiam hGc
  have hL_nn : 0 ≤ L := add_nonneg hf.L0_nonneg (mul_nonneg hf.L1_nonneg hGc_nn)
  have hH : ∀ z ∈ C, geomOpNorm N (fderiv ℝ (gradient f) z) ≤ L := fun z hz ↦
    (hf.hessian_le z).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hGc z hz) hf.L1_nonneg))
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hK : 0 < 1 / η t - 1 := sub_pos.2 (one_lt_one_div hη0 hη1)
  have _ : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 (1 / η t - 1)) :=
    ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hK
  have hx_mem := ransomb_trajectory_feasibility_schedule hC_conv traj
  let K : ℝ := 1 / η t - 1
  let w : Ω → ℝ := fun ω ↦ (1 - traj.s t ω) / K
  let φ : ℝ → ℝ := fun s ↦ |((1 - s) / K) / η t + s / η t| ^ q
  have hφ_cont : Continuous φ :=
    ((((continuous_const.sub continuous_id).div_const K).div_const (η t)).add
      (continuous_id.div_const (η t))).abs.rpow_const fun _ ↦ Or.inr hq0.le
  have hs_meas : Measurable (traj.s t) := (traj.s_adapted t).mono (ℱ.le (t + 1)) le_rfl
  have hφ_beta : Integrable φ (ProbabilityTheory.betaMeasure 1 K) := by
    refine Integrable.of_bound hφ_cont.aestronglyMeasurable ((1 / (1 - η t) + 1 / η t) ^ q) ?_
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure 1 K] with s hs
    have h1η : 0 < 1 - η t := sub_pos.2 hη1
    have hKη : K * η t = 1 - η t := by dsimp [K]; field_simp [hη0.ne']
    have hpos : 0 ≤ ((1 - s) / K) / η t + s / η t :=
      add_nonneg (div_nonneg (div_nonneg (sub_nonneg.2 hs.2) hK.le) hη0.le)
        (div_nonneg hs.1 hη0.le)
    dsimp only [φ]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q), abs_of_nonneg hpos, div_div, hKη]
    have hpos' : 0 ≤ (1 - s) / (1 - η t) + s / η t :=
      add_nonneg (div_nonneg (sub_nonneg.2 hs.2) h1η.le) (div_nonneg hs.1 hη0.le)
    exact Real.rpow_le_rpow hpos' (add_le_add
      (div_le_div_of_nonneg_right (sub_le_self 1 hs.1) h1η.le)
      (div_le_div_of_nonneg_right hs.2 hη0.le)) hq0.le
  have hφ_int : Integrable (fun ω ↦ φ (traj.s t ω)) P := (traj.step_law t).integrable_comp hφ_beta
  have hpt_ae : ∀ᵐ ω ∂P, ‖T2B ω‖ ^ q ≤ (κ ^ q * D ^ q * L ^ q * η t ^ q) * φ (traj.s t ω) := by
    filter_upwards [hx_mem t, hx_mem (t + 1), hasLaw_ae_mem_Icc_beta (traj.step_law t)] with
        ω hx0 hx1 hs
    have hNd : N (traj.v t ω - traj.x t ω) ≤ D := hdiam _ (traj.lmo_spec t ω).1 _ hx0
    have h1 : ‖w ω • fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ≤
        |w ω| * (κ * D * L) := by
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc ‖fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖
          ≤ κ * dualNorm N (fderiv ℝ (gradient f) (traj.x (t + 1) ω)
              (traj.v t ω - traj.x t ω)) := hN.norm_le_mul_dualNorm _
        _ ≤ κ * (geomOpNorm N (fderiv ℝ (gradient f) (traj.x (t + 1) ω)) *
              N (traj.v t ω - traj.x t ω)) :=
            mul_le_mul_of_nonneg_left (dualNorm_apply_le_geomOpNorm hN_zero hN _ _) hκ0
        _ ≤ κ * (L * D) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hH _ hx1) hNd (apply_nonneg N _) hL_nn) hκ0
        _ = κ * D * L := by ring
    have h2 : ‖gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω)‖ ≤
        |traj.s t ω| * (κ * D * L) := by
      have hg := grad_sub_norm_le_of_hessian_bound_on_convex hN_zero hN hL_nn hC_conv
        hf.contDiff hH hx0 hx1
      rw [show traj.x (t + 1) ω - traj.x t ω = traj.s t ω • (traj.v t ω - traj.x t ω) by
        rw [traj.x_step t ω, add_sub_cancel_left], map_smul_eq_mul, Real.norm_eq_abs] at hg
      exact (hg.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNd
        (abs_nonneg (traj.s t ω))) (mul_nonneg hκ0 hL_nn))).trans_eq (by ring)
    have hnorm : ‖T2B ω‖ ≤ (|w ω| + |traj.s t ω|) * (κ * D * L) :=
      (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hw_nn : 0 ≤ w ω := div_nonneg (sub_nonneg.2 hs.2) hK.le
    rw [show |w ω| + |traj.s t ω| = η t * |((1 - traj.s t ω) / K) / η t + traj.s t ω / η t| by
      rw [abs_of_nonneg hw_nn, abs_of_nonneg hs.1,
        abs_of_nonneg (add_nonneg (div_nonneg hw_nn hη0.le) (div_nonneg hs.1 hη0.le))]
      dsimp only [w]; field_simp [hη0.ne']] at hnorm
    have hrpow := Real.rpow_le_rpow (norm_nonneg _) hnorm hq0.le
    rw [mul_assoc, Real.mul_rpow hη0.le (by positivity),
      Real.mul_rpow (abs_nonneg _) (by positivity),
      Real.mul_rpow (mul_nonneg hκ0 hD) hL_nn, Real.mul_rpow hκ0 hD] at hrpow
    exact hrpow.trans_eq (by dsimp only [φ]; ring)
  have hT2B_sm : StronglyMeasurable T2B :=
    ((((continuous_const.sub continuous_id).div_const K).stronglyMeasurable.comp_measurable
      hs_meas).smul ((((continuous_hess_two hf.contDiff).comp continuous_fst).clm_apply
      continuous_snd).comp_stronglyMeasurable
      (((traj.x_adapted (t + 1)).mono (ℱ.le (t + 1))).prodMk
        (((traj.v_adapted t).sub (traj.x_adapted t)).mono (ℱ.le t))))).sub
      (((continuous_grad_two hf.contDiff).comp_stronglyMeasurable
        ((traj.x_adapted (t + 1)).mono (ℱ.le (t + 1)))).sub
        ((continuous_grad_two hf.contDiff).comp_stronglyMeasurable
          ((traj.x_adapted t).mono (ℱ.le t))))
  have hT2Bq_int : Integrable (fun ω ↦ ‖T2B ω‖ ^ q) P := by
    refine (hφ_int.const_mul (κ ^ q * D ^ q * L ^ q * η t ^ q)).mono'
      ((Real.continuous_rpow_const hq0.le).comp_stronglyMeasurable
        hT2B_sm.norm).aestronglyMeasurable ?_
    filter_upwards [hpt_ae] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]; exact hω
  refine ⟨hT2Bq_int, integrable_of_norm_rpow_ge hq1.le hT2B_sm.aestronglyMeasurable hT2Bq_int, ?_⟩
  have hmono := MeasureTheory.condExp_mono hT2Bq_int
    (hφ_int.const_mul (κ ^ q * D ^ q * L ^ q * η t ^ q)) hpt_ae (m := ℱ t)
  have hsmul := condExp_const_mul_ae (P := P) (m := ℱ t)
    (κ ^ q * D ^ q * L ^ q * η t ^ q) (fun ω ↦ φ (traj.s t ω))
  have hce := condExp_indep_comp_eq_integral (traj.step_law t) hs_meas (ℱ t) (ℱ.le t)
    (traj.step_indep t) hφ_cont.measurable (φ := φ)
  filter_upwards [hmono, hsmul, hce] with ω hm hsm hphi
  have hsm' : P[fun ω' ↦ (κ ^ q * D ^ q * L ^ q * η t ^ q) * φ (traj.s t ω') | ℱ t] ω =
      (κ ^ q * D ^ q * L ^ q * η t ^ q) * P[fun ω' ↦ φ (traj.s t ω') | ℱ t] ω := hsm
  rw [hsm', hphi] at hm
  exact hm.trans ((mul_le_mul_of_nonneg_left hMws (by positivity)).trans_eq (by ring))

/-- **Constrained Path-Residual Moment Bound (Step 2 of `\label{lem:app:hess-noise-b}`,
`eq:app:T2-b`)**. -/
theorem ransomb_path_residual_moment_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ D Gc β q : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (traj : RanSombTrajectory P ℱ C η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hGc : ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc)
    (t : ℕ) (hη0 : 0 < η t) (hη1 : η t < 1) (hq1 : 1 < q) :
    let L := L₀ + L₁ * Gc
    let Mws := ∫ s, |((1 - s) / (1 / η t - 1)) / η t + s / η t| ^ q
      ∂(ProbabilityTheory.betaMeasure 1 (1 / η t - 1))
    let T2B : Ω → E := ransombPathResidual traj f t
    Integrable (fun ω ↦ ‖T2B ω‖ ^ q) P ∧ Integrable T2B P ∧
      P[fun ω ↦ ‖T2B ω‖ ^ q | ℱ t] ≤ᵐ[P] fun _ ↦ κ ^ q * D ^ q * L ^ q * Mws * η t ^ q :=
  ransomb_path_residual_moment_le_of_bound hC_conv hN_zero hN hdiam traj hf hGc t hη0 hη1 hq1 le_rfl

/-- **Constrained Path-Residual Moment Bound with `Mws ≤ betaMwsHat q`** (for `η t ≤ 1 / 2`). -/
theorem ransomb_path_residual_moment_le_hat
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ D Gc β q : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (traj : RanSombTrajectory P ℱ C η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hGc : ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc)
    (t : ℕ) (hη0 : 0 < η t) (hη_half : η t ≤ 1 / 2) (hq1 : 1 < q) (hq2 : q ≤ 2) :
    let L := L₀ + L₁ * Gc
    let T2B : Ω → E := ransombPathResidual traj f t
    Integrable (fun ω ↦ ‖T2B ω‖ ^ q) P ∧ Integrable T2B P ∧
      P[fun ω ↦ ‖T2B ω‖ ^ q | ℱ t] ≤ᵐ[P] fun _ ↦
        κ ^ q * D ^ q * L ^ q * betaMwsHat q * η t ^ q :=
  ransomb_path_residual_moment_le_of_bound hC_conv hN_zero hN hdiam traj hf hGc t hη0
    (lt_of_le_of_lt hη_half (by norm_num)) hq1
    (betaMeasure_one_steinPlusStepMoment_le_hat hη0 hη_half hq1 hq2)

/-- **Constrained Batched Oracle-Residual Moment Bound (`rem:app:avg-error-b`, parametric `Mw`)**:
conditions on `ℱ t` to bound
`P[‖((1 - s_t)/(1/η_t - 1)) (h̄_{t+1} - ∇²f(x_{t+1})(v_t - x_t))‖^q | ℱ t]`. -/
theorem ransomb_oracle_residual_moment_le_of_bound
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} {κ D Gc β p q σg αg σh αh Mw : ℝ} {B : ℕ} {η : ℕ → ℝ}
    (hN : HasNormCompatibility N κ)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (traj : RanSombTrajectory P ℱ C η β) {f : E → ℝ}
    (hGc : ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x (fun k ω ↦ traj.v k ω - traj.x k ω) traj.gBar traj.hBar)
    (t : ℕ) (hη0 : 0 < η t) (hη1 : η t < 1)
    (hMw : ∫ s, |((1 - s) / (1 / η t - 1)) / η t| ^ q
        ∂(ProbabilityTheory.betaMeasure 1 (1 / η t - 1)) ≤ Mw)
    (hh_int : Integrable (fun ω ↦ ‖traj.hBar (t + 1) ω -
      fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q) P) :
    Integrable (fun ω ↦ ‖((1 - traj.s t ω) / (1 / η t - 1)) •
        (traj.hBar (t + 1) ω -
          fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω))‖ ^ q) P ∧
      P[fun ω ↦ ‖((1 - traj.s t ω) / (1 / η t - 1)) •
          (traj.hBar (t + 1) ω -
            fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω))‖ ^ q |
          ℱ t] ≤ᵐ[P] fun _ ↦
        ((2 : ℝ) ^ (2 - q) / (B : ℝ) ^ (q - 1)) * Mw * η t ^ q * D ^ q *
          (σh ^ q + αh ^ q * Gc ^ q) := by
  have hBpos : (0 : ℝ) < (B : ℝ) :=
    Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hnoise.batch_pos)
  exact ransomb_oracle_residual_condExp_le_aux hC_conv hN hdiam traj hGc t hη0 hη1 hnoise.q_gt_one
    hnoise.σh_nonneg hnoise.αh_nonneg
    (div_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hBpos.le _))
    hMw hh_int (hnoise.hess_moment t)

/-- **Constrained Batched Oracle-Residual Moment Bound (`rem:app:avg-error-b`)**. -/
theorem ransomb_oracle_residual_moment_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} {κ D Gc β p q σg αg σh αh : ℝ} {B : ℕ} {η : ℕ → ℝ}
    (hN : HasNormCompatibility N κ)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (traj : RanSombTrajectory P ℱ C η β) {f : E → ℝ}
    (hGc : ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x (fun k ω ↦ traj.v k ω - traj.x k ω) traj.gBar traj.hBar)
    (t : ℕ) (hη0 : 0 < η t) (hη1 : η t < 1)
    (hh_int : Integrable (fun ω ↦ ‖traj.hBar (t + 1) ω -
      fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q) P) :
    let Mw := ∫ s, |((1 - s) / (1 / η t - 1)) / η t| ^ q
      ∂(ProbabilityTheory.betaMeasure 1 (1 / η t - 1))
    Integrable (fun ω ↦ ‖((1 - traj.s t ω) / (1 / η t - 1)) •
        (traj.hBar (t + 1) ω -
          fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω))‖ ^ q) P ∧
      P[fun ω ↦ ‖((1 - traj.s t ω) / (1 / η t - 1)) •
          (traj.hBar (t + 1) ω -
            fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω))‖ ^ q |
          ℱ t] ≤ᵐ[P] fun _ ↦
        ((2 : ℝ) ^ (2 - q) / (B : ℝ) ^ (q - 1)) * Mw * η t ^ q * D ^ q *
          (σh ^ q + αh ^ q * Gc ^ q) :=
  ransomb_oracle_residual_moment_le_of_bound hC_conv hN hdiam traj hGc hnoise t hη0 hη1 le_rfl
    hh_int

/-- **Constrained Batched Oracle-Residual Moment Bound with `Mw ≤ betaMwHat q`**
(for `η t ≤ 1 / 2`). -/
theorem ransomb_oracle_residual_moment_le_hat
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} {κ D Gc β p q σg αg σh αh : ℝ} {B : ℕ} {η : ℕ → ℝ}
    (hN : HasNormCompatibility N κ)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (traj : RanSombTrajectory P ℱ C η β) {f : E → ℝ}
    (hGc : ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x (fun k ω ↦ traj.v k ω - traj.x k ω) traj.gBar traj.hBar)
    (t : ℕ) (hη0 : 0 < η t) (hη_half : η t ≤ 1 / 2)
    (hh_int : Integrable (fun ω ↦ ‖traj.hBar (t + 1) ω -
      fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q) P) :
    Integrable (fun ω ↦ ‖((1 - traj.s t ω) / (1 / η t - 1)) •
        (traj.hBar (t + 1) ω -
          fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω))‖ ^ q) P ∧
      P[fun ω ↦ ‖((1 - traj.s t ω) / (1 / η t - 1)) •
          (traj.hBar (t + 1) ω -
            fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω))‖ ^ q |
          ℱ t] ≤ᵐ[P] fun _ ↦
        ((2 : ℝ) ^ (2 - q) / (B : ℝ) ^ (q - 1)) * betaMwHat q * η t ^ q * D ^ q *
          (σh ^ q + αh ^ q * Gc ^ q) :=
  ransomb_oracle_residual_moment_le_of_bound hC_conv hN hdiam traj hGc hnoise t hη0
    (lt_of_le_of_lt hη_half (by norm_num))
    (betaMeasure_one_steinWeightMoment_le_two_rpow hη0 hη_half hnoise.q_gt_one) hh_int

/-- **Constrained Hessian-Noise Lemma (parametric `Mw, Mws`,
`eq:app:hess-noise-b`)**. -/
theorem ransomb_hessian_noise_bound_pointwise_of_bound
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ D Gc β q σh αh Mw Mws : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (traj : RanSombTrajectory P ℱ C η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hGc : ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc)
    (t : ℕ) (hη0 : 0 < η t) (hη1 : η t < 1) (hq1 : 1 < q) (hσh : 0 ≤ σh) (hαh : 0 ≤ αh)
    (hMw : ∫ s, |((1 - s) / (1 / η t - 1)) / η t| ^ q
        ∂(ProbabilityTheory.betaMeasure 1 (1 / η t - 1)) ≤ Mw)
    (hMws : ∫ s, |((1 - s) / (1 / η t - 1)) / η t + s / η t| ^ q
        ∂(ProbabilityTheory.betaMeasure 1 (1 / η t - 1)) ≤ Mws)
    {h : ℕ → Ω → E} (hh_meas : AEStronglyMeasurable (h (t + 1)) P)
    (hh_int : Integrable (fun ω ↦
      ‖h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q) P)
    (hh_mom : P[fun ω ↦
        ‖h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q |
        postStepFiltration ℱ traj.s t] ≤ᵐ[P] fun ω ↦
      (σh ^ q + αh ^ q * dualNorm N (gradient f (traj.x (t + 1) ω)) ^ q) *
        N (traj.v t ω - traj.x t ω) ^ q) :
    let L := L₀ + L₁ * Gc
    Integrable (fun ω ↦ ‖((1 - traj.s t ω) / (1 / η t - 1)) • h (t + 1) ω -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))‖ ^ q) P ∧
      P[fun ω ↦ ‖((1 - traj.s t ω) / (1 / η t - 1)) • h (t + 1) ω -
          (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))‖ ^ q | ℱ t] ≤ᵐ[P] fun _ ↦
        steinCDeltaRpow q Mw Mws * η t ^ q * D ^ q * ((σh ^ q + αh ^ q * Gc ^ q) +
          κ ^ q * L ^ q) := by
  intro L
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.one_le
  obtain ⟨hD, hGc_nn⟩ := constrained_nonempty_diam_grad_nonneg traj hN hdiam hGc
  have hL_nn : 0 ≤ L := add_nonneg hf.L0_nonneg (mul_nonneg hf.L1_nonneg hGc_nn)
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hMw_nn : 0 ≤ Mw := betaMeasure_one_steinWeight_rpow_nonneg.trans hMw
  have hMws_nn : 0 ≤ Mws :=
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q).trans hMws
  have hh_mom' : P[fun ω ↦
      ‖h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q |
      postStepFiltration ℱ traj.s t] ≤ᵐ[P] fun ω ↦
    1 * (σh ^ q + αh ^ q * dualNorm N (gradient f (traj.x (t + 1) ω)) ^ q) *
      N (traj.v t ω - traj.x t ω) ^ q := by simpa only [one_mul] using hh_mom
  obtain ⟨hT1_int, hT1_ce⟩ := ransomb_oracle_residual_condExp_le_aux hC_conv hN hdiam traj hGc t
    hη0 hη1 hq1 hσh hαh zero_le_one hMw hh_int hh_mom'
  obtain ⟨hT2_int, _, hT2_ce⟩ := ransomb_path_residual_moment_le_of_bound hC_conv hN_zero hN hdiam
    traj hf hGc t hη0 hη1 hq1 hMws
  let K : ℝ := 1 / η t - 1
  let w : Ω → ℝ := fun ω ↦ (1 - traj.s t ω) / K
  let T1 : Ω → E := fun ω ↦
    w ω • (h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω))
  let T2 : Ω → E := ransombPathResidual traj f t
  let Psi : Ω → E := fun ω ↦
    w ω • h (t + 1) ω - (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))
  have hPsi_split : ∀ ω, Psi ω = T1 ω + T2 ω := fun ω ↦ by
    dsimp only [Psi, T1, T2, ransombPathResidual, w, K]; rw [smul_sub, sub_add_sub_cancel]
  have hs_meas : Measurable (traj.s t) := (traj.s_adapted t).mono (ℱ.le (t + 1)) le_rfl
  have hw_aesm : AEStronglyMeasurable w P :=
    ((continuous_const.sub continuous_id).div_const K).stronglyMeasurable.comp_measurable
      hs_meas |>.aestronglyMeasurable
  have hPsi_aesm : AEStronglyMeasurable Psi P :=
    (hw_aesm.smul hh_meas).sub
      (((continuous_grad_two hf.contDiff).comp_stronglyMeasurable
        ((traj.x_adapted (t + 1)).mono (ℱ.le (t + 1)))).sub
        ((continuous_grad_two hf.contDiff).comp_stronglyMeasurable
          ((traj.x_adapted t).mono (ℱ.le t)))).aestronglyMeasurable
  have hPsi_q_int : Integrable (fun ω ↦ ‖Psi ω‖ ^ q) P := by
    refine ((hT1_int.add hT2_int).const_mul ((2 : ℝ) ^ (q - 1))).mono'
      ((Real.continuous_rpow_const hq0.le).comp_aestronglyMeasurable hPsi_aesm.norm)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q), hPsi_split ω]
    exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hq0.le).trans
      (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hq1.le)
  refine ⟨hPsi_q_int, ?_⟩
  have hae_pw : ∀ᵐ ω ∂P, ‖Psi ω‖ ^ q ≤ (2 : ℝ) ^ (q - 1) * (‖T1 ω‖ ^ q + ‖T2 ω‖ ^ q) :=
    ae_of_all _ fun ω ↦ by
      rw [hPsi_split ω]
      exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hq0.le).trans
        (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hq1.le)
  have hmono := MeasureTheory.condExp_mono hPsi_q_int
    (integrable_const_mul_add ((2 : ℝ) ^ (q - 1)) hT1_int hT2_int) hae_pw (m := ℱ t)
  have hsmul := condExp_const_mul_ae (P := P) (m := ℱ t) ((2 : ℝ) ^ (q - 1))
    (fun ω ↦ ‖T1 ω‖ ^ q + ‖T2 ω‖ ^ q)
  have hadd := condExp_add_ae (P := P) (m := ℱ t) hT1_int hT2_int
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (q - 1) := Real.one_le_rpow one_le_two (by linarith)
  have h2le : (2 : ℝ) ^ (q - 1) ≤ (2 : ℝ) ^ (2 * (q - 1)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hmax_le : max Mw Mws ≤ max Mw (Mws * (2 : ℝ) ^ (q - 1)) :=
    max_le_max le_rfl (le_mul_of_one_le_right hMws_nn h2ge1)
  have hcDelta_bd : (2 : ℝ) ^ (q - 1) * max Mw Mws ≤ steinCDeltaRpow q Mw Mws := by
    rw [steinCDeltaRpow_def]
    exact mul_le_mul h2le hmax_le (le_max_of_le_left hMw_nn) (by positivity)
  filter_upwards [hmono, hsmul, hadd, hT1_ce, hT2_ce] with ω hm hsm ha hce1 hce2
  rw [hsm, ha] at hm
  rw [one_mul] at hce1
  have hsum_le : P[fun ω' ↦ ‖T1 ω'‖ ^ q | ℱ t] ω + P[fun ω' ↦ ‖T2 ω'‖ ^ q | ℱ t] ω ≤
      max Mw Mws * (η t ^ q * D ^ q * ((σh ^ q + αh ^ q * Gc ^ q) + κ ^ q * L ^ q)) := by
    have hA : Mw * η t ^ q * D ^ q * (σh ^ q + αh ^ q * Gc ^ q) ≤
        max Mw Mws * (η t ^ q * D ^ q * (σh ^ q + αh ^ q * Gc ^ q)) := by
      have h1 := mul_le_mul_of_nonneg_right (le_max_left Mw Mws)
        (by positivity : 0 ≤ η t ^ q * D ^ q * (σh ^ q + αh ^ q * Gc ^ q))
      linarith
    have hB : κ ^ q * D ^ q * L ^ q * Mws * η t ^ q ≤
        max Mw Mws * (η t ^ q * D ^ q * (κ ^ q * L ^ q)) := by
      have h1 := mul_le_mul_of_nonneg_left (le_max_right Mw Mws)
        (by positivity : 0 ≤ η t ^ q * D ^ q * (κ ^ q * L ^ q))
      linarith
    linarith
  have hfac : (2 : ℝ) ^ (q - 1) *
        (max Mw Mws * (η t ^ q * D ^ q * ((σh ^ q + αh ^ q * Gc ^ q) + κ ^ q * L ^ q))) ≤
      steinCDeltaRpow q Mw Mws * η t ^ q * D ^ q *
        ((σh ^ q + αh ^ q * Gc ^ q) + κ ^ q * L ^ q) := by
    have h1 := mul_le_mul_of_nonneg_right hcDelta_bd
      (by positivity : 0 ≤ η t ^ q * D ^ q * ((σh ^ q + αh ^ q * Gc ^ q) + κ ^ q * L ^ q))
    linarith
  exact hm.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans hfac)

/-- **Constrained Hessian-Noise Lemma (`\label{lem:app:hess-noise-b}`, `eq:app:hess-noise-b`)**. -/
theorem ransomb_hessian_noise_bound_pointwise
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ D Gc β q σh αh : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (traj : RanSombTrajectory P ℱ C η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hGc : ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc)
    (t : ℕ) (hη0 : 0 < η t) (hη1 : η t < 1) (hq1 : 1 < q) (hσh : 0 ≤ σh) (hαh : 0 ≤ αh)
    {h : ℕ → Ω → E} (hh_meas : AEStronglyMeasurable (h (t + 1)) P)
    (hh_int : Integrable (fun ω ↦
      ‖h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q) P)
    (hh_mom : P[fun ω ↦
        ‖h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q |
        postStepFiltration ℱ traj.s t] ≤ᵐ[P] fun ω ↦
      (σh ^ q + αh ^ q * dualNorm N (gradient f (traj.x (t + 1) ω)) ^ q) *
        N (traj.v t ω - traj.x t ω) ^ q) :
    let L := L₀ + L₁ * Gc
    let Mw := ∫ s, |((1 - s) / (1 / η t - 1)) / η t| ^ q
      ∂(ProbabilityTheory.betaMeasure 1 (1 / η t - 1))
    let Mws := ∫ s, |((1 - s) / (1 / η t - 1)) / η t + s / η t| ^ q
      ∂(ProbabilityTheory.betaMeasure 1 (1 / η t - 1))
    Integrable (fun ω ↦ ‖((1 - traj.s t ω) / (1 / η t - 1)) • h (t + 1) ω -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))‖ ^ q) P ∧
      P[fun ω ↦ ‖((1 - traj.s t ω) / (1 / η t - 1)) • h (t + 1) ω -
          (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))‖ ^ q | ℱ t] ≤ᵐ[P] fun _ ↦
        steinCDeltaRpow q Mw Mws * η t ^ q * D ^ q * ((σh ^ q + αh ^ q * Gc ^ q) + κ ^ q * L ^ q) :=
  ransomb_hessian_noise_bound_pointwise_of_bound hC_conv hN_zero hN hdiam traj hf hGc t hη0 hη1
    hq1 hσh hαh le_rfl le_rfl hh_meas hh_int hh_mom

/-- **Constrained Hessian-Noise Lemma with Uniform `betaMwHat q`, `betaMwsHat q` Envelopes**
(for `0 < η t ≤ 1 / 2`). -/
theorem ransomb_hessian_noise_bound_pointwise_hat
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {C : Set E} (hC_conv : Convex ℝ C)
    {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ D Gc β q σh αh : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (hdiam : ∀ x ∈ C, ∀ y ∈ C, N (x - y) ≤ D)
    (traj : RanSombTrajectory P ℱ C η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hGc : ∀ x ∈ C, dualNorm N (gradient f x) ≤ Gc)
    (t : ℕ) (hη0 : 0 < η t) (hη_half : η t ≤ 1 / 2) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hσh : 0 ≤ σh) (hαh : 0 ≤ αh)
    {h : ℕ → Ω → E} (hh_meas : AEStronglyMeasurable (h (t + 1)) P)
    (hh_int : Integrable (fun ω ↦
      ‖h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q) P)
    (hh_mom : P[fun ω ↦
        ‖h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.v t ω - traj.x t ω)‖ ^ q |
        postStepFiltration ℱ traj.s t] ≤ᵐ[P] fun ω ↦
      (σh ^ q + αh ^ q * dualNorm N (gradient f (traj.x (t + 1) ω)) ^ q) *
        N (traj.v t ω - traj.x t ω) ^ q) :
    let L := L₀ + L₁ * Gc
    Integrable (fun ω ↦ ‖((1 - traj.s t ω) / (1 / η t - 1)) • h (t + 1) ω -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))‖ ^ q) P ∧
      P[fun ω ↦ ‖((1 - traj.s t ω) / (1 / η t - 1)) • h (t + 1) ω -
          (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))‖ ^ q | ℱ t] ≤ᵐ[P] fun _ ↦
        steinCDeltaRpow q (betaMwHat q) (betaMwsHat q) * η t ^ q * D ^ q *
          ((σh ^ q + αh ^ q * Gc ^ q) + κ ^ q * L ^ q) :=
  ransomb_hessian_noise_bound_pointwise_of_bound hC_conv hN_zero hN hdiam traj hf hGc t hη0
    (lt_of_le_of_lt hη_half (by norm_num)) hq1 hσh hαh
    (betaMeasure_one_steinWeightMoment_le_two_rpow hη0 hη_half hq1)
    (betaMeasure_one_steinPlusStepMoment_le_hat hη0 hη_half hq1 hq2) hh_meas hh_int hh_mom

end Papers.arxiv_2602_06824
