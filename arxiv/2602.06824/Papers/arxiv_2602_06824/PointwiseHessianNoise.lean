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
# Unconstrained Pointwise `(L₀, L₁)` Hessian-Noise Bounds for RanSOM-E

Formalizes the unconstrained path-residual, batched oracle-residual, and full centered
Hessian-noise conditional $q$-th moment bounds for **RanSOM-E** (Algorithm 1):

- **Path-residual bounds**: `ransomePathResidual`, `ransome_path_residual_moment_le_of_bound`,
  `ransome_path_residual_moment_le`, and `ransome_path_residual_moment_le_five`.
- **Batched oracle-residual bounds**: `ransome_batched_oracle_residual_condExp_post_le` and
  `ransome_batched_oracle_residual_condExp_le`.
- **Full Hessian-noise bounds**: `ransome_hessian_noise_bound_pointwise_of_bound` and
  `ransome_hessian_noise_bound_pointwise`.

## Source correspondence

Formalizes Appendix C.5 (`\label{lem:app:hess-noise}`, `eq:app:T2-final`) and Appendix C.8
(`eq:app:path-consts`) of `appendix_body.tex` (`arXiv:2602.06824v3`).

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

/-- Unconstrained RanSOM-E path residual
`T₂(ω) = η_t ∇²f(x_{t+1}) d_t - (∇f(x_{t+1}) - ∇f(x_t))`. -/
abbrev ransomePathResidual {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    {ρ β : ℝ} {η : ℕ → ℝ} (traj : RanSomeTrajectory P ℱ N ρ η β) (f : E → ℝ) (t : ℕ)
    (ω : Ω) : E :=
  η t • fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω) -
    (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))

section Helpers

private lemma nonempty_of_isProbabilityMeasure_hn {Ω' : Type*} [MeasurableSpace Ω']
    (P : Measure Ω') [IsProbabilityMeasure P] : Nonempty Ω' := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : P Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.2 h, measure_empty] at h1
  exact zero_ne_one h1

private lemma condExp_const_mul_ae {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω}
    (c : ℝ) (g : Ω → ℝ) :
    P[fun ω ↦ c * g ω | m] =ᵐ[P] fun ω ↦ c * P[g | m] ω := by
  have h := MeasureTheory.condExp_smul (μ := P) c g m
  have hl : (c • g) = fun ω ↦ c * g ω := funext fun ω ↦ smul_eq_mul c (g ω)
  have hr : (c • P[g | m]) = fun ω ↦ c * P[g | m] ω :=
    funext fun ω ↦ smul_eq_mul c (P[g | m] ω)
  rwa [hl, hr] at h

private lemma condExp_add_ae {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    P[fun ω ↦ f ω + g ω | m] =ᵐ[P] fun ω ↦ P[f | m] ω + P[g | m] ω :=
  MeasureTheory.condExp_add hf hg m

private lemma integrable_const_mul_add {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    (c : ℝ) {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun ω ↦ c * (f ω + g ω)) P :=
  (hf.add hg).const_mul c

private lemma pathSigma_rpow {κ ρ L₀ q u Mws : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hL₀ : 0 ≤ L₀)
    (hq0 : 0 < q) (hCA : 0 ≤ steinTildeCA q u Mws) :
    pathSigma κ ρ L₀ q u Mws ^ q =
      (κ * ρ) ^ q * (2 : ℝ) ^ (q - 1) * L₀ ^ q * steinTildeCA q u Mws := by
  rw [pathSigma_def, Real.mul_rpow (by positivity) (Real.rpow_nonneg hCA _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg zero_le_two _),
    Real.mul_rpow (mul_nonneg hκ hρ) hL₀, Real.mul_rpow hκ hρ,
    ← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hq0.ne',
    ← Real.rpow_mul hCA, one_div_mul_cancel hq0.ne', Real.rpow_one]
  ring

private lemma pathAlpha_rpow {κ ρ L₁ q u : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hL₁ : 0 ≤ L₁)
    (hq0 : 0 < q) (hCB : 0 ≤ steinTildeCB q u) :
    pathAlpha κ ρ L₁ q u ^ q =
      (κ * ρ) ^ q * (2 : ℝ) ^ (q - 1) * L₁ ^ q * steinTildeCB q u := by
  rw [pathAlpha_def, Real.mul_rpow (by positivity) (Real.rpow_nonneg hCB _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg zero_le_two _),
    Real.mul_rpow (mul_nonneg hκ hρ) hL₁, Real.mul_rpow hκ hρ,
    ← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hq0.ne',
    ← Real.rpow_mul hCB, one_div_mul_cancel hq0.ne', Real.rpow_one]
  ring

private lemma expMeasure_one_add_div_rpow_eq {η q : ℝ} (hη : 0 < η) :
    ∫ s, (1 + s / η) ^ q ∂(ProbabilityTheory.expMeasure (1 / η)) =
      ∫ s, |1 + s / η| ^ q ∂(ProbabilityTheory.expMeasure (1 / η)) := by
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure (1 / η)] with s hs
  rw [abs_of_pos (by positivity)]

private lemma expMeasure_one_add_div_rpow_nonneg {η q : ℝ} (hη : 0 < η) :
    0 ≤ ∫ s, (1 + s / η) ^ q ∂(ProbabilityTheory.expMeasure (1 / η)) := by
  rw [expMeasure_one_add_div_rpow_eq hη]
  exact integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q

private lemma ransome_path_residual_ae_bound
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ L₀ L₁ ρ β : ℝ} {η : ℕ → ℝ}
    (hN : HasNormCompatibility N κ) (traj : RanSomeTrajectory P ℱ N ρ η β)
    {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) (t : ℕ) (hη : 0 < η t) :
    ∀ᵐ ω ∂P,
      ‖ransomePathResidual traj f t ω‖ ≤
        κ * ρ *
          (L₀ * (η t + traj.s t ω) * (1 + L₁ * ρ * traj.s t ω *
              Real.exp (L₁ * ρ * traj.s t ω)) +
            L₁ * (η t + traj.s t ω) * Real.exp (L₁ * ρ * traj.s t ω) *
              dualNorm N (gradient f (traj.x t ω))) := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.one_le
  filter_upwards [hasLaw_ae_pos_exp (traj.step_law t)] with ω hs_pos
  have hd := (traj.lmo_spec t ω).1
  have hρ : 0 ≤ ρ := (apply_nonneg N _).trans hd
  have hgrad_ray := hf.ray_grad_dualNorm_le (x := traj.x t ω) hN_zero hN hd hs_pos.le
  rw [← traj.x_step t ω] at hgrad_ray
  have hhess : ‖fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ≤
      κ * ρ * (L₀ + L₁ * Real.exp (L₁ * ρ * traj.s t ω) *
        (dualNorm N (gradient f (traj.x t ω)) + L₀ * ρ * traj.s t ω)) := by
    have h1 := hN.norm_le_mul_dualNorm (fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω))
    have h2 := dualNorm_apply_le_geomOpNorm hN_zero hN
      (fderiv ℝ (gradient f) (traj.x (t + 1) ω)) (traj.d t ω)
    have h3a := (hf.hessian_le (traj.x (t + 1) ω)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgrad_ray hf.L1_nonneg))
    have hL_nn : 0 ≤ L₀ + L₁ * Real.exp (L₁ * ρ * traj.s t ω) *
        (dualNorm N (gradient f (traj.x t ω)) + L₀ * ρ * traj.s t ω) := by
      have := hf.L0_nonneg; have := hf.L1_nonneg; have := hs_pos.le
      have := dualNorm_nonneg (hN.bddAbove (gradient f (traj.x t ω)))
      have := Real.exp_pos (L₁ * ρ * traj.s t ω)
      positivity
    have h3 := mul_le_mul (h3a.trans_eq (by ring)) hd (apply_nonneg N _) hL_nn
    calc
      ‖fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ≤
          κ * (geomOpNorm N (fderiv ℝ (gradient f) (traj.x (t + 1) ω)) * N (traj.d t ω)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hκ0)
      _ ≤ κ * ((L₀ + L₁ * Real.exp (L₁ * ρ * traj.s t ω) *
            (dualNorm N (gradient f (traj.x t ω)) + L₀ * ρ * traj.s t ω)) * ρ) :=
        mul_le_mul_of_nonneg_left h3 hκ0
      _ = _ := by ring
  have hsub := hf.ray_grad_sub_norm_le (x := traj.x t ω) hN_zero hN hd hs_pos.le
  rw [← traj.x_step t ω] at hsub
  have h1 : ‖η t • fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ≤
      η t * (κ * ρ * (L₀ + L₁ * Real.exp (L₁ * ρ * traj.s t ω) *
        (dualNorm N (gradient f (traj.x t ω)) + L₀ * ρ * traj.s t ω))) := by
    rw [norm_smul, Real.norm_of_nonneg hη.le]; exact mul_le_mul_of_nonneg_left hhess hη.le
  exact (norm_sub_le _ _).trans ((add_le_add h1 hsub).trans_eq (by ring))

private lemma ransome_tildeB_rpow_moment {η L₁ ρ q : ℝ} (hη : 0 < η) (hL₁ : 0 ≤ L₁) (hρ : 0 ≤ ρ)
    (hq1 : 1 < q) (hqu : q * (L₁ * ρ * η) ≤ 1 / 2) :
    let u := L₁ * ρ * η
    Integrable (fun s : ℝ ↦ (L₁ * (η + s) * Real.exp (L₁ * ρ * s)) ^ q)
        (ProbabilityTheory.expMeasure (1 / η)) ∧
      ∫ s, (L₁ * (η + s) * Real.exp (L₁ * ρ * s)) ^ q
          ∂(ProbabilityTheory.expMeasure (1 / η)) ≤
        L₁ ^ q * η ^ q * steinTildeCB q u := by
  intro u
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hqu_lt : q * u < 1 := lt_of_le_of_lt hqu (by norm_num)
  have hqu_nn : 0 ≤ q * u := mul_nonneg hq0.le (mul_nonneg (mul_nonneg hL₁ hρ) hη.le)
  have hlam : (q * (L₁ * ρ)) * η < 1 := by simpa [u, mul_assoc] using hqu_lt
  have hexp_int : Integrable (fun s : ℝ ↦ Real.exp (q * L₁ * ρ * s))
      (ProbabilityTheory.expMeasure (1 / η)) := by
    simpa [mul_assoc] using integrable_exp_mul_expMeasure_inv hη hlam
  have hsq_exp_int : Integrable (fun s : ℝ ↦ s ^ q * Real.exp (q * L₁ * ρ * s))
      (ProbabilityTheory.expMeasure (1 / η)) := by
    simpa [mul_assoc] using integrable_rpow_mul_exp_expMeasure hη hlam (by linarith : -1 < q)
  have hdom_int := ((hexp_int.const_mul (η ^ q)).add hsq_exp_int).const_mul
    (L₁ ^ q * (2 : ℝ) ^ (q - 1))
  have hae : ∀ᵐ s ∂(ProbabilityTheory.expMeasure (1 / η)),
      (L₁ * (η + s) * Real.exp (L₁ * ρ * s)) ^ q ≤
        L₁ ^ q * (2 : ℝ) ^ (q - 1) *
          (η ^ q * Real.exp (q * L₁ * ρ * s) + s ^ q * Real.exp (q * L₁ * ρ * s)) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (1 / η)] with s hs
    have hsplit := add_rpow_le_two_rpow_mul hη.le hs.le hq1.le
    have hexp_rpow : (Real.exp (L₁ * ρ * s)) ^ q = Real.exp (q * L₁ * ρ * s) := by
      rw [← Real.exp_mul]; congr 1; ring
    have h1 : (L₁ * (η + s) * Real.exp (L₁ * ρ * s)) ^ q =
        L₁ ^ q * ((η + s) ^ q * Real.exp (q * L₁ * ρ * s)) := by
      rw [mul_assoc, Real.mul_rpow hL₁ (by positivity),
        Real.mul_rpow (by linarith) (Real.exp_pos _).le, hexp_rpow]
    have h2 : (η + s) ^ q * Real.exp (q * L₁ * ρ * s) ≤
        (2 : ℝ) ^ (q - 1) * (η ^ q * Real.exp (q * L₁ * ρ * s) +
          s ^ q * Real.exp (q * L₁ * ρ * s)) := by
      have := mul_le_mul_of_nonneg_right hsplit (Real.exp_pos (q * L₁ * ρ * s)).le
      linarith
    rw [h1]; exact (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hL₁ q)).trans_eq (by ring)
  have hsm : StronglyMeasurable (fun s : ℝ ↦ (L₁ * (η + s) * Real.exp (L₁ * ρ * s)) ^ q) :=
    (Real.continuous_rpow_const hq0.le).comp_stronglyMeasurable
      (((continuous_const.mul (continuous_const.add continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).stronglyMeasurable)
  have hint_lhs : Integrable (fun s : ℝ ↦ (L₁ * (η + s) * Real.exp (L₁ * ρ * s)) ^ q)
      (ProbabilityTheory.expMeasure (1 / η)) := by
    refine hdom_int.mono' hsm.aestronglyMeasurable ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (1 / η), hae] with s hs hbd
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) q)]; exact hbd
  refine ⟨hint_lhs, ?_⟩
  have hmono := integral_mono_ae hint_lhs hdom_int hae
  dsimp only [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add (hexp_int.const_mul (η ^ q)) hsq_exp_int,
    integral_const_mul,
    show ∫ s, Real.exp (q * L₁ * ρ * s) ∂(ProbabilityTheory.expMeasure (1 / η)) = 1 / (1 - q * u)
      from by simpa [u, mul_assoc] using expMeasure_exp_moment hη hlam,
    show ∫ s, s ^ q * Real.exp (q * L₁ * ρ * s) ∂(ProbabilityTheory.expMeasure (1 / η)) =
      Real.Gamma (q + 1) * η ^ q / (1 - q * u) ^ (q + 1) from by
      simpa [u, mul_assoc] using expMeasure_rpow_exp_moment hη hlam (by linarith : -1 < q)] at hmono
  have h1m_pos : 0 < 1 - q * u := sub_pos.2 hqu_lt
  have hinv_le : 1 / (1 - q * u) ≤ 1 / (1 - q * u) ^ (q + 1) := by
    have hpow := Real.rpow_le_rpow_of_exponent_ge h1m_pos (sub_le_self 1 hqu_nn)
      (by linarith : 1 ≤ q + 1)
    rw [Real.rpow_one] at hpow
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos h1m_pos _) hpow
  have hbr : η ^ q * (1 / (1 - q * u)) + Real.Gamma (q + 1) * η ^ q / (1 - q * u) ^ (q + 1) ≤
      η ^ q * (1 + Real.Gamma (q + 1)) / (1 - q * u) ^ (q + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hη.le q)
    exact (add_le_add h1 le_rfl).trans_eq (by ring)
  refine hmono.trans ((mul_le_mul_of_nonneg_left hbr (by positivity)).trans_eq ?_)
  rw [steinTildeCB_def]; ring

private lemma ransome_tildeA_rpow_moment {η L₀ L₁ ρ q Mws : ℝ} (hη : 0 < η) (hL₀ : 0 ≤ L₀)
    (hL₁ : 0 ≤ L₁) (hρ : 0 ≤ ρ) (hq1 : 1 < q) (hqu : q * (L₁ * ρ * η) ≤ 1 / 2)
    (hMws : ∫ s, (1 + s / η) ^ q ∂(ProbabilityTheory.expMeasure (1 / η)) ≤ Mws) :
    let u := L₁ * ρ * η
    Integrable (fun s : ℝ ↦
        (L₀ * (η + s) * (1 + L₁ * ρ * s * Real.exp (L₁ * ρ * s))) ^ q)
        (ProbabilityTheory.expMeasure (1 / η)) ∧
      ∫ s, (L₀ * (η + s) * (1 + L₁ * ρ * s * Real.exp (L₁ * ρ * s))) ^ q
          ∂(ProbabilityTheory.expMeasure (1 / η)) ≤
        L₀ ^ q * η ^ q * steinTildeCA q u Mws := by
  intro u
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hr : 0 < 1 / η := one_div_pos.2 hη
  have hqu_lt : q * u < 1 := lt_of_le_of_lt hqu (by norm_num)
  have hqu_nn : 0 ≤ q * u := mul_nonneg hq0.le (mul_nonneg (mul_nonneg hL₁ hρ) hη.le)
  have hlam : (q * (L₁ * ρ)) * η < 1 := by simpa [u, mul_assoc] using hqu_lt
  have hadd_int : Integrable (fun s : ℝ ↦ (η + s) ^ q)
      (ProbabilityTheory.expMeasure (1 / η)) := by
    have h0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ProbabilityTheory.expMeasure (1 / η)) := by
      simpa using TauCeti.Probability.integrable_pow_expMeasure hr 0
    have hq_int : Integrable (fun s : ℝ ↦ (s / η) ^ q)
        (ProbabilityTheory.expMeasure (1 / η)) := by
      refine (((TauCeti.Probability.integrable_rpow_expMeasure_iff hr q).2
        (by linarith)).const_mul (η ^ q)⁻¹).congr ?_
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure (1 / η)] with s hs
      rw [Real.div_rpow hs.le hη.le, div_eq_mul_inv, mul_comm]
    refine (((h0.add hq_int).const_mul ((2 : ℝ) ^ (q - 1))).const_mul (η ^ q)).mono'
      ((Real.continuous_rpow_const hq0.le).comp_stronglyMeasurable
        (continuous_const.add continuous_id).stronglyMeasurable).aestronglyMeasurable ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (1 / η)] with s hs
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) q)]
    have heq : η + s = η * (1 + s / η) := by field_simp [hη.ne']
    rw [heq, Real.mul_rpow hη.le (by positivity)]
    have := add_rpow_le_two_rpow_mul zero_le_one (div_nonneg hs.le hη.le) hq1.le
    rw [Real.one_rpow] at this
    exact mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hη.le q)
  have hadd_m : ∫ s, (η + s) ^ q ∂(ProbabilityTheory.expMeasure (1 / η)) ≤ η ^ q * Mws := by
    have hae : (fun s : ℝ ↦ (η + s) ^ q) =ᵐ[ProbabilityTheory.expMeasure (1 / η)]
        fun s : ℝ ↦ η ^ q * (1 + s / η) ^ q := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure (1 / η)] with s hs
      have heq : η + s = η * (1 + s / η) := by field_simp [hη.ne']
      rw [heq, Real.mul_rpow hη.le (by positivity)]
    rw [integral_congr_ae hae, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hMws (Real.rpow_nonneg hη.le q)
  have hsq_exp_int : Integrable (fun s : ℝ ↦ s ^ q * Real.exp (q * L₁ * ρ * s))
      (ProbabilityTheory.expMeasure (1 / η)) := by
    simpa [mul_assoc] using integrable_rpow_mul_exp_expMeasure hη hlam (by linarith : -1 < q)
  have h2q_exp_int : Integrable (fun s : ℝ ↦ s ^ (2 * q) * Real.exp (q * L₁ * ρ * s))
      (ProbabilityTheory.expMeasure (1 / η)) := by
    simpa [mul_assoc] using integrable_rpow_mul_exp_expMeasure hη hlam (by linarith : -1 < 2 * q)
  let c2 : ℝ := (L₁ * ρ) ^ q * (2 : ℝ) ^ (q - 1)
  have hinner_int : Integrable (fun s : ℝ ↦
      η ^ q * (s ^ q * Real.exp (q * L₁ * ρ * s)) + s ^ (2 * q) * Real.exp (q * L₁ * ρ * s))
      (ProbabilityTheory.expMeasure (1 / η)) :=
    (hsq_exp_int.const_mul (η ^ q)).add h2q_exp_int
  have hsec_int : Integrable (fun s : ℝ ↦
      c2 * (η ^ q * (s ^ q * Real.exp (q * L₁ * ρ * s)) +
        s ^ (2 * q) * Real.exp (q * L₁ * ρ * s)))
      (ProbabilityTheory.expMeasure (1 / η)) :=
    hinner_int.const_mul c2
  have hdom_int : Integrable (fun s : ℝ ↦ L₀ ^ q * (2 : ℝ) ^ (q - 1) * ((η + s) ^ q +
      c2 * (η ^ q * (s ^ q * Real.exp (q * L₁ * ρ * s)) +
        s ^ (2 * q) * Real.exp (q * L₁ * ρ * s))))
      (ProbabilityTheory.expMeasure (1 / η)) :=
    (hadd_int.add hsec_int).const_mul (L₀ ^ q * (2 : ℝ) ^ (q - 1))
  have hae : ∀ᵐ s ∂(ProbabilityTheory.expMeasure (1 / η)),
      (L₀ * (η + s) * (1 + L₁ * ρ * s * Real.exp (L₁ * ρ * s))) ^ q ≤
        L₀ ^ q * (2 : ℝ) ^ (q - 1) * ((η + s) ^ q + c2 *
          (η ^ q * (s ^ q * Real.exp (q * L₁ * ρ * s)) +
            s ^ (2 * q) * Real.exp (q * L₁ * ρ * s))) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (1 / η)] with s hs
    have hsplit1 := add_rpow_le_two_rpow_mul zero_le_one
      (by positivity : 0 ≤ L₁ * ρ * s * Real.exp (L₁ * ρ * s)) hq1.le
    rw [Real.one_rpow] at hsplit1
    have hsplit2 := add_rpow_le_two_rpow_mul hη.le hs.le hq1.le
    have hexp_rpow : (Real.exp (L₁ * ρ * s)) ^ q = Real.exp (q * L₁ * ρ * s) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hs2q : s ^ q * s ^ q = s ^ (2 * q) := by rw [← Real.rpow_add hs]; congr 1; ring
    have hpow_eq : (L₀ * (η + s) * (1 + L₁ * ρ * s * Real.exp (L₁ * ρ * s))) ^ q =
        L₀ ^ q * ((η + s) ^ q * (1 + L₁ * ρ * s * Real.exp (L₁ * ρ * s)) ^ q) := by
      rw [mul_assoc, Real.mul_rpow hL₀ (by positivity),
        Real.mul_rpow (by linarith) (by positivity)]
    have hterm_eq : (L₁ * ρ * s * Real.exp (L₁ * ρ * s)) ^ q =
        (L₁ * ρ) ^ q * (s ^ q * Real.exp (q * L₁ * ρ * s)) := by
      rw [mul_assoc (L₁ * ρ) s (Real.exp _), Real.mul_rpow (mul_nonneg hL₁ hρ) (by positivity),
        Real.mul_rpow hs.le (Real.exp_pos _).le, hexp_rpow]
    have hsecond : (η + s) ^ q * (L₁ * ρ * s * Real.exp (L₁ * ρ * s)) ^ q ≤
        c2 * (η ^ q * (s ^ q * Real.exp (q * L₁ * ρ * s)) +
          s ^ (2 * q) * Real.exp (q * L₁ * ρ * s)) := by
      rw [hterm_eq]
      have h1 := mul_le_mul_of_nonneg_right hsplit2 (by positivity :
        0 ≤ (L₁ * ρ) ^ q * (s ^ q * Real.exp (q * L₁ * ρ * s)))
      refine h1.trans_eq ?_; dsimp only [c2]
      calc _ = (L₁ * ρ) ^ q * (2 : ℝ) ^ (q - 1) *
            (η ^ q * (s ^ q * Real.exp (q * L₁ * ρ * s)) +
              (s ^ q * s ^ q) * Real.exp (q * L₁ * ρ * s)) := by ring
        _ = _ := by rw [hs2q]
    have hprod : (η + s) ^ q * (1 + L₁ * ρ * s * Real.exp (L₁ * ρ * s)) ^ q ≤
        (2 : ℝ) ^ (q - 1) * ((η + s) ^ q + c2 *
          (η ^ q * (s ^ q * Real.exp (q * L₁ * ρ * s)) +
            s ^ (2 * q) * Real.exp (q * L₁ * ρ * s))) := by
      have h1 := mul_le_mul_of_nonneg_left hsplit1 (Real.rpow_nonneg (add_nonneg hη.le hs.le) q)
      have h2 := mul_le_mul_of_nonneg_left (add_le_add (le_refl ((η + s) ^ q)) hsecond)
        (Real.rpow_nonneg zero_le_two (q - 1))
      exact (h1.trans_eq (by ring)).trans h2
    rw [hpow_eq]
    exact (mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hL₀ q)).trans_eq (by ring)
  have hsm : StronglyMeasurable
      (fun s : ℝ ↦ (L₀ * (η + s) * (1 + L₁ * ρ * s * Real.exp (L₁ * ρ * s))) ^ q) :=
    (Real.continuous_rpow_const hq0.le).comp_stronglyMeasurable
      (((continuous_const.mul (continuous_const.add continuous_id)).mul
        (continuous_const.add ((continuous_const.mul continuous_id).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))))).stronglyMeasurable)
  have hint_lhs : Integrable
      (fun s : ℝ ↦ (L₀ * (η + s) * (1 + L₁ * ρ * s * Real.exp (L₁ * ρ * s))) ^ q)
      (ProbabilityTheory.expMeasure (1 / η)) := by
    refine hdom_int.mono' hsm.aestronglyMeasurable ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (1 / η), hae] with s hs hbd
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) q)]; exact hbd
  refine ⟨hint_lhs, ?_⟩
  have hmono := integral_mono_ae hint_lhs hdom_int hae
  rw [integral_const_mul, integral_add hadd_int hsec_int,
    integral_const_mul, integral_add (hsq_exp_int.const_mul (η ^ q)) h2q_exp_int,
    integral_const_mul,
    show ∫ s, s ^ q * Real.exp (q * L₁ * ρ * s) ∂(ProbabilityTheory.expMeasure (1 / η)) =
      Real.Gamma (q + 1) * η ^ q / (1 - q * u) ^ (q + 1) from by
      simpa [u, mul_assoc] using expMeasure_rpow_exp_moment hη hlam (by linarith : -1 < q),
    show ∫ s, s ^ (2 * q) * Real.exp (q * L₁ * ρ * s) ∂(ProbabilityTheory.expMeasure (1 / η)) =
      Real.Gamma (2 * q + 1) * η ^ (2 * q) / (1 - q * u) ^ (2 * q + 1) from by
      simpa [u, mul_assoc] using
        expMeasure_rpow_exp_moment hη hlam (by linarith : -1 < 2 * q)] at hmono
  have h1m_pos : 0 < 1 - q * u := sub_pos.2 hqu_lt
  have hinv_le : 1 / (1 - q * u) ^ (q + 1) ≤ 1 / (1 - q * u) ^ (2 * q + 1) := by
    have hpow := Real.rpow_le_rpow_of_exponent_ge h1m_pos (sub_le_self 1 hqu_nn)
      (by linarith : q + 1 ≤ 2 * q + 1)
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos h1m_pos _) hpow
  have hη2q : η ^ q * η ^ q = η ^ (2 * q) := by rw [← Real.rpow_add hη]; congr 1; ring
  have hgam_pos : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hbr_sec : η ^ q * (Real.Gamma (q + 1) * η ^ q / (1 - q * u) ^ (q + 1)) +
      Real.Gamma (2 * q + 1) * η ^ (2 * q) / (1 - q * u) ^ (2 * q + 1) ≤
      η ^ (2 * q) * (Real.Gamma (q + 1) + Real.Gamma (2 * q + 1)) / (1 - q * u) ^ (2 * q + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hinv_le
      (mul_nonneg hgam_pos.le (Real.rpow_nonneg hη.le (2 * q)))
    have hlhs : η ^ q * (Real.Gamma (q + 1) * η ^ q / (1 - q * u) ^ (q + 1)) =
        Real.Gamma (q + 1) * η ^ (2 * q) * (1 / (1 - q * u) ^ (q + 1)) := by rw [← hη2q]; ring
    rw [hlhs]; exact (add_le_add h1 le_rfl).trans_eq (by ring)
  have hc2_mul : c2 * (η ^ q * (Real.Gamma (q + 1) * η ^ q / (1 - q * u) ^ (q + 1)) +
      Real.Gamma (2 * q + 1) * η ^ (2 * q) / (1 - q * u) ^ (2 * q + 1)) ≤
      η ^ q * (u ^ q * ((2 : ℝ) ^ (q - 1) * (Real.Gamma (q + 1) + Real.Gamma (2 * q + 1)) /
        (1 - q * u) ^ (2 * q + 1))) := by
    refine (mul_le_mul_of_nonneg_left hbr_sec (by positivity : 0 ≤ c2)).trans_eq ?_
    have hu_eq : (L₁ * ρ) ^ q * η ^ (2 * q) = η ^ q * u ^ q := by
      rw [← hη2q, ← mul_assoc, ← Real.mul_rpow (mul_nonneg hL₁ hρ) hη.le]; dsimp [u]; ring
    dsimp [c2]
    calc _ = ((L₁ * ρ) ^ q * η ^ (2 * q)) * ((2 : ℝ) ^ (q - 1) *
          (Real.Gamma (q + 1) + Real.Gamma (2 * q + 1)) / (1 - q * u) ^ (2 * q + 1)) := by ring
      _ = _ := by rw [hu_eq]; ring
  have htot : ∫ s, (η + s) ^ q ∂(ProbabilityTheory.expMeasure (1 / η)) +
      c2 * (η ^ q * (Real.Gamma (q + 1) * η ^ q / (1 - q * u) ^ (q + 1)) +
        Real.Gamma (2 * q + 1) * η ^ (2 * q) / (1 - q * u) ^ (2 * q + 1)) ≤
      η ^ q * (Mws + u ^ q * ((2 : ℝ) ^ (q - 1) *
        (Real.Gamma (q + 1) + Real.Gamma (2 * q + 1)) / (1 - q * u) ^ (2 * q + 1))) := by
    linarith
  refine hmono.trans ((mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq ?_)
  rw [steinTildeCA_def]; ring

private lemma ransome_oracle_residual_condExp_le_aux
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ ρ β q σh αh cB : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) (t : ℕ)
    (hq1 : 1 < q) (hσh : 0 ≤ σh) (hαh : 0 ≤ αh) (hcB : 0 ≤ cB)
    (hη : 0 < η t) (hqu : q * (L₁ * ρ * η t) ≤ 1 / 2)
    {h : ℕ → Ω → E}
    (hh_int : Integrable (fun ω ↦
      ‖h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ^ q) P)
    (hh_mom : P[fun ω ↦
        ‖h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ^ q |
        postStepFiltration ℱ traj.s t] ≤ᵐ[P] fun ω ↦
      cB * (σh ^ q + αh ^ q * dualNorm N (gradient f (traj.x (t + 1) ω)) ^ q) *
        N (traj.d t ω) ^ q)
    (hgrad_q_int : Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω)) ^ q) P) :
    let u := L₁ * ρ * η t
    let T1 : Ω → E := fun ω ↦
      η t • (h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω))
    Integrable (fun ω ↦ ‖T1 ω‖ ^ q) P ∧
      P[fun ω ↦ ‖T1 ω‖ ^ q | ℱ t] ≤ᵐ[P] fun ω ↦
        cB * (η t ^ q * ρ ^ q) * (σh ^ q +
          ((2 : ℝ) ^ (q - 1) * αh ^ q / (1 - q * u)) * dualNorm N (gradient f (traj.x t ω)) ^ q +
          αh ^ q * L₀ ^ q * ρ ^ q * η t ^ q *
            ((2 : ℝ) ^ (q - 1) * Real.Gamma (q + 1) / (1 - q * u) ^ (q + 1))) := by
  intro u T1
  have _ : Nonempty Ω := nonempty_of_isProbabilityMeasure_hn P
  have hρ : 0 ≤ ρ := (apply_nonneg N _).trans (traj.lmo_spec t (Classical.arbitrary Ω)).1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hqu_lt : q * u < 1 := lt_of_le_of_lt hqu (by norm_num)
  have hlam : (q * (L₁ * ρ)) * η t < 1 := by simpa [u, mul_assoc] using hqu_lt
  have hT1_eq : (fun ω ↦ ‖T1 ω‖ ^ q) = fun ω ↦ η t ^ q *
      ‖h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ^ q := by
    ext ω; dsimp only [T1]; rw [norm_smul, Real.norm_of_nonneg hη.le,
      Real.mul_rpow hη.le (norm_nonneg _)]
  have hT1_int : Integrable (fun ω ↦ ‖T1 ω‖ ^ q) P := hT1_eq ▸ hh_int.const_mul (η t ^ q)
  refine ⟨hT1_int, ?_⟩
  let hexp_s : ℝ → ℝ := fun s ↦ Real.exp (q * L₁ * ρ * s)
  let hsq_s : ℝ → ℝ := fun s ↦ s ^ q * Real.exp (q * L₁ * ρ * s)
  have hexp_beta : Integrable hexp_s (ProbabilityTheory.expMeasure (1 / η t)) := by
    simpa [hexp_s, mul_assoc] using integrable_exp_mul_expMeasure_inv hη hlam
  have hsq_beta : Integrable hsq_s (ProbabilityTheory.expMeasure (1 / η t)) := by
    simpa [hsq_s, mul_assoc] using integrable_rpow_mul_exp_expMeasure hη hlam (by linarith : -1 < q)
  have hs_meas : Measurable (traj.s t) := (traj.s_adapted t).mono (ℱ.le (t + 1)) le_rfl
  have hexp_meas : Measurable hexp_s :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
  have hsq_meas : Measurable hsq_s :=
    ((Real.continuous_rpow_const hq0.le).measurable).mul hexp_meas
  have hgrad_sm : StronglyMeasurable[ℱ t] (fun ω ↦ dualNorm N (gradient f (traj.x t ω)) ^ q) :=
    ((Real.continuous_rpow_const hq0.le).comp
      ((continuous_dualNorm hN).comp (continuous_grad_two hf.contDiff))).comp_stronglyMeasurable
      (traj.x_adapted t)
  obtain ⟨hexp_grad_int, hexp_grad_ce⟩ := condExp_mul_indep_comp_eq (traj.step_law t) hs_meas
    (ℱ t) (ℱ.le t) (traj.step_indep t) hgrad_sm hgrad_q_int hexp_meas hexp_beta
  have hsq_P : Integrable (fun ω ↦ hsq_s (traj.s t ω)) P :=
    (traj.step_law t).integrable_comp hsq_beta
  have hsq_ce := condExp_indep_comp_eq_integral (traj.step_law t) hs_meas (ℱ t) (ℱ.le t)
    (traj.step_indep t) hsq_meas (φ := hsq_s)
  let V : Ω → ℝ := fun ω ↦ cB * (η t ^ q * ρ ^ q) * (σh ^ q +
    αh ^ q * (2 : ℝ) ^ (q - 1) * (dualNorm N (gradient f (traj.x t ω)) ^ q * hexp_s (traj.s t ω) +
      L₀ ^ q * ρ ^ q * hsq_s (traj.s t ω)))
  have hAB_int : Integrable (fun ω ↦ αh ^ q * (2 : ℝ) ^ (q - 1) *
      (dualNorm N (gradient f (traj.x t ω)) ^ q * hexp_s (traj.s t ω) +
        L₀ ^ q * ρ ^ q * hsq_s (traj.s t ω))) P :=
    integrable_const_mul_add (αh ^ q * (2 : ℝ) ^ (q - 1)) hexp_grad_int
      (hsq_P.const_mul (L₀ ^ q * ρ ^ q))
  have hV_int : Integrable V P :=
    integrable_const_mul_add (cB * (η t ^ q * ρ ^ q)) (integrable_const (σh ^ q)) hAB_int
  have hce_post : P[fun ω ↦ ‖T1 ω‖ ^ q | postStepFiltration ℱ traj.s t] ≤ᵐ[P] V := by
    have hsmul := condExp_const_mul_ae (P := P) (m := postStepFiltration ℱ traj.s t) (η t ^ q)
      (fun ω ↦ ‖h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ^ q)
    filter_upwards [hsmul, hh_mom, hasLaw_ae_pos_exp (traj.step_law t)] with ω hsm hω hs_pos
    have hsm' : P[fun ω' ↦ η t ^ q * ‖h (t + 1) ω' -
          fderiv ℝ (gradient f) (traj.x (t + 1) ω') (traj.d t ω')‖ ^ q |
          postStepFiltration ℱ traj.s t] ω =
        η t ^ q * P[fun ω' ↦ ‖h (t + 1) ω' -
          fderiv ℝ (gradient f) (traj.x (t + 1) ω') (traj.d t ω')‖ ^ q |
          postStepFiltration ℱ traj.s t] ω := hsm
    rw [hT1_eq, hsm']
    have hNd := Real.rpow_le_rpow (apply_nonneg N _) (traj.lmo_spec t ω).1 hq0.le
    have hgn1_nn : 0 ≤ dualNorm N (gradient f (traj.x (t + 1) ω)) := dualNorm_nonneg (hN.bddAbove _)
    have hgn0_nn : 0 ≤ dualNorm N (gradient f (traj.x t ω)) := dualNorm_nonneg (hN.bddAbove _)
    have hgrad_ray := hf.ray_grad_dualNorm_le (x := traj.x t ω) hN_zero hN (traj.lmo_spec t ω).1
      hs_pos.le
    rw [← traj.x_step t ω] at hgrad_ray
    have hrpow_ray := Real.rpow_le_rpow hgn1_nn hgrad_ray hq0.le
    have hsplit := add_rpow_le_two_rpow_mul hgn0_nn
      (mul_nonneg (mul_nonneg hf.L0_nonneg hρ) hs_pos.le) hq1.le
    have hexp_rpow : (Real.exp (L₁ * ρ * traj.s t ω)) ^ q = hexp_s (traj.s t ω) := by
      dsimp only [hexp_s]; rw [← Real.exp_mul]; congr 1; ring
    rw [Real.mul_rpow (Real.exp_pos _).le
        (add_nonneg hgn0_nn (mul_nonneg (mul_nonneg hf.L0_nonneg hρ) hs_pos.le)),
      hexp_rpow] at hrpow_ray
    have hgrad_q_bd : dualNorm N (gradient f (traj.x (t + 1) ω)) ^ q ≤
        (2 : ℝ) ^ (q - 1) * (dualNorm N (gradient f (traj.x t ω)) ^ q * hexp_s (traj.s t ω) +
          L₀ ^ q * ρ ^ q * hsq_s (traj.s t ω)) := by
      refine (hrpow_ray.trans (mul_le_mul_of_nonneg_left hsplit (Real.exp_pos _).le)).trans_eq ?_
      rw [Real.mul_rpow (mul_nonneg hf.L0_nonneg hρ) hs_pos.le,
        Real.mul_rpow hf.L0_nonneg hρ]
      dsimp only [hexp_s, hsq_s]; ring
    have h1 := hω.trans (mul_le_mul_of_nonneg_left hNd (by positivity))
    have h2 : η t ^ q * (cB * (σh ^ q + αh ^ q *
          dualNorm N (gradient f (traj.x (t + 1) ω)) ^ q) * ρ ^ q) ≤ V ω := by
      have h3 := mul_le_mul_of_nonneg_left hgrad_q_bd (Real.rpow_nonneg hαh q)
      have h4 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (add_le_add (le_refl (σh ^ q)) h3)
          (Real.rpow_nonneg hρ q))
        (mul_nonneg (Real.rpow_nonneg hη.le q) hcB)
      calc η t ^ q * (cB * (σh ^ q + αh ^ q *
            dualNorm N (gradient f (traj.x (t + 1) ω)) ^ q) * ρ ^ q)
          = η t ^ q * cB * ((σh ^ q + αh ^ q *
              dualNorm N (gradient f (traj.x (t + 1) ω)) ^ q) * ρ ^ q) := by ring
        _ ≤ η t ^ q * cB * ((σh ^ q + αh ^ q * ((2 : ℝ) ^ (q - 1) *
              (dualNorm N (gradient f (traj.x t ω)) ^ q * hexp_s (traj.s t ω) +
                L₀ ^ q * ρ ^ q * hsq_s (traj.s t ω)))) * ρ ^ q) := h4
        _ = V ω := by dsimp only [V]; ring
    exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hη.le q)).trans h2
  have htower := MeasureTheory.condExp_condExp_of_le (μ := P)
    (f := fun ω ↦ ‖T1 ω‖ ^ q)
    (le_postStepFiltration ℱ traj.s t) (postStepFiltration_le ℱ traj.s t (traj.s_adapted t))
  have hmono := MeasureTheory.condExp_mono integrable_condExp hV_int hce_post (m := ℱ t)
  have hsmul_V := condExp_const_mul_ae (P := P) (m := ℱ t) (cB * (η t ^ q * ρ ^ q))
    (fun ω ↦ σh ^ q + αh ^ q * (2 : ℝ) ^ (q - 1) *
      (dualNorm N (gradient f (traj.x t ω)) ^ q * hexp_s (traj.s t ω) +
        L₀ ^ q * ρ ^ q * hsq_s (traj.s t ω)))
  have hadd_V := condExp_add_ae (P := P) (m := ℱ t) (integrable_const (σh ^ q)) hAB_int
  have hsmul_a := condExp_const_mul_ae (P := P) (m := ℱ t) (αh ^ q * (2 : ℝ) ^ (q - 1))
    (fun ω ↦ dualNorm N (gradient f (traj.x t ω)) ^ q * hexp_s (traj.s t ω) +
      L₀ ^ q * ρ ^ q * hsq_s (traj.s t ω))
  have hadd_a := condExp_add_ae (P := P) (m := ℱ t) hexp_grad_int
    (hsq_P.const_mul (L₀ ^ q * ρ ^ q))
  have hsmul_L := condExp_const_mul_ae (P := P) (m := ℱ t) (L₀ ^ q * ρ ^ q)
    (fun ω ↦ hsq_s (traj.s t ω))
  have hconst_ce := MeasureTheory.condExp_const (μ := P) (ℱ.le t) (σh ^ q)
  have hexp_val : ∫ s, hexp_s s ∂(ProbabilityTheory.expMeasure (1 / η t)) = 1 / (1 - q * u) := by
    simpa [hexp_s, u, mul_assoc] using expMeasure_exp_moment hη hlam
  have hsq_val : ∫ s, hsq_s s ∂(ProbabilityTheory.expMeasure (1 / η t)) =
      Real.Gamma (q + 1) * η t ^ q / (1 - q * u) ^ (q + 1) := by
    simpa [hsq_s, u, mul_assoc] using expMeasure_rpow_exp_moment hη hlam (by linarith : -1 < q)
  filter_upwards [htower, hmono, hsmul_V, hadd_V, hsmul_a, hadd_a, hsmul_L,
      hexp_grad_ce, hsq_ce] with ω htw hm hsmV haV hsma haa hsmL hce1 hce2
  have hsmul_V' : P[V | ℱ t] ω = cB * (η t ^ q * ρ ^ q) * P[fun ω' ↦ σh ^ q +
      αh ^ q * (2 : ℝ) ^ (q - 1) *
        (dualNorm N (gradient f (traj.x t ω')) ^ q * hexp_s (traj.s t ω') +
        L₀ ^ q * ρ ^ q * hsq_s (traj.s t ω')) | ℱ t] ω := hsmV
  have hsmul_a' : P[fun ω' ↦ αh ^ q * (2 : ℝ) ^ (q - 1) *
        (dualNorm N (gradient f (traj.x t ω')) ^ q * hexp_s (traj.s t ω') +
          L₀ ^ q * ρ ^ q * hsq_s (traj.s t ω')) | ℱ t] ω =
      αh ^ q * (2 : ℝ) ^ (q - 1) * P[fun ω' ↦
        dualNorm N (gradient f (traj.x t ω')) ^ q * hexp_s (traj.s t ω') +
          L₀ ^ q * ρ ^ q * hsq_s (traj.s t ω') | ℱ t] ω := hsma
  have hsmul_L' : P[fun ω' ↦ L₀ ^ q * ρ ^ q * hsq_s (traj.s t ω') | ℱ t] ω =
      L₀ ^ q * ρ ^ q * P[fun ω' ↦ hsq_s (traj.s t ω') | ℱ t] ω := hsmL
  rw [← htw]; refine hm.trans_eq ?_
  rw [hsmul_V', haV, hconst_ce, hsmul_a', haa, hce1, hsmul_L', hce2, hexp_val, hsq_val]; ring

end Helpers

/-- **Unconstrained Path-Residual Moment Bound (parametric `Mws`, `eq:app:T2-final` /
`eq:app:path-consts`)**. -/
theorem ransome_path_residual_moment_le_of_bound
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ ρ β q Mws : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) (t : ℕ)
    (hq1 : 1 < q) (hη : 0 < η t) (hqu : q * (L₁ * ρ * η t) ≤ 1 / 2)
    (hMws : ∫ s, (1 + s / η t) ^ q ∂(ProbabilityTheory.expMeasure (1 / η t)) ≤ Mws)
    (hgrad_q_int : Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω)) ^ q) P) :
    let u := L₁ * ρ * η t
    let T2 : Ω → E := ransomePathResidual traj f t
    Integrable (fun ω ↦ ‖T2 ω‖ ^ q) P ∧ Integrable T2 P ∧
      P[fun ω ↦ ‖T2 ω‖ ^ q | ℱ t] ≤ᵐ[P] fun ω ↦
        η t ^ q * (pathSigma κ ρ L₀ q u Mws ^ q +
          pathAlpha κ ρ L₁ q u ^ q * dualNorm N (gradient f (traj.x t ω)) ^ q) := by
  intro u T2
  have _ : Nonempty Ω := nonempty_of_isProbabilityMeasure_hn P
  have hρ : 0 ≤ ρ := (apply_nonneg N _).trans (traj.lmo_spec t (Classical.arbitrary Ω)).1
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.one_le
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hqu_lt : q * u < 1 := lt_of_le_of_lt hqu (by norm_num)
  have hMws_nn : 0 ≤ Mws := (expMeasure_one_add_div_rpow_nonneg hη).trans hMws
  have hu_nn : 0 ≤ u := mul_nonneg (mul_nonneg hf.L1_nonneg hρ) hη.le
  obtain ⟨hA_int, hA_mom⟩ :=
    ransome_tildeA_rpow_moment hη hf.L0_nonneg hf.L1_nonneg hρ hq1 hqu hMws
  obtain ⟨hB_int, hB_mom⟩ := ransome_tildeB_rpow_moment hη hf.L1_nonneg hρ hq1 hqu
  let Atil : ℝ → ℝ := fun s ↦ L₀ * (η t + s) * (1 + L₁ * ρ * s * Real.exp (L₁ * ρ * s))
  let Btil : ℝ → ℝ := fun s ↦ L₁ * (η t + s) * Real.exp (L₁ * ρ * s)
  have hAtil_meas : Measurable (fun s : ℝ ↦ Atil s ^ q) :=
    (((continuous_const.mul (continuous_const.add continuous_id)).mul
      (continuous_const.add ((continuous_const.mul continuous_id).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))))).rpow_const
      fun _ ↦ Or.inr hq0.le).measurable
  have hBtil_meas : Measurable (fun s : ℝ ↦ Btil s ^ q) :=
    (((continuous_const.mul (continuous_const.add continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).rpow_const
      fun _ ↦ Or.inr hq0.le).measurable
  have hs_meas : Measurable (traj.s t) := (traj.s_adapted t).mono (ℱ.le (t + 1)) le_rfl
  have hA_P : Integrable (fun ω ↦ Atil (traj.s t ω) ^ q) P :=
    (traj.step_law t).integrable_comp hA_int
  have hgrad_sm : StronglyMeasurable[ℱ t] (fun ω ↦ dualNorm N (gradient f (traj.x t ω)) ^ q) :=
    ((Real.continuous_rpow_const hq0.le).comp
      ((continuous_dualNorm hN).comp (continuous_grad_two hf.contDiff))).comp_stronglyMeasurable
      (traj.x_adapted t)
  obtain ⟨hBG_P, hBG_ce⟩ := condExp_mul_indep_comp_eq (traj.step_law t) hs_meas (ℱ t) (ℱ.le t)
    (traj.step_indep t) hgrad_sm hgrad_q_int hBtil_meas hB_int
  have hA_ce := condExp_indep_comp_eq_integral (traj.step_law t) hs_meas (ℱ t) (ℱ.le t)
    (traj.step_indep t) hAtil_meas (φ := fun s ↦ Atil s ^ q)
  let c0 : ℝ := (κ * ρ) ^ q * (2 : ℝ) ^ (q - 1)
  have hae_rpow : ∀ᵐ ω ∂P, ‖T2 ω‖ ^ q ≤
      c0 * (Atil (traj.s t ω) ^ q +
        dualNorm N (gradient f (traj.x t ω)) ^ q * Btil (traj.s t ω) ^ q) := by
    filter_upwards [hasLaw_ae_pos_exp (traj.step_law t),
      ransome_path_residual_ae_bound hN_zero hN traj hf t hη] with ω hs_pos hbd
    have hA_nn : 0 ≤ Atil (traj.s t ω) := by
      dsimp only [Atil]; have := hf.L0_nonneg; have := hf.L1_nonneg
      have := Real.exp_pos (L₁ * ρ * traj.s t ω); positivity
    have hB_nn : 0 ≤ Btil (traj.s t ω) := by
      dsimp only [Btil]; have := hf.L1_nonneg
      have := Real.exp_pos (L₁ * ρ * traj.s t ω); positivity
    have hgn_nn : 0 ≤ dualNorm N (gradient f (traj.x t ω)) := dualNorm_nonneg (hN.bddAbove _)
    have hnorm : ‖T2 ω‖ ≤ κ * ρ * (Atil (traj.s t ω) +
        Btil (traj.s t ω) * dualNorm N (gradient f (traj.x t ω))) := by
      refine hbd.trans_eq ?_; dsimp only [Atil, Btil]
    have hrpow := (Real.rpow_le_rpow (norm_nonneg _) hnorm hq0.le).trans_eq
      (Real.mul_rpow (mul_nonneg hκ0 hρ) (by positivity))
    have hsplit := add_rpow_le_two_rpow_mul hA_nn (mul_nonneg hB_nn hgn_nn) hq1.le
    rw [Real.mul_rpow hB_nn hgn_nn] at hsplit
    exact (hrpow.trans (mul_le_mul_of_nonneg_left hsplit
      (Real.rpow_nonneg (mul_nonneg hκ0 hρ) q))).trans_eq (by dsimp [c0]; ring)
  have hT2_sm : StronglyMeasurable T2 :=
    (((((continuous_hess_two hf.contDiff).comp continuous_fst).clm_apply
      continuous_snd).comp_stronglyMeasurable
      (((traj.x_adapted (t + 1)).mono (ℱ.le (t + 1))).prodMk
        ((traj.d_adapted t).mono (ℱ.le t)))).const_smul (η t)).sub
      (((continuous_grad_two hf.contDiff).comp_stronglyMeasurable
        ((traj.x_adapted (t + 1)).mono (ℱ.le (t + 1)))).sub
        ((continuous_grad_two hf.contDiff).comp_stronglyMeasurable
          ((traj.x_adapted t).mono (ℱ.le t))))
  have hT2q_int : Integrable (fun ω ↦ ‖T2 ω‖ ^ q) P := by
    refine ((hA_P.add hBG_P).const_mul c0).mono'
      ((Real.continuous_rpow_const hq0.le).comp_stronglyMeasurable hT2_sm.norm).aestronglyMeasurable
      ?_
    filter_upwards [hae_rpow] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]; exact hω
  refine ⟨hT2q_int, integrable_of_norm_rpow_ge hq1.le hT2_sm.aestronglyMeasurable hT2q_int, ?_⟩
  have hmono := MeasureTheory.condExp_mono hT2q_int (integrable_const_mul_add c0 hA_P hBG_P)
    hae_rpow (m := ℱ t)
  have hsmul := condExp_const_mul_ae (P := P) (m := ℱ t) c0 (fun ω ↦ Atil (traj.s t ω) ^ q +
    dualNorm N (gradient f (traj.x t ω)) ^ q * Btil (traj.s t ω) ^ q)
  have hadd := condExp_add_ae (P := P) (m := ℱ t) hA_P hBG_P
  have hCA_nn := steinTildeCA_nonneg (by linarith : -1 / 2 < q) hu_nn hqu_lt hMws_nn
  have hCB_nn := steinTildeCB_nonneg (by linarith : -1 < q) hqu_lt
  filter_upwards [hmono, hsmul, hadd, hA_ce, hBG_ce] with ω hm hsm ha hAce hBce
  rw [hsm, ha, hAce, hBce] at hm
  have hgnq_nn : 0 ≤ dualNorm N (gradient f (traj.x t ω)) ^ q :=
    Real.rpow_nonneg (dualNorm_nonneg (hN.bddAbove _)) q
  have hsum_le := add_le_add hA_mom (mul_le_mul_of_nonneg_left hB_mom hgnq_nn)
  refine hm.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_)
  rw [pathSigma_rpow hκ0 hρ hf.L0_nonneg hq0 hCA_nn,
    pathAlpha_rpow hκ0 hρ hf.L1_nonneg hq0 hCB_nn]
  dsimp only [c0]; ring

/-- **Unconstrained Path-Residual Moment Bound (`eq:app:T2-final` / `eq:app:path-consts`)**. -/
theorem ransome_path_residual_moment_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ ρ β q : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) (t : ℕ)
    (hq1 : 1 < q) (hη : 0 < η t) (hqu : q * (L₁ * ρ * η t) ≤ 1 / 2)
    (hgrad_q_int : Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω)) ^ q) P) :
    let u := L₁ * ρ * η t
    let Mws := ∫ s, (1 + s / η t) ^ q ∂(ProbabilityTheory.expMeasure (1 / η t))
    let T2 : Ω → E := ransomePathResidual traj f t
    Integrable (fun ω ↦ ‖T2 ω‖ ^ q) P ∧ Integrable T2 P ∧
      P[fun ω ↦ ‖T2 ω‖ ^ q | ℱ t] ≤ᵐ[P] fun ω ↦
        η t ^ q * (pathSigma κ ρ L₀ q u Mws ^ q +
          pathAlpha κ ρ L₁ q u ^ q * dualNorm N (gradient f (traj.x t ω)) ^ q) :=
  ransome_path_residual_moment_le_of_bound hN_zero hN traj hf t hq1 hη hqu le_rfl hgrad_q_int

/-- **Unconstrained Path-Residual Moment Bound with `Mws ≤ 5`**. -/
theorem ransome_path_residual_moment_le_five
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ ρ β q : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) (t : ℕ)
    (hq1 : 1 < q) (hq2 : q ≤ 2) (hη : 0 < η t) (hqu : q * (L₁ * ρ * η t) ≤ 1 / 2)
    (hgrad_q_int : Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω)) ^ q) P) :
    let u := L₁ * ρ * η t
    let T2 : Ω → E := ransomePathResidual traj f t
    Integrable (fun ω ↦ ‖T2 ω‖ ^ q) P ∧ Integrable T2 P ∧
      P[fun ω ↦ ‖T2 ω‖ ^ q | ℱ t] ≤ᵐ[P] fun ω ↦
        η t ^ q * (pathSigma κ ρ L₀ q u 5 ^ q +
          pathAlpha κ ρ L₁ q u ^ q * dualNorm N (gradient f (traj.x t ω)) ^ q) :=
  ransome_path_residual_moment_le_of_bound hN_zero hN traj hf t hq1 hη hqu
    ((expMeasure_one_add_div_rpow_eq hη).symm ▸ expMeasure_steinPlusStepMoment_le_five hη hq1 hq2)
    hgrad_q_int

/-- **Batched Oracle Residual Bound Conditioned on `ℋ_t` (for `lem:app:error`)**:
for a `RanSomeTrajectory` with `HasAffineHeavyTailedNoise`, bounds
`P[‖η_t (h̄_{t+1} - ∇²f(x_{t+1}) d_t)‖^q | ℋ_t]` anchored at `x_{t+1}`. -/
theorem ransome_batched_oracle_residual_condExp_post_le
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    {κ ρ β p q σg αg σh αh : ℝ} {B : ℕ} {η : ℕ → ℝ}
    (hN : HasNormCompatibility N κ)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ}
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (t : ℕ) (hη : 0 < η t)
    (hh_int : Integrable (fun ω ↦
      ‖traj.hBar (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ^ q) P) :
    Integrable (fun ω ↦ ‖η t • (traj.hBar (t + 1) ω -
        fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω))‖ ^ q) P ∧
      P[fun ω ↦ ‖η t • (traj.hBar (t + 1) ω -
          fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω))‖ ^ q |
          postStepFiltration ℱ traj.s t] ≤ᵐ[P] fun ω ↦
        (2 : ℝ) ^ (2 - q) / (B : ℝ) ^ (q - 1) * (η t ^ q * ρ ^ q) *
          (σh ^ q + αh ^ q * dualNorm N (gradient f (traj.x (t + 1) ω)) ^ q) := by
  have hq0 : 0 < q := zero_lt_one.trans hnoise.q_gt_one
  have hBpos : (0 : ℝ) < (B : ℝ) :=
    Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hnoise.batch_pos)
  have hT1_eq : (fun ω ↦ ‖η t • (traj.hBar (t + 1) ω -
        fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω))‖ ^ q) = fun ω ↦ η t ^ q *
      ‖traj.hBar (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ^ q := by
    ext ω; rw [norm_smul, Real.norm_of_nonneg hη.le, Real.mul_rpow hη.le (norm_nonneg _)]
  refine ⟨hT1_eq ▸ hh_int.const_mul (η t ^ q), ?_⟩
  have hsmul := condExp_const_mul_ae (P := P) (m := postStepFiltration ℱ traj.s t) (η t ^ q)
    (fun ω ↦ ‖traj.hBar (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ^ q)
  filter_upwards [hsmul, hnoise.hess_moment t] with ω hsm hω
  rw [hT1_eq, hsm]
  have hNd := Real.rpow_le_rpow (apply_nonneg N _) (traj.lmo_spec t ω).1 hq0.le
  have hgn_nn : 0 ≤ dualNorm N (gradient f (traj.x (t + 1) ω)) := dualNorm_nonneg (hN.bddAbove _)
  have h1 := hω.trans (mul_le_mul_of_nonneg_left hNd (mul_nonneg
    (div_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hBpos.le _))
    (add_nonneg (Real.rpow_nonneg hnoise.σh_nonneg q)
      (mul_nonneg (Real.rpow_nonneg hnoise.αh_nonneg q) (Real.rpow_nonneg hgn_nn q)))))
  exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hη.le q)).trans_eq (by ring)

/-- **Batched Oracle Residual Bound Conditioned on `ℱ t` (with Grönwall anchor at `x_t`)**. -/
theorem ransome_batched_oracle_residual_condExp_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ ρ β p q σg αg σh αh : ℝ} {B : ℕ} {η : ℕ → ℝ}
    (hN : HasNormCompatibility N κ)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg αg σh αh B
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (t : ℕ) (hη : 0 < η t) (hqu : q * (L₁ * ρ * η t) ≤ 1 / 2)
    (hh_int : Integrable (fun ω ↦
      ‖traj.hBar (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ^ q) P)
    (hgrad_q_int : Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω)) ^ q) P) :
    let u := L₁ * ρ * η t
    let T1 : Ω → E := fun ω ↦
      η t • (traj.hBar (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω))
    Integrable (fun ω ↦ ‖T1 ω‖ ^ q) P ∧
      P[fun ω ↦ ‖T1 ω‖ ^ q | ℱ t] ≤ᵐ[P] fun ω ↦
        ((2 : ℝ) ^ (2 - q) / (B : ℝ) ^ (q - 1)) * (η t ^ q * ρ ^ q) * (σh ^ q +
          ((2 : ℝ) ^ (q - 1) * αh ^ q / (1 - q * u)) * dualNorm N (gradient f (traj.x t ω)) ^ q +
          αh ^ q * L₀ ^ q * ρ ^ q * η t ^ q *
            ((2 : ℝ) ^ (q - 1) * Real.Gamma (q + 1) / (1 - q * u) ^ (q + 1))) :=
  have hBpos : (0 : ℝ) < (B : ℝ) :=
    Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hnoise.batch_pos)
  ransome_oracle_residual_condExp_le_aux hN_zero hN traj hf t hnoise.q_gt_one
    hnoise.σh_nonneg hnoise.αh_nonneg
    (div_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hBpos.le _))
    hη hqu hh_int (hnoise.hess_moment t) hgrad_q_int

/-- **Unconstrained Hessian-Noise Lemma (parametric `Mws`,
`eq:app:hess-noise`)**. -/
theorem ransome_hessian_noise_bound_pointwise_of_bound
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ ρ β q σh αh ηBar Mws : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) (t : ℕ)
    (hq1 : 1 < q) (hσh : 0 ≤ σh) (hαh : 0 ≤ αh)
    (hη : 0 < η t) (hη_bar : η t ≤ ηBar) (hqu : q * (L₁ * ρ * η t) ≤ 1 / 2)
    (hMws : ∫ s, (1 + s / η t) ^ q ∂(ProbabilityTheory.expMeasure (1 / η t)) ≤ Mws)
    {h : ℕ → Ω → E} (hh_meas : AEStronglyMeasurable (h (t + 1)) P)
    (hh_int : Integrable (fun ω ↦
      ‖h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ^ q) P)
    (hh_mom : P[fun ω ↦
        ‖h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ^ q |
        postStepFiltration ℱ traj.s t] ≤ᵐ[P] fun ω ↦
      (σh ^ q + αh ^ q * dualNorm N (gradient f (traj.x (t + 1) ω)) ^ q) * N (traj.d t ω) ^ q)
    (hgrad_q_int : Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω)) ^ q) P) :
    let u := L₁ * ρ * η t
    Integrable (fun ω ↦ ‖η t • h (t + 1) ω -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))‖ ^ q) P ∧
      P[fun ω ↦ ‖η t • h (t + 1) ω -
          (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))‖ ^ q | ℱ t] ≤ᵐ[P] fun ω ↦
        steinCDeltaRpow q 1 Mws * η t ^ q *
          (hessNoiseSigmaRpow ρ σh κ L₀ αh ηBar q u Mws +
            hessNoiseAlphaRpow ρ αh κ L₁ q u * dualNorm N (gradient f (traj.x t ω)) ^ q) := by
  intro u
  have _ : Nonempty Ω := nonempty_of_isProbabilityMeasure_hn P
  have hρ : 0 ≤ ρ := (apply_nonneg N _).trans (traj.lmo_spec t (Classical.arbitrary Ω)).1
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.one_le
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hqu_lt : q * u < 1 := lt_of_le_of_lt hqu (by norm_num)
  have hu_nn : 0 ≤ u := mul_nonneg (mul_nonneg hf.L1_nonneg hρ) hη.le
  have hMws_nn : 0 ≤ Mws := (expMeasure_one_add_div_rpow_nonneg hη).trans hMws
  have hh_mom' : P[fun ω ↦
      ‖h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ^ q |
      postStepFiltration ℱ traj.s t] ≤ᵐ[P] fun ω ↦
    1 * (σh ^ q + αh ^ q * dualNorm N (gradient f (traj.x (t + 1) ω)) ^ q) *
      N (traj.d t ω) ^ q := by simpa only [one_mul] using hh_mom
  obtain ⟨hT1_int, hT1_ce⟩ := ransome_oracle_residual_condExp_le_aux hN_zero hN traj hf t hq1
    hσh hαh zero_le_one hη hqu hh_int hh_mom' hgrad_q_int
  obtain ⟨hT2_int, _, hT2_ce⟩ := ransome_path_residual_moment_le_of_bound hN_zero hN traj hf t
    hq1 hη hqu hMws hgrad_q_int
  let T1 : Ω → E := fun ω ↦
    η t • (h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω))
  let T2 : Ω → E := ransomePathResidual traj f t
  let Psi : Ω → E := fun ω ↦
    η t • h (t + 1) ω - (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))
  have hPsi_split : ∀ ω, Psi ω = T1 ω + T2 ω := fun ω ↦ by
    dsimp only [Psi, T1, T2, ransomePathResidual]; rw [smul_sub, sub_add_sub_cancel]
  have hPsi_aesm : AEStronglyMeasurable Psi P :=
    (hh_meas.const_smul (η t)).sub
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
  have hCA_nn := steinTildeCA_nonneg (by linarith : -1 / 2 < q) hu_nn hqu_lt hMws_nn
  have hCB_nn := steinTildeCB_nonneg (by linarith : -1 < q) hqu_lt
  have h2le : (2 : ℝ) ^ (q - 1) ≤ (2 : ℝ) ^ (2 * (q - 1)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hcDelta_ge : (2 : ℝ) ^ (2 * (q - 1)) ≤ steinCDeltaRpow q 1 Mws := by
    rw [steinCDeltaRpow_def]; exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  have hcDelta_ge1 : (2 : ℝ) ^ (q - 1) ≤ steinCDeltaRpow q 1 Mws := h2le.trans hcDelta_ge
  have h2id : (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ (2 * (q - 1)) := by
    rw [← Real.rpow_add zero_lt_two]; congr 1; ring
  have h1m_pos : 0 < 1 - q * u := sub_pos.2 hqu_lt
  have hgam_pos : 0 < Real.Gamma (q + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hηq_le : η t ^ q ≤ ηBar ^ q := Real.rpow_le_rpow hη.le hη_bar hq0.le
  have hηBar_nn : 0 ≤ ηBar := hη.le.trans hη_bar
  filter_upwards [hmono, hsmul, hadd, hT1_ce, hT2_ce] with ω hm hsm ha hce1 hce2
  rw [hsm, ha] at hm
  have hgnq_nn : 0 ≤ dualNorm N (gradient f (traj.x t ω)) ^ q :=
    Real.rpow_nonneg (dualNorm_nonneg (hN.bddAbove _)) q
  have hη_term : αh ^ q * L₀ ^ q * ρ ^ q * η t ^ q *
        ((2 : ℝ) ^ (q - 1) * Real.Gamma (q + 1) / (1 - q * u) ^ (q + 1)) ≤
      αh ^ q * L₀ ^ q * ρ ^ q * ηBar ^ q *
        ((2 : ℝ) ^ (q - 1) * Real.Gamma (q + 1) / (1 - q * u) ^ (q + 1)) := by
    have := hf.L0_nonneg; gcongr
  have hT1_bd : (2 : ℝ) ^ (q - 1) * P[fun ω' ↦ ‖T1 ω'‖ ^ q | ℱ t] ω ≤
      steinCDeltaRpow q 1 Mws * η t ^ q * (ρ ^ q * (σh ^ q +
        αh ^ q * L₀ ^ q * ρ ^ q * ηBar ^ q *
          ((2 : ℝ) ^ (q - 1) * Real.Gamma (q + 1) / (1 - q * u) ^ (q + 1)) +
        ((2 : ℝ) ^ (q - 1) * αh ^ q / (1 - q * u)) *
          dualNorm N (gradient f (traj.x t ω)) ^ q)) := by
    have hce1' : P[fun ω' ↦ ‖T1 ω'‖ ^ q | ℱ t] ω ≤ η t ^ q * (ρ ^ q * (σh ^ q +
        αh ^ q * L₀ ^ q * ρ ^ q * ηBar ^ q *
          ((2 : ℝ) ^ (q - 1) * Real.Gamma (q + 1) / (1 - q * u) ^ (q + 1)) +
        ((2 : ℝ) ^ (q - 1) * αh ^ q / (1 - q * u)) *
          dualNorm N (gradient f (traj.x t ω)) ^ q)) := by
      refine hce1.trans ?_; rw [one_mul]
      have h1 : σh ^ q + (2 : ℝ) ^ (q - 1) * αh ^ q / (1 - q * u) *
            dualNorm N (gradient f (traj.x t ω)) ^ q +
          αh ^ q * L₀ ^ q * ρ ^ q * η t ^ q *
            ((2 : ℝ) ^ (q - 1) * Real.Gamma (q + 1) / (1 - q * u) ^ (q + 1)) ≤
          σh ^ q + αh ^ q * L₀ ^ q * ρ ^ q * ηBar ^ q *
            ((2 : ℝ) ^ (q - 1) * Real.Gamma (q + 1) / (1 - q * u) ^ (q + 1)) +
            ((2 : ℝ) ^ (q - 1) * αh ^ q / (1 - q * u)) *
              dualNorm N (gradient f (traj.x t ω)) ^ q := by
        dsimp only [u] at hη_term ⊢; linarith
      exact (mul_le_mul_of_nonneg_left h1
        (mul_nonneg (Real.rpow_nonneg hη.le q) (Real.rpow_nonneg hρ q))).trans_eq (by ring)
    have hT1_nn : 0 ≤ η t ^ q * (ρ ^ q * (σh ^ q +
        αh ^ q * L₀ ^ q * ρ ^ q * ηBar ^ q *
          ((2 : ℝ) ^ (q - 1) * Real.Gamma (q + 1) / (1 - q * u) ^ (q + 1)) +
        ((2 : ℝ) ^ (q - 1) * αh ^ q / (1 - q * u)) *
          dualNorm N (gradient f (traj.x t ω)) ^ q)) := by
      have := hf.L0_nonneg; positivity
    exact ((mul_le_mul_of_nonneg_left hce1' (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcDelta_ge1 hT1_nn)).trans_eq (by ring)
  have hT2_bd : (2 : ℝ) ^ (q - 1) * P[fun ω' ↦ ‖T2 ω'‖ ^ q | ℱ t] ω ≤
      steinCDeltaRpow q 1 Mws * η t ^ q * (ρ ^ q * (κ ^ q * L₀ ^ q * steinTildeCA q u Mws +
        κ ^ q * L₁ ^ q * steinTildeCB q u * dualNorm N (gradient f (traj.x t ω)) ^ q)) := by
    have hrew : (2 : ℝ) ^ (q - 1) * (η t ^ q * (pathSigma κ ρ L₀ q u Mws ^ q +
          pathAlpha κ ρ L₁ q u ^ q * dualNorm N (gradient f (traj.x t ω)) ^ q)) =
        (2 : ℝ) ^ (2 * (q - 1)) * (η t ^ q * (ρ ^ q * (κ ^ q * L₀ ^ q * steinTildeCA q u Mws +
          κ ^ q * L₁ ^ q * steinTildeCB q u * dualNorm N (gradient f (traj.x t ω)) ^ q))) := by
      rw [pathSigma_rpow hκ0 hρ hf.L0_nonneg hq0 hCA_nn,
        pathAlpha_rpow hκ0 hρ hf.L1_nonneg hq0 hCB_nn, Real.mul_rpow hκ0 hρ]
      calc
        _ = ((2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (q - 1)) * (η t ^ q * (ρ ^ q *
            (κ ^ q * L₀ ^ q * steinTildeCA q u Mws +
              κ ^ q * L₁ ^ q * steinTildeCB q u * dualNorm N (gradient f (traj.x t ω)) ^ q))) := by
          ring
        _ = _ := by rw [h2id]
    have hnonneg : 0 ≤ η t ^ q * (ρ ^ q * (κ ^ q * L₀ ^ q * steinTildeCA q u Mws +
        κ ^ q * L₁ ^ q * steinTildeCB q u * dualNorm N (gradient f (traj.x t ω)) ^ q)) := by
      have := hf.L0_nonneg; have := hf.L1_nonneg; positivity
    exact (((mul_le_mul_of_nonneg_left hce2 (by positivity)).trans_eq hrew).trans
      (mul_le_mul_of_nonneg_right hcDelta_ge hnonneg)).trans_eq (by ring)
  refine hm.trans ?_
  rw [mul_add]
  refine (add_le_add hT1_bd hT2_bd).trans_eq ?_
  rw [hessNoiseSigmaRpow_def, hessNoiseAlphaRpow_def]; ring

/-- **Unconstrained Hessian-Noise Lemma (`\label{lem:app:hess-noise}`, `eq:app:hess-noise`)**. -/
theorem ransome_hessian_noise_bound_pointwise
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E} (hN_zero : ∀ z : E, N z = 0 → z = 0)
    {κ L₀ L₁ ρ β q σh αh ηBar : ℝ} {η : ℕ → ℝ} (hN : HasNormCompatibility N κ)
    (traj : RanSomeTrajectory P ℱ N ρ η β) {f : E → ℝ}
    (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) (t : ℕ)
    (hq1 : 1 < q) (hσh : 0 ≤ σh) (hαh : 0 ≤ αh)
    (hη : 0 < η t) (hη_bar : η t ≤ ηBar) (hqu : q * (L₁ * ρ * η t) ≤ 1 / 2)
    {h : ℕ → Ω → E} (hh_meas : AEStronglyMeasurable (h (t + 1)) P)
    (hh_int : Integrable (fun ω ↦
      ‖h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ^ q) P)
    (hh_mom : P[fun ω ↦
        ‖h (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ^ q |
        postStepFiltration ℱ traj.s t] ≤ᵐ[P] fun ω ↦
      (σh ^ q + αh ^ q * dualNorm N (gradient f (traj.x (t + 1) ω)) ^ q) * N (traj.d t ω) ^ q)
    (hgrad_q_int : Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω)) ^ q) P) :
    let u := L₁ * ρ * η t
    let Mws := ∫ s, (1 + s / η t) ^ q ∂(ProbabilityTheory.expMeasure (1 / η t))
    Integrable (fun ω ↦ ‖η t • h (t + 1) ω -
        (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))‖ ^ q) P ∧
      P[fun ω ↦ ‖η t • h (t + 1) ω -
          (gradient f (traj.x (t + 1) ω) - gradient f (traj.x t ω))‖ ^ q | ℱ t] ≤ᵐ[P] fun ω ↦
        steinCDeltaRpow q 1 Mws * η t ^ q *
          (hessNoiseSigmaRpow ρ σh κ L₀ αh ηBar q u Mws +
            hessNoiseAlphaRpow ρ αh κ L₁ q u * dualNorm N (gradient f (traj.x t ω)) ^ q) :=
  ransome_hessian_noise_bound_pointwise_of_bound hN_zero hN traj hf t hq1 hσh hαh
    hη hη_bar hqu le_rfl hh_meas hh_int hh_mom hgrad_q_int

end Papers.arxiv_2602_06824
