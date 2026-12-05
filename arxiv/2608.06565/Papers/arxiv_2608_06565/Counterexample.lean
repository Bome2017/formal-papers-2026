module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "Smoothness of the
   survival probability in models with a random environment: the annuity and mixed cases",
   arXiv:2608.06565, https://arxiv.org/abs/2608.06565. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06565.Representation
public import Papers.arxiv_2608_06565.NonTriviality

import PaperLib.Probability.BrownianMotion.EuclideanStayBall
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Section 6 Mixed-Case Counterexample, Positivity of `Φ(0+)`, and Zero-Drift Analysis

Formalizes Section 6 (`prop:counterexample`, `eq:jump`, and the zero-drift remark) under standard
Lean axioms: `timeOneMarkov_lower`, `nontrivial_survivalProb_iff`,
`survivalProb_pos_of_nontrivial_of_nonneg_drift`, `survZeroLimit_pos_of_pos_drift`, `eq_jump`,
`prop_counterexample`, `survZeroLimit_eq_integral_Ioi_of_zero_drift`,
`survZeroLimit_pos_iff_jumpDist_Ioi_pos_of_zero_drift`, and concrete two-point/negative-atom
witnesses (`twoPointJumpDist`, `exists_posDrift_twoPoint_nonC2_counterexample`,
`exists_zeroDrift_twoPoint_nonC2_counterexample`, `exists_zeroDrift_negAtom_smooth_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_06565

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### 1. Time-One Markov Lower Bound and Positivity of `Φ` and `Φ(0+)` -/

section

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private lemma comap_continuousPath_le {W : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (W · ω)) :
    MeasurableSpace.comap (continuousPath hcont) (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) ≤
      MeasurableSpace.comap (fun ω t ↦ W t ω) MeasurableSpace.pi := by
  let mW : MeasurableSpace Ω :=
    (MeasurableSpace.pi : MeasurableSpace (ℝ≥0 → ℝ)).comap (fun ω t ↦ W t ω)
  exact (@measurable_iff_comap_le Ω C(ℝ≥0, ℝ) mW inferInstance (continuousPath hcont)).mp <|
    @measurable_continuousPath Ω mW W (fun t ↦ (measurable_pi_apply t).comp
      (@comap_measurable Ω (ℝ≥0 → ℝ) MeasurableSpace.pi (fun ω t ↦ W t ω))) hcont

private lemma measurePreserving_firstEvent_prod_continuousPath (m : RandomEnvModel E Ω) (i : E) :
    MeasurePreserving (fun ω ↦ (m.firstEventTime i ω, continuousPath m.W_cont ω)) m.P
      ((expMeasure (totalEventRate m.env i)).prod canonicalWienerMeasure) := by
  have : IsProbabilityMeasure m.P := m.isProb
  have hm_W :=
    measurable_continuousPath (fun t ↦ (m.hW.adapted t).mono (m.ℱ.le t) le_rfl) m.W_cont
  have hm_T := m.measurable_firstEventTime i
  have hind : IndepFun (m.firstEventTime i) (continuousPath m.W_cont) m.P :=
    indep_of_indep_of_le (m.indepFun_W_firstEventTime i).symm le_rfl
      (comap_continuousPath_le m.W_cont)
  refine ⟨hm_T.prodMk hm_W, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hm_T.aemeasurable hm_W.aemeasurable).mp hind,
    (m.hasLaw_firstEventTime i).map_eq, map_continuousPath_eq_canonicalWienerMeasure m]

private lemma measurable_affineDiffusionPath_u_t_path (a c σ : ℝ) :
    Measurable (fun q : ℝ × ℝ × C(ℝ≥0, ℝ) ↦
      affineDiffusionPath a c σ q.1 (fun r ↦ q.2.2 r) q.2.1.toNNReal) := by
  have htoNN : Continuous fun x : ℝ ↦ (x.toNNReal : ℝ) :=
    NNReal.continuous_coe.comp continuous_real_toNNReal
  have hev : Measurable (Function.uncurry fun (q : ℝ × ℝ × C(ℝ≥0, ℝ)) (s : ℝ) ↦
      q.2.2 s.toNNReal) := (continuous_eval.comp ((continuous_snd.comp (continuous_snd.comp
    continuous_fst)).prodMk (continuous_real_toNNReal.comp continuous_snd))).measurable
  have ht : Measurable fun q : ℝ × ℝ × C(ℝ≥0, ℝ) ↦ (q.2.1.toNNReal : ℝ) :=
    htoNN.measurable.comp (measurable_fst.comp measurable_snd)
  have hwt : Measurable fun q : ℝ × ℝ × C(ℝ≥0, ℝ) ↦ q.2.2 q.2.1.toNNReal :=
    (continuous_eval.comp ((continuous_snd.comp continuous_snd).prodMk
      (continuous_real_toNNReal.comp (continuous_fst.comp continuous_snd)))).measurable
  have hH : Measurable (Function.uncurry fun (q : ℝ × ℝ × C(ℝ≥0, ℝ)) (s : ℝ) ↦
      (affineExpFactorPath a σ (fun r ↦ q.2.2 r) s.toNNReal)⁻¹) := by
    simp only [affineExpFactorPath_apply]
    exact (Real.continuous_exp.measurable.comp ((measurable_const.mul
      (htoNN.measurable.comp measurable_snd)).add (measurable_const.mul hev))).inv
  have hexp : Measurable fun q : ℝ × ℝ × C(ℝ≥0, ℝ) ↦
      affineExpFactorPath a σ (fun r ↦ q.2.2 r) q.2.1.toNNReal := by
    simp only [affineExpFactorPath_apply]
    exact Real.continuous_exp.measurable.comp ((measurable_const.mul ht).add
      (measurable_const.mul hwt))
  simp_rw [affineDiffusionPath_apply]
  exact hexp.mul (measurable_fst.add (measurable_const.mul
    (measurable_intervalIntegral_zero ht (fun _ ↦ NNReal.coe_nonneg _) hH)))

private lemma measurable_affineDiffusionPath_eval (a c σ u : ℝ) :
    Measurable (fun p : ℝ × C(ℝ≥0, ℝ) ↦
      affineDiffusionPath a c σ u (fun r ↦ p.2 r) p.1.toNNReal) :=
  (measurable_affineDiffusionPath_u_t_path a c σ).comp (measurable_const.prodMk measurable_id)

private lemma measurable_affineDiffusionPath_at (a c σ u : ℝ) (t : ℝ≥0) :
    Measurable (fun γ : C(ℝ≥0, ℝ) ↦ affineDiffusionPath a c σ u (fun r ↦ γ r) t) :=
  (show (fun γ : C(ℝ≥0, ℝ) ↦ affineDiffusionPath a c σ u (fun r ↦ γ r) t) =
      (fun p : ℝ × C(ℝ≥0, ℝ) ↦ affineDiffusionPath a c σ u (fun r ↦ p.2 r) p.1.toNNReal) ∘
        fun γ ↦ ((t : ℝ), γ) by ext γ; simp only [Function.comp_apply, Real.toNNReal_coe]) ▸
    (measurable_affineDiffusionPath_eval a c σ u).comp (measurable_const.prodMk measurable_id)

private lemma abs_integral_coupling_le (m : RandomEnvModel E Ω) (i : E)
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (g : α → ℝ) :
    |∫ x, couplingOperator m.env m.survivalProb i (g x) ∂ν| ≤ totalEventRate m.env i :=
  abs_integral_le_integral_abs.trans <| (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const _)
    (Eventually.of_forall fun _ ↦ abs_couplingOperator_survivalProb_le m i _)).trans_eq (by simp)

private lemma survivalProb_eq_integral_prod_of_nonneg_drift (m : RandomEnvModel E Ω) (i : E)
    (hc : 0 ≤ m.env.c i) {v : ℝ} (hv : 0 < v) :
    m.survivalProb i v = (totalEventRate m.env i)⁻¹ * ∫ p : ℝ × C(ℝ≥0, ℝ),
      couplingOperator m.env m.survivalProb i (affineDiffusionPath (m.env.a i) (m.env.c i)
        (m.env.sigma i) v (fun r ↦ p.2 r) p.1.toNNReal)
      ∂((expMeasure (totalEventRate m.env i)).prod canonicalWienerMeasure) := by
  have : IsProbabilityMeasure m.P := m.isProb
  have : IsProbabilityMeasure (expMeasure (totalEventRate m.env i)) :=
    isProbabilityMeasure_expMeasure (totalEventRate_pos m.env i)
  have hmp := measurePreserving_firstEvent_prod_continuousPath m i
  have hm_f : Measurable (fun p : ℝ × C(ℝ≥0, ℝ) ↦ couplingOperator m.env m.survivalProb i
      (affineDiffusionPath (m.env.a i) (m.env.c i) (m.env.sigma i) v
        (fun r ↦ p.2 r) p.1.toNNReal)) := (measurable_couplingOperator m i).comp
    (measurable_affineDiffusionPath_eval (m.env.a i) (m.env.c i) (m.env.sigma i) v)
  have h_ae : ∀ ω, {ω' | ↑(m.firstEventTime_nn i ω') <
      affineKillingTime (m.env.a i) (m.env.c i) (m.env.sigma i) v m.W ω'}.indicator
        (fun ω' ↦ couplingOperator m.env m.survivalProb i (affineDiffusionPath (m.env.a i)
          (m.env.c i) (m.env.sigma i) v (fun r ↦ m.W r ω') (m.firstEventTime_nn i ω'))) ω =
      couplingOperator m.env m.survivalProb i (affineDiffusionPath (m.env.a i) (m.env.c i)
        (m.env.sigma i) v (fun r ↦ continuousPath m.W_cont ω r)
        (m.firstEventTime i ω).toNNReal) := fun ω ↦ by
    have hkill : affineKillingTime (m.env.a i) (m.env.c i) (m.env.sigma i) v m.W ω = ⊤ :=
      affineKillingTime_eq_top_of_nonneg hc (m.env.sigma i) hv m.W ω
    rw [Set.indicator_of_mem (by simp only [mem_ofPred_eq, hkill, WithTop.coe_lt_top])]
    simp only [RandomEnvModel.firstEventTime_apply, RandomEnvModel.firstEventTime_nn_apply,
      continuousPath_apply]
  rw [survivalProb_eq_integral_firstEvent m i hv, integral_congr_ae (Eventually.of_forall h_ae),
    ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hm_f.aestronglyMeasurable)]

private lemma affineDiffusionPath_gluePath_one (a c σ u : ℝ) (w₁ : C(ℝ≥0, ℝ))
    {w₂ : C(ℝ≥0, ℝ)} (hw₂ : w₂ 0 = 0) (s : ℝ≥0) :
    affineDiffusionPath a c σ u (fun r ↦ gluePath 1 w₁ w₂ r) (1 + s) =
      affineDiffusionPath a c σ
        (affineDiffusionPath a c σ u (fun r ↦ w₁ r) 1) (fun r ↦ w₂ r) s := by
  have hshift : shiftW 1 (fun r ↦ gluePath 1 w₁ w₂ r) = fun r ↦ w₂ r := by
    ext r; have hev := DFunLike.congr_fun (pathShift_gluePath_of_eval_zero 1 w₁ hw₂) r
    simp only [pathShift_apply, ContinuousMap.add_apply, ContinuousMap.coe_const,
      Function.const_apply] at hev
    rw [shiftW_apply, add_comm 1 r, hev, gluePath_apply_of_le le_rfl w₁ w₂]; ring
  have hstop : affineDiffusionPath a c σ u (fun r ↦ gluePath 1 w₁ w₂ r) 1 =
      affineDiffusionPath a c σ u (fun r ↦ w₁ r) 1 := by
    rw [← affineDiffusionPath_pathStop_eq a c σ u (gluePath 1 w₁ w₂) le_rfl, pathStop_gluePath,
      affineDiffusionPath_pathStop_eq a c σ u w₁ le_rfl]
  rw [affineDiffusionPath_add_shift a c σ u (gluePath 1 w₁ w₂).continuous 1 s, hstop, hshift]

/-- **Time-one Markov lower bound**: for any regime `i` with `0 ≤ c_i` and `u > 0`,
`exp (-λ̃_i) * ∫ Φ_i(Y_1^{i, u}(γ)) dW(γ) ≤ Φ_i(u)`. -/
theorem timeOneMarkov_lower (m : RandomEnvModel E Ω) (i : E)
    (hc : 0 ≤ m.env.c i) {u : ℝ} (hu : 0 < u) :
    Real.exp (-totalEventRate m.env i) * ∫ γ, m.survivalProb i
        (affineDiffusionPath (m.env.a i) (m.env.c i) (m.env.sigma i) u (fun r ↦ γ r) 1)
        ∂canonicalWienerMeasure ≤ m.survivalProb i u := by
  let r := totalEventRate m.env i; have hr : 0 < r := totalEventRate_pos m.env i
  let μ := expMeasure r; let W := canonicalWienerMeasure
  have : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure hr
  let a := m.env.a i; let c := m.env.c i; let σ := m.env.sigma i
  let F : ℝ × C(ℝ≥0, ℝ) → ℝ := fun p ↦ couplingOperator m.env m.survivalProb i
    (affineDiffusionPath a c σ u (fun s ↦ p.2 s) p.1.toNNReal)
  have hF_meas : Measurable F :=
    (measurable_couplingOperator m i).comp (measurable_affineDiffusionPath_eval a c σ u)
  have hF_int : Integrable F (μ.prod W) := Integrable.of_bound hF_meas.aestronglyMeasurable r
    (Eventually.of_forall fun _ ↦ abs_couplingOperator_survivalProb_le m i _)
  have hle_set : ∫ p in Ioi (1 : ℝ) ×ˢ (univ : Set C(ℝ≥0, ℝ)), F p ∂(μ.prod W) ≤
      ∫ p, F p ∂(μ.prod W) := setIntegral_le_integral hF_int
    (Eventually.of_forall fun _ ↦ (bounds_couplingOperator_survivalProb m i _).1)
  have hres : (μ.prod W).restrict (Ioi (1 : ℝ) ×ˢ (univ : Set C(ℝ≥0, ℝ))) =
      (μ.restrict (Ioi (1 : ℝ))).prod W := (Measure.restrict_prod_eq_prod_univ (Ioi (1 : ℝ))).symm
  let g : ℝ → ℝ := fun t ↦ ∫ γ, F (t, γ) ∂W
  have hprod_Ioi : ∫ p in Ioi (1 : ℝ) ×ˢ (univ : Set C(ℝ≥0, ℝ)), F p ∂(μ.prod W) =
      ∫ t in Ioi (1 : ℝ), g t ∂μ := hres ▸ integral_prod F (hres ▸ hF_int.integrableOn)
  have hμ_val : μ (Ioi (1 : ℝ)) = ENNReal.ofReal (Real.exp (-r)) := by
    rw [TauCeti.Probability.measure_Ioi_expMeasure hr 1,
      ite_eq_left_iff.mpr fun h ↦ absurd zero_le_one h, mul_one]
  have hμ_pos : μ (Ioi (1 : ℝ)) ≠ 0 := hμ_val ▸ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hcond_eq : ∫ t in Ioi (1 : ℝ), g t ∂μ = Real.exp (-r) * ∫ s, g (1 + s) ∂μ := by
    have hmap : (cond μ (Ioi (1 : ℝ))).map (fun t : ℝ ↦ t - 1) = μ :=
      TauCeti.Probability.map_sub_cond_expMeasure hr zero_le_one
    have hg_shift : Integrable (fun s : ℝ ↦ g (1 + s)) μ := Integrable.of_bound
      ((hF_meas.stronglyMeasurable.integral_prod_right' (ν := W)).measurable.comp
        (measurable_const.add measurable_id)).aestronglyMeasurable r
      (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _ ▸ abs_integral_coupling_le m i W _)
    have hshift : ∫ s, g (1 + s) ∂μ = ∫ t, g t ∂cond μ (Ioi (1 : ℝ)) := by
      conv_lhs => rw [← hmap]
      rw [integral_map (by fun_prop) (hmap.symm ▸ hg_shift.aestronglyMeasurable)]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only; congr 1; ring)
    have hres_cond : μ.restrict (Ioi (1 : ℝ)) = μ (Ioi (1 : ℝ)) • cond μ (Ioi (1 : ℝ)) := by
      simp only [ProbabilityTheory.cond, smul_smul,
        ENNReal.mul_inv_cancel hμ_pos (measure_ne_top μ _), one_smul]
    rw [hres_cond, integral_smul_measure, hμ_val, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      smul_eq_mul, hshift]
  let y : C(ℝ≥0, ℝ) → ℝ := fun w₁ ↦ affineDiffusionPath a c σ u (fun x ↦ w₁ x) 1
  have hy_pos : ∀ w₁, 0 < y w₁ := fun w₁ ↦ lt_of_lt_of_le
    (mul_pos hu (affineExpFactorPath_pos a σ (fun x ↦ w₁ x) 1))
    (affineDiffusionPath_ge_mul_affineExpFactorPath a hc σ u (fun x ↦ w₁ x) 1)
  let G : ℝ × C(ℝ≥0, ℝ) → ℝ := fun p ↦ ∫ w₂, couplingOperator m.env m.survivalProb i
    (affineDiffusionPath a c σ (y p.2) (fun x ↦ w₂ x) p.1.toNNReal) ∂W
  have hG_meas : Measurable (fun q : (ℝ × C(ℝ≥0, ℝ)) × C(ℝ≥0, ℝ) ↦
      couplingOperator m.env m.survivalProb i
        (affineDiffusionPath a c σ (y q.1.2) (fun x ↦ q.2 x) q.1.1.toNNReal)) :=
    (measurable_couplingOperator m i).comp ((measurable_affineDiffusionPath_u_t_path a c σ).comp
      (((measurable_affineDiffusionPath_at a c σ u 1).comp (measurable_snd.comp
        measurable_fst)).prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hG_int : Integrable G (μ.prod W) := Integrable.of_bound
    (hG_meas.stronglyMeasurable.integral_prod_right' (ν := W)).aestronglyMeasurable r
    (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _ ▸ abs_integral_coupling_le m i W _)
  have hg_glue : ∀ᵐ s ∂μ, g (1 + s) = ∫ w₁, G (s, w₁) ∂W := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with s hs
    have hFm : Measurable (fun γ : C(ℝ≥0, ℝ) ↦ F (1 + s, γ)) :=
      hF_meas.comp (measurable_const.prodMk measurable_id)
    have hFi : Integrable (fun γ : C(ℝ≥0, ℝ) ↦ F (1 + s, γ)) W := Integrable.of_bound
      hFm.aestronglyMeasurable r
      (Eventually.of_forall fun _ ↦ abs_couplingOperator_survivalProb_le m i _)
    dsimp only [g, G]; rw [integral_canonicalWienerMeasure_gluePath 1 hFm hFi]
    refine integral_congr_ae (Eventually.of_forall fun w₁ ↦ integral_congr_ae
      (isPreBrownianReal_eval_canonicalWienerMeasure.eval_zero_ae_eq_zero.mono fun w₂ hw₂ ↦ ?_))
    dsimp only [F]; rw [Real.toNNReal_add zero_le_one hs.le, Real.toNNReal_one,
      affineDiffusionPath_gluePath_one a c σ u w₁ hw₂ s.toNNReal]
  have hs_swap : ∫ s, g (1 + s) ∂μ = ∫ w₁, (∫ s, G (s, w₁) ∂μ) ∂W := by
    rw [integral_congr_ae hg_glue]; exact integral_integral_swap hG_int
  have hw₁_surv : ∀ w₁, ∫ s, G (s, w₁) ∂μ = r * m.survivalProb i (y w₁) := fun w₁ ↦ by
    have hG_eq : ∫ s, G (s, w₁) ∂μ = ∫ p : ℝ × C(ℝ≥0, ℝ), couplingOperator m.env m.survivalProb i
        (affineDiffusionPath a c σ (y w₁) (fun x ↦ p.2 x) p.1.toNNReal) ∂(μ.prod W) :=
      (integral_prod _ (Integrable.of_bound ((measurable_couplingOperator m i).comp
        (measurable_affineDiffusionPath_eval a c σ (y w₁))).aestronglyMeasurable r
        (Eventually.of_forall fun _ ↦ abs_couplingOperator_survivalProb_le m i _))).symm
    rw [hG_eq, survivalProb_eq_integral_prod_of_nonneg_drift m i hc (hy_pos w₁)]
    dsimp only [r, μ, W, a, c, σ]
    rw [← mul_assoc, mul_inv_cancel₀ (totalEventRate_pos m.env i).ne', one_mul]
  calc Real.exp (-r) * ∫ γ, m.survivalProb i (y γ) ∂W
      = r⁻¹ * (Real.exp (-r) * ∫ γ, r * m.survivalProb i (y γ) ∂W) := by
        rw [integral_const_mul]; field_simp [hr.ne']
    _ = r⁻¹ * (Real.exp (-r) * ∫ s, g (1 + s) ∂μ) := by simp_rw [← hw₁_surv, ← hs_swap]
    _ = r⁻¹ * ∫ p in Ioi (1 : ℝ) ×ˢ (univ : Set C(ℝ≥0, ℝ)), F p ∂(μ.prod W) := by
        rw [hprod_Ioi, hcond_eq]
    _ ≤ r⁻¹ * ∫ p, F p ∂(μ.prod W) := mul_le_mul_of_nonneg_left hle_set (inv_nonneg.mpr hr.le)
    _ = m.survivalProb i u := (survivalProb_eq_integral_prod_of_nonneg_drift m i hc hu).symm

private lemma exp_mul_prob_survivalProb_le (m : RandomEnvModel E Ω) (i : E)
    (hc : 0 ≤ m.env.c i) {u v : ℝ} (hu : 0 < u) {S : Set C(ℝ≥0, ℝ)} (hS : MeasurableSet S)
    (hpt : ∀ᵐ γ ∂canonicalWienerMeasure, γ ∈ S →
      v ≤ affineDiffusionPath (m.env.a i) (m.env.c i) (m.env.sigma i) u (fun r ↦ γ r) 1) :
    Real.exp (-totalEventRate m.env i) * (m.survivalProb i v * canonicalWienerMeasure.real S) ≤
      m.survivalProb i u := by
  have hint : Integrable (fun γ : C(ℝ≥0, ℝ) ↦ m.survivalProb i (affineDiffusionPath (m.env.a i)
      (m.env.c i) (m.env.sigma i) u (fun r ↦ γ r) 1)) canonicalWienerMeasure :=
    Integrable.of_bound ((m.measurable_survivalProb i).comp (measurable_affineDiffusionPath_at
      _ _ _ u 1)).aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦
        (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (m.bounds_survivalProb i _).1).trans_le
          (m.bounds_survivalProb i _).2))
  refine (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans (timeOneMarkov_lower m i hc hu)
  rw [show m.survivalProb i v * canonicalWienerMeasure.real S =
      ∫ γ, S.indicator (fun _ ↦ m.survivalProb i v) γ ∂canonicalWienerMeasure by
    rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm, measureReal_def]]
  refine integral_mono_ae ((integrable_const _).indicator hS) hint (hpt.mono fun γ hγ ↦ ?_)
  by_cases hmem : γ ∈ S
  · rw [Set.indicator_of_mem hmem]; exact m.monotone_survivalProb i (hγ hmem)
  · rw [Set.indicator_of_notMem hmem]; exact (m.bounds_survivalProb i _).1

/-- Non-triviality equivalence `∃ u₁, Φ_i(u₁) ≠ 0 ↔ ∃ u₁ > 0, Φ_i(u₁) > 0`. -/
theorem nontrivial_survivalProb_iff (m : RandomEnvModel E Ω) (i : E) :
    (∃ u₁ : ℝ, m.survivalProb i u₁ ≠ 0) ↔ ∃ u₁ > 0, 0 < m.survivalProb i u₁ := by
  refine ⟨fun ⟨u₁, hne⟩ ↦ ?_, fun ⟨u₁, _, hpos⟩ ↦ ⟨u₁, hpos.ne'⟩⟩
  have hu₁ : 0 < u₁ := by
    by_contra hle; push Not at hle; exact hne (m.survivalProb_eq_zero_of_nonpos i hle)
  exact ⟨u₁, hu₁, lt_of_le_of_ne (m.bounds_survivalProb i u₁).1 hne.symm⟩

/-- **Strict positivity on `(0, ∞)`**: if `0 ≤ c_i` and `∃ u₁ > 0, 0 < Φ_i(u₁)`, then
`0 < Φ_i(u)` for every `u > 0`. -/
theorem survivalProb_pos_of_nontrivial_of_nonneg_drift (m : RandomEnvModel E Ω) (i : E)
    (hc : 0 ≤ m.env.c i) (hnt : ∃ u₁ > 0, 0 < m.survivalProb i u₁) :
    ∀ u > 0, 0 < m.survivalProb i u := by
  rcases hnt with ⟨u₁, hu₁, hΦ₁⟩; intro u hu
  let a := m.env.a i; let σ := m.env.sigma i; have hσ : 0 < σ := m.env.sigma_pos i
  let M : ℝ := (Real.log (u₁ / u) - (a - σ ^ 2 / 2)) / σ
  let A : Set C(ℝ≥0, ℝ) := {γ | u₁ ≤ u * affineExpFactorPath a σ (fun r ↦ γ r) 1}
  have hA_eq : A = (fun γ : C(ℝ≥0, ℝ) ↦ γ 1) ⁻¹' Ici M := by
    ext γ; simp only [A, mem_ofPred_eq, mem_preimage, mem_Ici, affineExpFactorPath_apply,
      NNReal.coe_one, mul_one, mul_comm u _, ← div_le_iff₀ hu,
      ← Real.log_le_iff_le_exp (div_pos hu₁ hu)]
    exact ⟨fun h ↦ (div_le_iff₀ hσ).mpr (by linarith), fun h ↦ by linarith [(div_le_iff₀ hσ).mp h]⟩
  have hA_pos : 0 < canonicalWienerMeasure.real A := by
    have : IsProbabilityMeasure (gaussianReal 0 (1 : ℝ≥0)) := inferInstance
    rw [hA_eq, ← map_measureReal_apply (ContinuousMap.measurable_eval 1) measurableSet_Ici,
      (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw_eval 1).map_eq]
    have hpos : 0 < (gaussianReal 0 (1 : ℝ≥0)).real (Ici M) := by
      refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
      rw [gaussianReal_apply 0 one_ne_zero (Ici M)]; intro h0
      have hnull := ae_iff.mp (((lintegral_eq_zero_iff (measurable_gaussianPDF 0 1)).mp h0).mono
        fun x hx ↦ by simpa using hx)
      rw [show {x | gaussianPDF 0 (1 : ℝ≥0) x ≠ 0} = univ by
        ext x; simp [(gaussianPDF_pos 0 one_ne_zero x).ne'],
        Measure.restrict_apply_univ, Real.volume_Ici] at hnull
      exact ENNReal.top_ne_zero hnull
    simpa using hpos
  exact (mul_pos (Real.exp_pos _) (mul_pos hΦ₁ hA_pos)).trans_le
    (exp_mul_prob_survivalProb_le m i hc hu
      (hA_eq ▸ measurableSet_Ici.preimage (ContinuousMap.measurable_eval 1)) <|
      Eventually.of_forall fun γ hγ ↦ (show u₁ ≤ u * affineExpFactorPath a σ _ 1 from hγ).trans
        (affineDiffusionPath_ge_mul_affineExpFactorPath a hc σ u _ 1))

private lemma affineDiffusionPath_ge_of_stay_Icc {a c σ u : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (hu : 0 < u) {γ : C(ℝ≥0, ℝ)} (hγ : ∀ s : ℝ≥0, s ≤ 1 → |γ s| ≤ 1) :
    c * Real.exp (-|a - σ ^ 2 / 2| - 2 * σ) ≤ affineDiffusionPath a c σ u (fun r ↦ γ r) 1 := by
  let E := affineExpFactorPath a σ (fun r ↦ γ r)
  have hinv_cont : Continuous (fun s : ℝ ↦ (E s.toNNReal)⁻¹) :=
    ((continuous_affineExpFactorPath a σ γ.continuous).comp continuous_real_toNNReal).inv₀
      fun _ ↦ (affineExpFactorPath_pos _ _ _ _).ne'
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
      Real.exp (-|a - σ ^ 2 / 2| - 2 * σ) ≤ E 1 * (E s.toNNReal)⁻¹ := fun s hs ↦ by
    have hs_nn : s.toNNReal ≤ 1 := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1, NNReal.coe_one]; exact hs.2
    have hdiff_γ : -2 ≤ γ 1 - γ s.toNNReal := by
      linarith [(abs_le.mp (hγ 1 le_rfl)).1, (abs_le.mp (hγ s.toNNReal hs_nn)).2]
    have h1s : |1 - s| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]; linarith [hs.1]
    have hlin : -|a - σ ^ 2 / 2| ≤ (a - σ ^ 2 / 2) * (1 - s) :=
      (neg_le_neg (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h1s)).trans
        (neg_abs_le _)
    rw [show E 1 * (E s.toNNReal)⁻¹ = Real.exp ((a - σ ^ 2 / 2) * (1 - s) +
        σ * (γ 1 - γ s.toNNReal)) by
      simp only [E, affineExpFactorPath_apply, ← Real.exp_neg, ← Real.exp_add, NNReal.coe_one,
        Real.coe_toNNReal s hs.1]; congr 1; ring]
    exact Real.exp_le_exp.mpr (add_le_add hlin (by nlinarith))
  have hint_le := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    continuousOn_const.intervalIntegrable
    (hinv_cont.continuousOn.const_mul (E 1)).intervalIntegrable hpt
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
    intervalIntegral.integral_const_mul] at hint_le
  rw [affineDiffusionPath_apply, NNReal.coe_one, mul_add]
  nlinarith [mul_le_mul_of_nonneg_left hint_le hc.le,
    (mul_pos (affineExpFactorPath_pos a σ (fun r ↦ γ r) 1) hu).le]

/-- **Positivity of `Φ_i(0+)` for positive drift**: if `0 < c_i` and `∃ u₁ > 0, 0 < Φ_i(u₁)`, then
`0 < Φ_i(0+)`. -/
theorem survZeroLimit_pos_of_pos_drift (m : RandomEnvModel E Ω) (i : E)
    (hc : 0 < m.env.c i) (hnt : ∃ u₁ > 0, 0 < m.survivalProb i u₁) :
    0 < m.survZeroLimit i := by
  let a := m.env.a i; let c := m.env.c i; let σ := m.env.sigma i
  have hΦL : 0 < m.survivalProb i (c * Real.exp (-|a - σ ^ 2 / 2| - 2 * σ)) :=
    survivalProb_pos_of_nontrivial_of_nonneg_drift m i hc.le hnt _ (mul_pos hc (Real.exp_pos _))
  let S_rat : Set C(ℝ≥0, ℝ) := ⋂ s : ratGridIcc 0 1, {γ | |γ s.1| ≤ 1}
  have hSW_ae := isBrownianReal_eval_canonicalWienerMeasure.ae_eq_rat_stay_Icc 1 1
  have : Countable (ratGridIcc 0 1) := (countable_ratGridIcc 0 1).to_subtype
  have hSrat_meas : MeasurableSet S_rat := MeasurableSet.iInter fun s ↦
    measurableSet_Iic.preimage (continuous_abs.measurable.comp (ContinuousMap.measurable_eval s.1))
  have hSrat_pos : 0 < canonicalWienerMeasure.real S_rat := (measureReal_congr hSW_ae).symm ▸
    IsBrownianReal.probReal_stay_Icc_pos isBrownianReal_eval_canonicalWienerMeasure zero_lt_one 1
  rw [m.survZeroLimit_def]
  refine (mul_pos (Real.exp_pos (-totalEventRate m.env i)) (mul_pos hΦL hSrat_pos)).trans_le
    (le_csInf ⟨m.survivalProb i 1, 1, zero_lt_one, rfl⟩ ?_)
  rintro y ⟨u, hu : 0 < u, rfl⟩
  exact exp_mul_prob_survivalProb_le m i hc.le hu hSrat_meas (hSW_ae.mono fun γ hγ hmem ↦
    affineDiffusionPath_ge_of_stay_Icc hc (m.env.sigma_pos i) hu (hγ.mpr hmem))

/-! ### 2. Failure of `C²` Smoothness at an Isolated Negative Atom (`prop:counterexample`) -/

private lemma couplingOperator_eq_alpha_mul_jump [Subsingleton E] (m : RandomEnvModel E Ω)
    (i : E) : couplingOperator m.env m.survivalProb i =
      fun u ↦ m.env.alpha i * jumpConvolutionTerm (m.survivalProb i) (m.env.jumpDist i) u := by
  ext u; simp [couplingOperator_apply, Finset.eq_empty_of_forall_notMem fun j hj ↦
    (Finset.ne_of_mem_erase hj) (Subsingleton.elim j i)]

private lemma couplingOperator_jump_limits [Subsingleton E] (m : RandomEnvModel E Ω) (i : E)
    {b : ℝ} (hnoAtoms : ∀ᶠ z in 𝓝[≠] (-b), m.env.jumpDist i {z} = 0) :
    let fL := m.env.alpha i *
      jumpConvolutionTerm (m.survivalProb i) ((m.env.jumpDist i).restrict ({-b}ᶜ)) b
    let fR := m.env.alpha i * (jumpConvolutionTerm (m.survivalProb i)
      ((m.env.jumpDist i).restrict ({-b}ᶜ)) b + (m.env.jumpDist i).real {-b} * m.survZeroLimit i)
    (∀ᶠ u in 𝓝[≠] b, ContinuousAt (couplingOperator m.env m.survivalProb i) u) ∧
      Tendsto (couplingOperator m.env m.survivalProb i) (𝓝[<] b) (𝓝 fL) ∧
      Tendsto (couplingOperator m.env m.survivalProb i) (𝓝[>] b) (𝓝 fR) := by
  have : IsProbabilityMeasure (m.env.jumpDist i) := m.env.isProb_jumpDist i
  have hΦ_bdd : ∃ M, ∀ x ∈ Ioi (0 : ℝ), |m.survivalProb i x| ≤ M := ⟨1, fun x _ ↦
    (abs_of_nonneg (m.bounds_survivalProb i x).1).symm ▸ (m.bounds_survivalProb i x).2⟩
  obtain ⟨_, hpunc, hR, hL, _⟩ := jumpAtomTerm_jump_formula (continuousOn_survivalProb m i)
    hΦ_bdd (m.tendsto_survivalProb_zero i) (m.env.jumpDist i) hnoAtoms
  have hH_eq := couplingOperator_eq_alpha_mul_jump m i
  refine ⟨hpunc.mono fun u hu ↦ by rw [hH_eq]; exact continuousAt_const.mul hu, ?_, ?_⟩
  · rw [hH_eq]; exact tendsto_const_nhds.mul hL
  · rw [hH_eq]; exact tendsto_const_nhds.mul hR

/-- **Second-derivative jump formula**: in a single-regime model where `F` has an isolated point
`-b < 0` (`∀ᶠ z in 𝓝[≠] (-b), F {z} = 0`),
`Φ''(b + h) - Φ''(b - h) → -2 α F({-b}) Φ(0+) / (σ² b²)` as `h → 0⁺`. -/
theorem eq_jump [Subsingleton E] (m : RandomEnvModel E Ω) (i : E) {b : ℝ} (hb : 0 < b)
    (hnoAtoms : ∀ᶠ z in 𝓝[≠] (-b), m.env.jumpDist i {z} = 0) :
    Tendsto (fun h : ℝ ↦
        deriv (deriv (m.survivalProb i)) (b + h) - deriv (deriv (m.survivalProb i)) (b - h))
      (𝓝[>] 0) (𝓝 (-(2 * m.env.alpha i * (m.env.jumpDist i).real {-b} * m.survZeroLimit i /
        (m.env.sigma i ^ 2 * b ^ 2)))) := by
  obtain ⟨hHc, hHl, hHr⟩ := couplingOperator_jump_limits m i hnoAtoms
  obtain ⟨_, _, _, _, _, hjmp⟩ := tendsto_secondDeriv_survivalProb_jump m i hb hHc hHl hHr
  rwa [show -2 * (m.env.alpha i * (jumpConvolutionTerm (m.survivalProb i)
      ((m.env.jumpDist i).restrict ({-b}ᶜ)) b + (m.env.jumpDist i).real {-b} * m.survZeroLimit i) -
      m.env.alpha i * jumpConvolutionTerm (m.survivalProb i)
      ((m.env.jumpDist i).restrict ({-b}ᶜ)) b) / (m.env.sigma i ^ 2 * b ^ 2) =
      -(2 * m.env.alpha i * (m.env.jumpDist i).real {-b} * m.survZeroLimit i /
        (m.env.sigma i ^ 2 * b ^ 2)) by ring] at hjmp

/-- **Failure of `C²` smoothness at an isolated negative atom**: if `K = 1`, `-b < 0` is an
isolated atom of `F` with `F.real {-b} > 0`, and `Φ(0+) > 0`, then `Φ ∈ C^1(0, ∞)`, `Φ''` has
finite one-sided limits `L_left, L_right` at `b` with `L_right - L_left < 0` given by the jump
formula, and `Φ ∉ C^2(0, ∞)`. -/
theorem prop_counterexample [Subsingleton E] (m : RandomEnvModel E Ω) (i : E) {b : ℝ} (hb : 0 < b)
    (hκ : 0 < (m.env.jumpDist i).real {-b})
    (hnoAtoms : ∀ᶠ z in 𝓝[≠] (-b), m.env.jumpDist i {z} = 0)
    (h0 : 0 < m.survZeroLimit i) :
    ContDiffOn ℝ 1 (m.survivalProb i) (Ioi 0) ∧ (∃ L_left L_right : ℝ,
      Tendsto (deriv (deriv (m.survivalProb i))) (𝓝[<] b) (𝓝 L_left) ∧
      Tendsto (deriv (deriv (m.survivalProb i))) (𝓝[>] b) (𝓝 L_right) ∧
      L_right - L_left = -(2 * m.env.alpha i * (m.env.jumpDist i).real {-b} *
        m.survZeroLimit i / (m.env.sigma i ^ 2 * b ^ 2)) ∧ L_right - L_left < 0) ∧
      Tendsto (fun h : ℝ ↦
        deriv (deriv (m.survivalProb i)) (b + h) - deriv (deriv (m.survivalProb i)) (b - h))
        (𝓝[>] 0) (𝓝 (-(2 * m.env.alpha i * (m.env.jumpDist i).real {-b} * m.survZeroLimit i /
          (m.env.sigma i ^ 2 * b ^ 2)))) ∧
      ¬ ContDiffOn ℝ 2 (m.survivalProb i) (Ioi 0) := by
  obtain ⟨hHc, hHl, hHr⟩ := couplingOperator_jump_limits m i hnoAtoms
  obtain ⟨L_left, L_right, ht_left, ht_right, hdiff, _⟩ :=
    tendsto_secondDeriv_survivalProb_jump m i hb hHc hHl hHr
  have hdiff_eq : L_right - L_left = -(2 * m.env.alpha i * (m.env.jumpDist i).real {-b} *
      m.survZeroLimit i / (m.env.sigma i ^ 2 * b ^ 2)) := by rw [hdiff]; ring
  have hjump_neg : L_right - L_left < 0 := hdiff_eq ▸ neg_lt_zero.mpr (div_pos
    (mul_pos (mul_pos (mul_pos zero_lt_two (m.env.alpha_pos i)) hκ) h0)
    (mul_pos (sq_pos_of_pos (m.env.sigma_pos i)) (sq_pos_of_pos hb)))
  refine ⟨contDiffOn_one_survivalProb m i, ⟨L_left, L_right, ht_left, ht_right, hdiff_eq,
    hjump_neg⟩, eq_jump m i hb hnoAtoms, fun hC2 ↦ ?_⟩
  have hC1 : ContDiffOn ℝ 1 (deriv (m.survivalProb i)) (Ioi 0) :=
    hC2.deriv_of_isOpen isOpen_Ioi (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hcb : ContinuousAt (deriv (deriv (m.survivalProb i))) b :=
    (hC1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).continuousAt (isOpen_Ioi.mem_nhds hb)
  linarith [tendsto_nhds_unique ht_left (hcb.tendsto.mono_left nhdsWithin_le_nhds),
    tendsto_nhds_unique ht_right (hcb.tendsto.mono_left nhdsWithin_le_nhds)]

/-! ### 3. Zero-Drift (`c = 0`) Characterization of `Φ(0+)` -/

private lemma tendsto_jumpConvolutionTerm_survivalProb_zero (m : RandomEnvModel E Ω) (i : E) :
    Tendsto (jumpConvolutionTerm (m.survivalProb i) (m.env.jumpDist i)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z in Ioi (0 : ℝ), m.survivalProb i z ∂(m.env.jumpDist i))) := by
  let F := m.env.jumpDist i; have : IsProbabilityMeasure F := m.env.isProb_jumpDist i
  rw [← integral_indicator measurableSet_Ioi]; simp_rw [jumpConvolutionTerm_def]
  have h_meas : ∀ᶠ y : ℝ in 𝓝[>] 0, AEStronglyMeasurable
      (fun z ↦ Set.indicator {z : ℝ | 0 < y + z} (fun z ↦ m.survivalProb i (y + z)) z) F :=
    Eventually.of_forall fun y ↦
      aestronglyMeasurable_jumpIntegrand (continuousOn_survivalProb m i) F y
  have h_bd : ∃ C : ℝ, ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ᵐ z ∂F,
      ‖Set.indicator {z : ℝ | 0 < y + z} (fun z ↦ m.survivalProb i (y + z)) z‖ ≤ C :=
    ⟨1, Eventually.of_forall fun y ↦ Eventually.of_forall fun z ↦ by
      by_cases hz : 0 < y + z
      · rw [Set.indicator_of_mem hz, Real.norm_eq_abs,
          abs_of_nonneg (m.bounds_survivalProb i (y + z)).1]
        exact (m.bounds_survivalProb i (y + z)).2
      · simp [hz]⟩
  have h_lim : ∀ᵐ z ∂F, Tendsto
      (fun y ↦ Set.indicator {z : ℝ | 0 < y + z} (fun z ↦ m.survivalProb i (y + z)) z)
      (𝓝[>] 0) (𝓝 (Set.indicator (Ioi 0) (m.survivalProb i) z)) := by
    have hne : ∀ᵐ z ∂F, z ≠ 0 := ae_iff.mpr
      (by simpa only [ne_eq, not_not, Set.ofPred_eq_eq_singleton] using m.env.jumpDist_zero i)
    refine hne.mono fun z hz ↦ ?_
    have hadd : Tendsto (fun y : ℝ ↦ y + z) (𝓝[>] 0) (𝓝 z) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).add_const z
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · rw [Set.indicator_of_notMem (not_lt.mpr hlt.le)]
      exact tendsto_const_nhds.congr'
        ((hadd.eventually (isOpen_Iio.mem_nhds hlt)).mono fun y hy ↦ by
          dsimp only
          rw [Set.indicator_of_notMem (by simp only [mem_ofPred_eq, not_lt]; linarith)])
    · rw [Set.indicator_of_mem hgt]
      exact ((continuousAt_survivalProb m i hgt).tendsto.comp hadd).congr'
        ((hadd.eventually (isOpen_Ioi.mem_nhds hgt)).mono fun y hy ↦ by
          dsimp only; rw [Set.indicator_of_mem hy]; rfl)
  exact tendsto_integral_filter_of_norm_le_const h_meas h_bd h_lim

private lemma monotone_jumpConvolutionTerm_survivalProb (m : RandomEnvModel E Ω) (i : E) :
    Monotone (jumpConvolutionTerm (m.survivalProb i) (m.env.jumpDist i)) := by
  intro u v huv; simp only [jumpConvolutionTerm_apply]
  refine integral_mono (integrable_jumpIntegrand_survivalProb m i u)
    (integrable_jumpIntegrand_survivalProb m i v) fun z ↦ ?_
  by_cases hzu : 0 < u + z
  · rw [Set.indicator_of_mem hzu, Set.indicator_of_mem (by linarith : 0 < v + z)]
    exact m.monotone_survivalProb i (by linarith)
  · rw [Set.indicator_of_notMem hzu]
    exact Set.indicator_nonneg (fun z' _ ↦ (m.bounds_survivalProb i (v + z')).1) z

/-- **Zero-drift `Φ(0+)` integral identity**: when `K = 1` and `c = 0`,
`Φ(0+) = ∫_{(0, ∞)} Φ(z) F(dz)`. -/
theorem survZeroLimit_eq_integral_Ioi_of_zero_drift [Subsingleton E] (m : RandomEnvModel E Ω)
    (i : E) (hc : m.env.c i = 0) :
    m.survZeroLimit i = ∫ z in Ioi (0 : ℝ), m.survivalProb i z ∂(m.env.jumpDist i) := by
  have : IsProbabilityMeasure m.P := m.isProb
  have : IsProbabilityMeasure (m.env.jumpDist i) := m.env.isProb_jumpDist i
  have hrate : totalEventRate m.env i = m.env.alpha i := by
    rw [totalEventRate_eq_sum, Finset.eq_empty_of_forall_notMem fun j hj ↦
      (Finset.ne_of_mem_erase hj) (Subsingleton.elim j i), Finset.sum_empty, zero_add]
  let E_val : Ω → ℝ := fun ω ↦
    affineExpFactorPath (m.env.a i) (m.env.sigma i) (m.W · ω) (m.firstEventTime_nn i ω)
  have hE_meas : Measurable E_val := by
    have hev : Measurable (fun ω ↦ m.W (m.firstEventTime_nn i ω) ω) :=
      (show (fun ω ↦ m.W (m.firstEventTime_nn i ω) ω) = (fun fx : C(ℝ≥0, ℝ) × ℝ≥0 ↦ fx.1 fx.2) ∘
        fun ω ↦ (continuousPath m.W_cont ω, m.firstEventTime_nn i ω) by
          ext ω; simp [continuousPath_apply]) ▸ continuous_eval.measurable.comp
        ((measurable_continuousPath (fun t ↦ (m.hW.adapted t).mono (m.ℱ.le t) le_rfl)
          m.W_cont).prodMk (m.measurable_firstEventTime_nn i))
    simp only [E_val, affineExpFactorPath_apply]
    exact Real.continuous_exp.measurable.comp ((measurable_const.mul
      (NNReal.continuous_coe.measurable.comp (m.measurable_firstEventTime_nn i))).add
        (measurable_const.mul hev))
  have hsurv_eq : ∀ u > 0, m.survivalProb i u =
      ∫ ω, jumpConvolutionTerm (m.survivalProb i) (m.env.jumpDist i) (u * E_val ω) ∂m.P := by
    intro u hu; rw [survivalProb_eq_integral_firstEvent m i hu]
    have hkill : ∀ ω, affineKillingTime (m.env.a i) (m.env.c i) (m.env.sigma i) u m.W ω = ⊤ :=
      fun ω ↦ affineKillingTime_eq_top_of_nonneg (le_of_eq hc.symm) (m.env.sigma i) hu m.W ω
    have hdiff : ∀ ω, affineDiffusionPath (m.env.a i) (m.env.c i) (m.env.sigma i) u
        (m.W · ω) (m.firstEventTime_nn i ω) = u * E_val ω := fun ω ↦ by
      rw [affineDiffusionPath_apply, hc, zero_mul, add_zero, mul_comm]
    simp_rw [hkill, WithTop.coe_lt_top, Set.ofPred_true, Set.indicator_univ, hdiff,
      couplingOperator_eq_alpha_mul_jump m i, integral_const_mul, hrate]
    rw [← mul_assoc, inv_mul_cancel₀ (m.env.alpha_pos i).ne', one_mul]
  let L := ∫ z in Ioi (0 : ℝ), m.survivalProb i z ∂(m.env.jumpDist i)
  have hJ_meas := (monotone_jumpConvolutionTerm_survivalProb m i).measurable
  have h_meas : ∀ᶠ u : ℝ in 𝓝[>] 0, AEStronglyMeasurable
      (fun ω ↦ jumpConvolutionTerm (m.survivalProb i) (m.env.jumpDist i) (u * E_val ω)) m.P :=
    Eventually.of_forall fun u ↦ (hJ_meas.comp (measurable_const.mul hE_meas)).aestronglyMeasurable
  have h_bd : ∃ C : ℝ, ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ᵐ ω ∂m.P,
      ‖jumpConvolutionTerm (m.survivalProb i) (m.env.jumpDist i) (u * E_val ω)‖ ≤ C :=
    ⟨1, Eventually.of_forall fun u ↦ Eventually.of_forall fun ω ↦ by
      have hmem := jumpConvolutionTerm_mem_Icc (fun x _ ↦ (m.bounds_survivalProb i x).1)
        (fun x _ ↦ (m.bounds_survivalProb i x).2) (m.env.jumpDist i) (u * E_val ω)
      rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]; exact hmem.2⟩
  have h_lim : ∀ᵐ ω ∂m.P, Tendsto
      (fun u : ℝ ↦ jumpConvolutionTerm (m.survivalProb i) (m.env.jumpDist i) (u * E_val ω))
      (𝓝[>] 0) (𝓝 L) := Eventually.of_forall fun ω ↦
    (tendsto_jumpConvolutionTerm_survivalProb_zero m i).comp (tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const
        (E_val ω),
      eventually_mem_nhdsWithin.mono fun _ (hu : 0 < _) ↦
        mul_pos hu (affineExpFactorPath_pos _ _ _ _)⟩)
  have ht_int := tendsto_integral_filter_of_norm_le_const h_meas h_bd h_lim
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at ht_int
  exact tendsto_nhds_unique (m.tendsto_survivalProb_zero i)
    (ht_int.congr' (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ (hsurv_eq u hu).symm))

/-- **Zero-drift `Φ(0+)` positivity equivalence**: when `K = 1`, `c = 0`, and
`∃ u₁ > 0, 0 < Φ(u₁)`, one has `0 < Φ(0+) ↔ 0 < F((0, ∞))`. -/
theorem survZeroLimit_pos_iff_jumpDist_Ioi_pos_of_zero_drift [Subsingleton E]
    (m : RandomEnvModel E Ω) (i : E) (hc : m.env.c i = 0)
    (hnt : ∃ u₁ > 0, 0 < m.survivalProb i u₁) :
    0 < m.survZeroLimit i ↔ 0 < m.env.jumpDist i (Ioi 0) := by
  have : IsProbabilityMeasure (m.env.jumpDist i) := m.env.isProb_jumpDist i
  rw [survZeroLimit_eq_integral_Ioi_of_zero_drift m i hc]
  refine ⟨fun hpos ↦ ?_, fun hIoi ↦ ?_⟩
  · by_contra hle
    rw [Measure.restrict_eq_zero.mpr (nonpos_iff_eq_zero.mp (not_lt.mp hle)),
      integral_zero_measure] at hpos
    exact lt_irrefl 0 hpos
  · have hpos_on := survivalProb_pos_of_nontrivial_of_nonneg_drift m i (le_of_eq hc.symm) hnt
    rw [integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun z ↦ (m.bounds_survivalProb i z).1)
      (integrableOn_survivalProb_jumpDist m i),
      Measure.restrict_apply' measurableSet_Ioi, Set.inter_comm]
    exact lt_of_lt_of_le hIoi (measure_mono fun z hz ↦ ⟨hz, (hpos_on z hz).ne'⟩)

end

/-! ### 4. Concrete Two-Point and Negative-Atom Witnesses -/

/-- Symmetric two-point jump size distribution `½ δ_{-b} + ½ δ_b`. -/
def twoPointJumpDist (b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac (-b) + ENNReal.ofReal (1 / 2) • Measure.dirac b

/-- Unapplied definitional equation for `twoPointJumpDist`. -/
theorem twoPointJumpDist_def (b : ℝ) : twoPointJumpDist b =
    ENNReal.ofReal (1 / 2) • Measure.dirac (-b) + ENNReal.ofReal (1 / 2) • Measure.dirac b := by
  rfl

/-- Pointwise evaluation of `twoPointJumpDist`. -/
@[simp]
theorem twoPointJumpDist_apply (b : ℝ) (s : Set ℝ) : twoPointJumpDist b s =
    ENNReal.ofReal (1 / 2) * s.indicator 1 (-b) + ENNReal.ofReal (1 / 2) * s.indicator 1 b := by
  rw [twoPointJumpDist_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply, Measure.dirac_apply]

/-- `twoPointJumpDist b` is a probability measure for every `b : ℝ`. -/
theorem isProbabilityMeasure_twoPointJumpDist (b : ℝ) :
    IsProbabilityMeasure (twoPointJumpDist b) := by
  refine ⟨?_⟩; simp only [twoPointJumpDist_apply, Set.indicator_univ, Pi.one_apply]
  rw [mul_one, ← two_mul, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num

/-- For `b > 0`, `twoPointJumpDist b` assigns zero mass to `{0}`. -/
theorem twoPointJumpDist_singleton_zero {b : ℝ} (hb : 0 < b) : twoPointJumpDist b {0} = 0 := by
  simp [hb.ne']

/-- All polynomial moments `∫ |z|^p d(twoPointJumpDist b)` are finite. -/
theorem integrable_abs_pow_twoPointJumpDist (b : ℝ) (p : ℕ) :
    Integrable (fun z : ℝ ↦ |z| ^ p) (twoPointJumpDist b) := by
  rw [twoPointJumpDist_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)

private def singleJumpEnv (c₀ : ℝ) (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF0 : F {0} = 0) : RegimeEnv Unit where
  qMatrix := 0; isMarkovGenerator := Matrix.isMarkovGenerator_zero
  a _ := 2; sigma _ := 1; sigma_pos _ := zero_lt_one; c _ := c₀; alpha _ := 1
  alpha_pos _ := zero_lt_one; jumpDist _ := F
  isProb_jumpDist _ := inferInstance; jumpDist_zero _ := hF0

private lemma twoPoint_prop_counterexample {c₀ b : ℝ} (hb : 0 < b)
    (h0_fn : ∀ m : RandomEnvModel Unit (PathSpace Unit), m.env.c () = c₀ →
      m.env.jumpDist () = twoPointJumpDist b →
      (∃ u₀ > 0, 0 < m.survivalProb () u₀) → 0 < m.survZeroLimit ()) :
    ∃ m : RandomEnvModel Unit (PathSpace Unit), m.env.c () = c₀ ∧
      m.env.jumpDist () = twoPointJumpDist b ∧
      (∀ p : ℕ, Integrable (fun z : ℝ ↦ |z| ^ p) (m.env.jumpDist ())) ∧
      (∃ u₀ > 0, 0 < m.survivalProb () u₀) ∧ 0 < m.survZeroLimit () ∧ Tendsto (fun h : ℝ ↦
        deriv (deriv (m.survivalProb ())) (b + h) - deriv (deriv (m.survivalProb ())) (b - h))
        (𝓝[>] 0) (𝓝 (-(2 * m.env.alpha () * (m.env.jumpDist ()).real {-b} *
          m.survZeroLimit () / (m.env.sigma () ^ 2 * b ^ 2)))) ∧
      ¬ ContDiffOn ℝ 2 (m.survivalProb ()) (Ioi 0) := by
  have : IsProbabilityMeasure (twoPointJumpDist b) := isProbabilityMeasure_twoPointJumpDist b
  let env := singleJumpEnv c₀ (twoPointJumpDist b) (twoPointJumpDist_singleton_zero hb)
  let m := canonicalRandomEnvModel env; have henv : m.env = env := canonicalRandomEnvModel_env env
  have hc : m.env.c () = c₀ := by simp [henv, env, singleJumpEnv]
  have hF : m.env.jumpDist () = twoPointJumpDist b := by simp [henv, env, singleJumpEnv]
  have hnt : ∃ u₀ > 0, 0 < m.survivalProb () u₀ :=
    scalar_nontrivial_of_bdd_below m () (by norm_num [henv, env, singleJumpEnv])
      ⟨b, hb.le, by rw [hF, twoPointJumpDist_apply, Set.indicator_of_notMem (by simp),
        Set.indicator_of_notMem (by simp; linarith), mul_zero, add_zero]⟩
  have h0 : 0 < m.survZeroLimit () := h0_fn m hc hF hnt
  have hκ : 0 < (m.env.jumpDist ()).real {-b} := by
    rw [hF, measureReal_def, twoPointJumpDist_apply, Set.indicator_of_mem rfl,
      Set.indicator_of_notMem (by simp; linarith), Pi.one_apply, mul_one, mul_zero, add_zero,
      ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hno : ∀ᶠ z in 𝓝[≠] (-b), m.env.jumpDist () {z} = 0 := by
    rw [hF]
    refine (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[≠] (-b), z ∉ ({-b} : Set ℝ))
      (nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by linarith : -b ≠ b)))).mono
      fun z ⟨hz1, hz2⟩ ↦ ?_
    rw [twoPointJumpDist_apply, Set.indicator_of_notMem (by simpa [eq_comm] using hz1),
      Set.indicator_of_notMem (by simpa [eq_comm] using hz2), mul_zero, add_zero]
  obtain ⟨_, _, hjmp, hnotC2⟩ := prop_counterexample m () hb hκ hno h0
  exact ⟨m, hc, hF, fun p ↦ hF ▸ integrable_abs_pow_twoPointJumpDist b p, hnt, h0, hjmp, hnotC2⟩

/-- **Positive-drift two-point counterexample**: for any `b > 0`, a single-regime model with
`c = 1 > 0` and symmetric finite-moment jump law `½ δ_{-b} + ½ δ_b` is non-trivial, satisfies
`Φ(0+) > 0`, obeys the second-derivative jump formula, and fails `Φ ∈ C^2(0, ∞)`. -/
theorem exists_posDrift_twoPoint_nonC2_counterexample {b : ℝ} (hb : 0 < b) :
    ∃ m : RandomEnvModel Unit (PathSpace Unit), 0 < m.env.c () ∧
      m.env.jumpDist () = twoPointJumpDist b ∧
      (∀ p : ℕ, Integrable (fun z : ℝ ↦ |z| ^ p) (m.env.jumpDist ())) ∧
      (∃ u₀ > 0, 0 < m.survivalProb () u₀) ∧ 0 < m.survZeroLimit () ∧ Tendsto (fun h : ℝ ↦
        deriv (deriv (m.survivalProb ())) (b + h) - deriv (deriv (m.survivalProb ())) (b - h))
        (𝓝[>] 0) (𝓝 (-(2 * m.env.alpha () * (m.env.jumpDist ()).real {-b} *
          m.survZeroLimit () / (m.env.sigma () ^ 2 * b ^ 2)))) ∧
      ¬ ContDiffOn ℝ 2 (m.survivalProb ()) (Ioi 0) := by
  obtain ⟨m, hc, hF, hmom, hnt, h0, hjmp, hnotC2⟩ := twoPoint_prop_counterexample (c₀ := 1) hb
    fun m hc _ hnt ↦ survZeroLimit_pos_of_pos_drift m () (by linarith) hnt
  exact ⟨m, by linarith, hF, hmom, hnt, h0, hjmp, hnotC2⟩

/-- **Zero-drift two-point counterexample**: for any `b > 0`, a single-regime model with `c = 0`
and symmetric finite-moment jump law `½ δ_{-b} + ½ δ_b` is non-trivial, satisfies `0 < Φ(0+)`
(since `F((0, ∞)) = 1 / 2 > 0`), obeys the jump formula, and fails `Φ ∈ C^2(0, ∞)`. -/
theorem exists_zeroDrift_twoPoint_nonC2_counterexample {b : ℝ} (hb : 0 < b) :
    ∃ m : RandomEnvModel Unit (PathSpace Unit), m.env.c () = 0 ∧
      m.env.jumpDist () = twoPointJumpDist b ∧
      (∀ p : ℕ, Integrable (fun z : ℝ ↦ |z| ^ p) (m.env.jumpDist ())) ∧
      (∃ u₀ > 0, 0 < m.survivalProb () u₀) ∧ 0 < m.survZeroLimit () ∧ Tendsto (fun h : ℝ ↦
        deriv (deriv (m.survivalProb ())) (b + h) - deriv (deriv (m.survivalProb ())) (b - h))
        (𝓝[>] 0) (𝓝 (-(2 * m.env.alpha () * (m.env.jumpDist ()).real {-b} *
          m.survZeroLimit () / (m.env.sigma () ^ 2 * b ^ 2)))) ∧
      ¬ ContDiffOn ℝ 2 (m.survivalProb ()) (Ioi 0) :=
  twoPoint_prop_counterexample (c₀ := 0) hb fun m hc hF hnt ↦
    (survZeroLimit_pos_iff_jumpDist_Ioi_pos_of_zero_drift m () hc hnt).mpr <| by
      rw [hF, twoPointJumpDist_apply, Set.indicator_of_notMem (by simp [hb.le]),
        Set.indicator_of_mem hb, Pi.one_apply, mul_zero, zero_add, mul_one]
      exact ENNReal.ofReal_pos.mpr (by norm_num)

/-- **Zero-drift negative-atom smooth witness**: for any `b > 0`, a single-regime model with
`c = 0` and purely negative atom `F = δ_{-b}` is non-trivial (`σ² / 2 < a` and bounded-below
jumps), yet satisfies `Φ(0+) = 0` and hence `Φ ∈ C^2(0, ∞)` despite the negative atom at `-b`. -/
theorem exists_zeroDrift_negAtom_smooth_witness {b : ℝ} (hb : 0 < b) :
    ∃ m : RandomEnvModel Unit (PathSpace Unit), m.env.c () = 0 ∧
      m.env.jumpDist () = Measure.dirac (-b) ∧ (∃ u₀ > 0, 0 < m.survivalProb () u₀) ∧
      m.survZeroLimit () = 0 ∧ ContDiffOn ℝ 2 (m.survivalProb ()) (Ioi 0) := by
  let env := singleJumpEnv 0 (Measure.dirac (-b))
    (by rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp [hb.ne'])])
  let m := canonicalRandomEnvModel env; have henv : m.env = env := canonicalRandomEnvModel_env env
  have hc : m.env.c () = 0 := by simp [henv, env, singleJumpEnv]
  have hF : m.env.jumpDist () = Measure.dirac (-b) := by simp [henv, env, singleJumpEnv]
  have hnt : ∃ u₀ > 0, 0 < m.survivalProb () u₀ := scalar_nontrivial_of_bdd_below m ()
    (by norm_num [henv, env, singleJumpEnv]) ⟨b, hb.le, by simp [hF]⟩
  have h0 : m.survZeroLimit () = 0 := by
    rw [survZeroLimit_eq_integral_Ioi_of_zero_drift m () hc, hF, Measure.restrict_eq_zero.mpr
      (by rw [Measure.dirac_apply, Set.indicator_of_notMem (by simp [hb.le])]),
      integral_zero_measure]
  have hH_cont : ContinuousOn (couplingOperator m.env m.survivalProb ()) (Ioi 0) := by
    intro u _; have : IsProbabilityMeasure (m.env.jumpDist ()) := m.env.isProb_jumpDist ()
    rw [couplingOperator_eq_alpha_mul_jump m ()]
    exact (continuousAt_const.mul (continuousAt_jumpConvolutionTerm_of_tendsto_zero
      (continuousOn_survivalProb m ())
      ⟨1, fun x _ ↦ (abs_of_nonneg (m.bounds_survivalProb () x).1).symm ▸
        (m.bounds_survivalProb () x).2⟩
      (h0 ▸ m.tendsto_survivalProb_zero ()) (m.env.jumpDist ()) u)).continuousWithinAt
  exact ⟨m, hc, hF, hnt, h0, contDiffOn_two_survivalProb_of_continuousOn m () hH_cont⟩

end Papers.arxiv_2608_06565
