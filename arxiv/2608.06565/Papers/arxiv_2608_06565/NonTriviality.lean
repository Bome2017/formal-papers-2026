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

public import Papers.arxiv_2608_06565.Model
public import Papers.arxiv_2608_06565.PathRenewal
public import PaperLib.Probability.Diffusion.ScaleSpeed

import PaperLib.Probability.BrownianMotion.EuclideanStayBall
import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.BrownianMotion.Geometric.Basic

/-!
# Scalar Non-Triviality, Scale Integrability, and Canonical Path-Space Models

This module formalizes the canonical path-space `RandomEnvModel` realization, the Feller
scale-function integrability characterization (`integrableOn_Ioi_scaleDeriv_iff` and
`scaleFunction_tendsto_iff`), the sharp scalar non-triviality theorem for downward-bounded jumps
(`scalar_nontrivial_of_bdd_below` and `scalar_nontrivial_of_support_pos`), a counterexample showing
non-triviality fails without downward-jump control (`scalar_nontriviality_counterexample`), and a
concrete non-degenerate two-regime survival model (`exists_nontrivial_twoRegime_model`), all under
standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_06565

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### 1. Canonical Path-Space Model Constructor -/

section CanonicalModel

private lemma isPreBrownianReal_pathSpace {E : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (env : RegimeEnv E) :
    IsPreBrownianReal (fun t (p : PathSpace E) ↦ p.1 t - p.1 0) (pathSpaceMeasure env) := by
  have : IsProbabilityMeasure (stepSeqMeasure env) := isProbabilityMeasure_stepSeqMeasure env
  have hW₀ : IsPreBrownianReal (fun t (p : PathSpace E) ↦ p.1 t) (pathSpaceMeasure env) := by
    refine ⟨fun I ↦ ?_⟩
    rw [pathSpaceMeasure_def]
    exact (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw I).comp
      (measurePreserving_fst (μ := canonicalWienerMeasure) (ν := stepSeqMeasure env)).hasLaw
  have hp0 : ∀ᵐ p : PathSpace E ∂pathSpaceMeasure env, p.1 0 = 0 := by
    rw [pathSpaceMeasure_def]
    exact (measurePreserving_fst (μ := canonicalWienerMeasure)
      (ν := stepSeqMeasure env)).quasiMeasurePreserving.ae
      isPreBrownianReal_eval_canonicalWienerMeasure.eval_zero_ae_eq_zero
  exact hW₀.congr fun t ↦ hp0.mono fun p hp ↦ by simp [hp]

private lemma measurable_pathSpace_W {E : Type*} [MeasurableSpace E] (t : ℝ≥0) :
    Measurable (fun p : PathSpace E ↦ p.1 t - p.1 0) :=
  ((ContinuousMap.measurable_eval t).comp measurable_fst).sub
    ((ContinuousMap.measurable_eval 0).comp measurable_fst)

private lemma hasLaw_step_pathSpace {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (env : RegimeEnv E) (n : ℕ) :
    HasLaw (fun p : PathSpace E ↦ (fun i ↦ (p.2 n).1 i, fun i ↦ (p.2 n).2 i))
      (stepLaw env) (pathSpaceMeasure env) := by
  have : IsProbabilityMeasure (stepSeqMeasure env) := isProbabilityMeasure_stepSeqMeasure env
  have : IsProbabilityMeasure (stepLaw env) := isProbabilityMeasure_stepLaw env
  have hcomp : (fun (p : PathSpace E) ↦ (fun i ↦ (p.2 n).1 i, fun i ↦ (p.2 n).2 i)) =
      (fun s : SeqSpace E ↦ s n) ∘ Prod.snd := by ext p <;> rfl
  rw [hcomp, pathSpaceMeasure_def]
  have heval : MeasurePreserving (Function.eval n) (stepSeqMeasure env) (stepLaw env) := by
    rw [stepSeqMeasure_def]; exact measurePreserving_eval_infinitePi (fun _ ↦ stepLaw env) n
  exact heval.hasLaw.comp
    (measurePreserving_snd (μ := canonicalWienerMeasure) (ν := stepSeqMeasure env)).hasLaw

private lemma iIndepFun_step_pathSpace {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (env : RegimeEnv E) :
    iIndepFun (fun n (p : PathSpace E) ↦ (fun i ↦ (p.2 n).1 i, fun i ↦ (p.2 n).2 i))
      (pathSpaceMeasure env) := by
  have : IsProbabilityMeasure (stepSeqMeasure env) := isProbabilityMeasure_stepSeqMeasure env
  have : IsProbabilityMeasure (pathSpaceMeasure env) := isProbabilityMeasure_pathSpaceMeasure env
  have : IsProbabilityMeasure (stepLaw env) := isProbabilityMeasure_stepLaw env
  let X : ℕ → PathSpace E → (E → ℝ) × (E → Sum E ℝ) :=
    fun n p ↦ (fun i ↦ (p.2 n).1 i, fun i ↦ (p.2 n).2 i)
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦
    (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).comp
      (measurable_fst.comp ((measurable_pi_apply n).comp measurable_snd))).prodMk
    (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).comp
      (measurable_snd.comp ((measurable_pi_apply n).comp measurable_snd)))
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map hX_meas).mpr ?_
  have hfun : (fun p : PathSpace E ↦ fun n ↦ X n p) = Prod.snd := by ext p n <;> rfl
  have hmap_snd : (pathSpaceMeasure env).map Prod.snd = stepSeqMeasure env := by
    rw [pathSpaceMeasure_def]
    exact (measurePreserving_snd (μ := canonicalWienerMeasure) (ν := stepSeqMeasure env)).map_eq
  rw [hfun, hmap_snd, stepSeqMeasure_def]
  congr 1; funext n
  exact (hasLaw_step_pathSpace env n).map_eq.symm

/-- Canonical path-space realization of `RandomEnvModel E (PathSpace E)` on `pathSpaceMeasure env`
with `W t p := p.1 t - p.1 0` and its natural filtration. -/
def canonicalRandomEnvModel {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (env : RegimeEnv E) : RandomEnvModel E (PathSpace E) where
  env := env
  P := pathSpaceMeasure env
  isProb := isProbabilityMeasure_pathSpaceMeasure env
  ℱ := Filtration.natural (fun t (p : PathSpace E) ↦ p.1 t - p.1 0)
    fun t ↦ (measurable_pathSpace_W t).stronglyMeasurable
  W := fun t p ↦ p.1 t - p.1 0
  hW := (isPreBrownianReal_pathSpace env).isFilteredPreBrownianReal_natural
    fun t ↦ (measurable_pathSpace_W t).stronglyMeasurable
  W_cont := fun p ↦ p.1.continuous.sub continuous_const
  W_zero := fun p ↦ sub_self (p.1 0)
  stepWait := fun n i p ↦ (p.2 n).1 i
  stepMark := fun n i p ↦ (p.2 n).2 i
  measurable_stepWait := fun n i ↦
    (measurable_pi_apply i).comp (measurable_fst.comp ((measurable_pi_apply n).comp measurable_snd))
  measurable_stepMark := fun n i ↦
    (measurable_pi_apply i).comp (measurable_snd.comp ((measurable_pi_apply n).comp measurable_snd))
  hasLaw_step := hasLaw_step_pathSpace env
  iIndepFun_step := iIndepFun_step_pathSpace env
  indepFun_W_step := by
    have : IsProbabilityMeasure (stepSeqMeasure env) := isProbabilityMeasure_stepSeqMeasure env
    have h1 : Measurable (fun (γ : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ γ t - γ 0) :=
      measurable_pi_iff.mpr fun t ↦
        (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval 0)
    have h2 : Measurable (fun (s : SeqSpace E) (n : ℕ) ↦
        (fun i ↦ (s n).1 i, fun i ↦ (s n).2 i)) :=
      measurable_pi_iff.mpr fun n ↦
        (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).comp
          (measurable_fst.comp (measurable_pi_apply n))).prodMk
        (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).comp
          (measurable_snd.comp (measurable_pi_apply n)))
    rw [pathSpaceMeasure_def]
    exact indepFun_prod h1 h2

@[simp]
theorem canonicalRandomEnvModel_env {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (env : RegimeEnv E) :
    (canonicalRandomEnvModel env).env = env := by rfl

@[simp]
theorem canonicalRandomEnvModel_P {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (env : RegimeEnv E) :
    (canonicalRandomEnvModel env).P = pathSpaceMeasure env := by rfl

@[simp]
theorem canonicalRandomEnvModel_W {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (env : RegimeEnv E) (t : ℝ≥0) (p : PathSpace E) :
    (canonicalRandomEnvModel env).W t p = p.1 t - p.1 0 := by rfl

@[simp]
theorem canonicalRandomEnvModel_stepWait {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (env : RegimeEnv E) (n : ℕ) (i : E) (p : PathSpace E) :
    (canonicalRandomEnvModel env).stepWait n i p = (p.2 n).1 i := by rfl

@[simp]
theorem canonicalRandomEnvModel_stepMark {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (env : RegimeEnv E) (n : ℕ) (i : E) (p : PathSpace E) :
    (canonicalRandomEnvModel env).stepMark n i p = (p.2 n).2 i := by rfl

end CanonicalModel

/-! ### 2. Scale-Function Integrability Equivalence (§2) -/

section ScaleIntegrability

private lemma integral_affine_div_sq {σ : ℝ} (hσ : 0 < σ) (a c : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    ∫ u in (1 : ℝ)..x, 2 * (a * u + c) / (σ ^ 2 * u ^ 2) =
      (2 * a / σ ^ 2) * Real.log x + (2 * c / σ ^ 2) * (1 - 1 / x) := by
  let F : ℝ → ℝ := fun u ↦ (2 * a / σ ^ 2) * Real.log u + (2 * c / σ ^ 2) * (1 - u⁻¹)
  have hderiv : ∀ u ∈ uIcc (1 : ℝ) x,
      HasDerivAt F (2 * (a * u + c) / (σ ^ 2 * u ^ 2)) u := fun u hu ↦ by
    rw [uIcc_of_le hx] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have hlog := (Real.hasDerivAt_log hu_ne).const_mul (2 * a / σ ^ 2)
    have hinv := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_inv hu_ne)).const_mul
      (2 * c / σ ^ 2)
    refine (hlog.add hinv).congr_deriv ?_
    field_simp [hσ.ne', hu_ne]; ring
  have hcont : ContinuousOn (fun u ↦ 2 * (a * u + c) / (σ ^ 2 * u ^ 2)) (uIcc (1 : ℝ) x) := by
    rw [uIcc_of_le hx]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ ?_
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simpa [F, one_div] using hftc

private lemma scaleDeriv_affine_eq {σ : ℝ} (hσ : 0 < σ) (a c : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    ProbabilityTheory.scaleDeriv (fun u ↦ a * u + c) (fun u ↦ σ ^ 2 * u ^ 2) 1 x =
      x ^ (-(2 * a / σ ^ 2)) * Real.exp (-(2 * c / σ ^ 2) * (1 - 1 / x)) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [ProbabilityTheory.scaleDeriv_apply, integral_affine_div_sq hσ a c hx,
    Real.rpow_def_of_pos hx_pos, ← Real.exp_add]
  congr 1; ring

private lemma continuousOn_scaleDeriv_Ici {σ : ℝ} (hσ : 0 < σ) (a c : ℝ) :
    ContinuousOn (ProbabilityTheory.scaleDeriv (fun u ↦ a * u + c) (fun u ↦ σ ^ 2 * u ^ 2) 1)
      (Ici 1) := by
  have hcont : ContinuousOn
      (fun x : ℝ ↦ x ^ (-(2 * a / σ ^ 2)) * Real.exp (-(2 * c / σ ^ 2) * (1 - 1 / x)))
      (Ici 1) := by
    refine ContinuousOn.mul (ContinuousOn.rpow continuousOn_id continuousOn_const fun x hx ↦
      Or.inl (lt_of_lt_of_le zero_lt_one hx).ne') ?_
    refine ContinuousOn.rexp (continuousOn_const.mul (continuousOn_const.sub ?_))
    exact continuousOn_const.div continuousOn_id fun x hx ↦ (lt_of_lt_of_le zero_lt_one hx).ne'
  exact hcont.congr fun x hx ↦ scaleDeriv_affine_eq hσ a c hx

private lemma scaleDeriv_affine_bounds {σ : ℝ} (hσ : 0 < σ) (a c : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    Real.exp (-(2 * |c| / σ ^ 2)) * x ^ (-(2 * a / σ ^ 2)) ≤
        ProbabilityTheory.scaleDeriv (fun u ↦ a * u + c) (fun u ↦ σ ^ 2 * u ^ 2) 1 x ∧
      ProbabilityTheory.scaleDeriv (fun u ↦ a * u + c) (fun u ↦ σ ^ 2 * u ^ 2) 1 x ≤
        Real.exp (2 * |c| / σ ^ 2) * x ^ (-(2 * a / σ ^ 2)) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1x : 0 ≤ 1 - 1 / x ∧ 1 - 1 / x ≤ 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hx_pos).mpr hx), sub_le_self 1 (by positivity)⟩
  have habs : |-(2 * c / σ ^ 2) * (1 - 1 / x)| ≤ 2 * |c| / σ ^ 2 := by
    rw [abs_mul, abs_neg, abs_div, abs_mul, abs_two, abs_of_pos (sq_pos_of_pos hσ),
      abs_of_nonneg h1x.1]
    exact mul_le_of_le_one_right (by positivity) h1x.2
  have hexp_bounds := abs_le.mp habs
  have hrpow_nn : 0 ≤ x ^ (-(2 * a / σ ^ 2)) := Real.rpow_nonneg hx_pos.le _
  rw [scaleDeriv_affine_eq hσ a c hx]
  refine ⟨?_, ?_⟩
  · rw [mul_comm (x ^ _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_bounds.1) hrpow_nn
  · rw [mul_comm (x ^ _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_bounds.2) hrpow_nn

/-- Characterization of integrability at infinity of the Section 2 geometric-diffusion scale
derivative `s'(x) = exp (-∫_1^x 2(au + c)/(σ² u²) du)`: integrable on `(1, ∞)` iff `σ² / 2 < a`.
-/
theorem integrableOn_Ioi_scaleDeriv_iff {σ : ℝ} (hσ : 0 < σ) (a c : ℝ) :
    IntegrableOn (ProbabilityTheory.scaleDeriv (fun x ↦ a * x + c) (fun x ↦ σ ^ 2 * x ^ 2) 1)
        (Ioi 1) ↔
      σ ^ 2 / 2 < a := by
  let s' := ProbabilityTheory.scaleDeriv (fun x ↦ a * x + c) (fun x ↦ σ ^ 2 * x ^ 2) 1
  let p : ℝ → ℝ := fun x ↦ x ^ (-(2 * a / σ ^ 2))
  let M : ℝ := Real.exp (2 * |c| / σ ^ 2)
  let m : ℝ := Real.exp (-(2 * |c| / σ ^ 2))
  have hm_pos : 0 < m := Real.exp_pos _
  have hs'_meas : AEStronglyMeasurable s' (volume.restrict (Ioi 1)) :=
    ((continuousOn_scaleDeriv_Ici hσ a c).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi
  have hp_meas : AEStronglyMeasurable p (volume.restrict (Ioi 1)) :=
    (ContinuousOn.rpow continuousOn_id continuousOn_const fun x hx ↦
      Or.inl (lt_trans zero_lt_one hx).ne').aestronglyMeasurable measurableSet_Ioi
  have hiff : IntegrableOn s' (Ioi 1) ↔ IntegrableOn p (Ioi 1) := by
    constructor
    · intro hs'
      refine (hs'.const_mul m⁻¹).mono' hp_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := lt_trans zero_lt_one hx
      have hlo := (scaleDeriv_affine_bounds hσ a c hx.le).1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
      exact (le_inv_mul_iff₀ hm_pos).mpr hlo
    · intro hp
      refine (hp.const_mul M).mono' hs'_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (ProbabilityTheory.scaleDeriv_pos _ _ _ _)]
      exact (scaleDeriv_affine_bounds hσ a c hx.le).2
  rw [hiff, integrableOn_Ioi_rpow_iff zero_lt_one]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  constructor <;> intro h
  · rw [neg_lt_neg_iff, one_lt_div hσ2] at h; linarith
  · rw [neg_lt_neg_iff, one_lt_div hσ2]; linarith

/-- Boundedness of the Section 2 geometric-diffusion scale function `S(x) = ∫_1^x s'(y) dy` as
`x → ∞`: `S(x)` admits a finite limit as `x → ∞` iff `σ² / 2 < a`. -/
theorem scaleFunction_tendsto_iff {σ : ℝ} (hσ : 0 < σ) (a c : ℝ) :
    (∃ L : ℝ, Tendsto
        (ProbabilityTheory.scaleFunction (fun x ↦ a * x + c) (fun x ↦ σ ^ 2 * x ^ 2) 1)
        atTop (𝓝 L)) ↔
      σ ^ 2 / 2 < a := by
  let s' := ProbabilityTheory.scaleDeriv (fun x ↦ a * x + c) (fun x ↦ σ ^ 2 * x ^ 2) 1
  let S := ProbabilityTheory.scaleFunction (fun x ↦ a * x + c) (fun x ↦ σ ^ 2 * x ^ 2) 1
  constructor
  · rintro ⟨L, hL⟩
    by_contra hle; push Not at hle
    let m : ℝ := Real.exp (-(2 * |c| / σ ^ 2))
    have hm_pos : 0 < m := Real.exp_pos _
    have hexp_ge : -1 ≤ -(2 * a / σ ^ 2) := by
      have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
      rw [neg_le_neg_iff, div_le_one hσ2]; linarith
    have hlog_bd : ∀ x : ℝ, 1 ≤ x → m * Real.log x ≤ S x := fun x hx ↦ by
      have hs'_int : IntervalIntegrable s' volume 1 x :=
        ((continuousOn_scaleDeriv_Ici hσ a c).mono
          (by rw [uIcc_of_le hx]; exact Icc_subset_Ici_self)).intervalIntegrable
      have hinv_int : IntervalIntegrable (fun y : ℝ ↦ m * y⁻¹) volume 1 x := by
        refine (ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ continuousOn_id
          fun y hy ↦ ?_)).intervalIntegrable
        rw [uIcc_of_le hx] at hy; exact (lt_of_lt_of_le zero_lt_one hy.1).ne'
      have hmono := intervalIntegral.integral_mono_on hx hinv_int hs'_int fun y hy ↦ by
        have hrpow : y⁻¹ ≤ y ^ (-(2 * a / σ ^ 2)) := by
          simpa [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le hy.1 hexp_ge
        exact (mul_le_mul_of_nonneg_left hrpow hm_pos.le).trans
          (scaleDeriv_affine_bounds hσ a c hy.1).1
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one
        (lt_of_lt_of_le zero_lt_one hx), div_one] at hmono
      exact hmono
    have hdiv : Tendsto (fun x : ℝ ↦ m * Real.log x) atTop atTop :=
      Real.tendsto_log_atTop.const_mul_atTop hm_pos
    have hS_top : Tendsto S atTop atTop :=
      tendsto_atTop_mono' atTop (eventually_ge_atTop 1 |>.mono hlog_bd) hdiv
    exact not_tendsto_nhds_of_tendsto_atTop hS_top L hL
  · intro hlt
    have hint := (integrableOn_Ioi_scaleDeriv_iff hσ a c).mpr hlt
    refine ⟨∫ y in Ioi (1 : ℝ), s' y, ?_⟩
    simpa [S, ProbabilityTheory.scaleFunction_def] using
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hint tendsto_id

end ScaleIntegrability

/-! ### 3. Scalar Non-Triviality Sufficiency (§2) -/

section ScalarNontriviality

private lemma isFilteredPreBrownianReal_neg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P) :
    TauCeti.Probability.IsFilteredPreBrownianReal ℱ (-W) P where
  toIsPreBrownianReal := hW.toIsPreBrownianReal.neg
  adapted t := (hW.adapted t).neg
  indep_sub s t hst := by
    refine indep_of_indep_of_le_left (hW.indep_sub hst) ?_
    have heq : (-W) t - (-W) s = Neg.neg ∘ (W t - W s) := by ext ω; simp; ring
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_neg.comap_le

private lemma comap_continuousPath_le' {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (W · ω)) :
    MeasurableSpace.comap (continuousPath hcont) (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) ≤
      MeasurableSpace.comap (fun ω t ↦ W t ω) MeasurableSpace.pi := by
  let mW : MeasurableSpace Ω :=
    (MeasurableSpace.pi : MeasurableSpace (ℝ≥0 → ℝ)).comap (fun ω t ↦ W t ω)
  refine (@measurable_iff_comap_le Ω C(ℝ≥0, ℝ) mW inferInstance (continuousPath hcont)).mp ?_
  exact @measurable_continuousPath Ω mW W
    (fun t ↦ (measurable_pi_apply t).comp
      (@comap_measurable Ω (ℝ≥0 → ℝ) MeasurableSpace.pi (fun ω t ↦ W t ω)))
    hcont

private lemma probReal_driftedNeg_never_hits {E Ω : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]
    (m : RandomEnvModel E Ω) {ν L : ℝ} (hν : 0 < ν) (hL : 0 < L) :
    let S_W : Set C(ℝ≥0, ℝ) :=
      {γ | levelPassageTime (driftedBrownian (-ν) 1 (fun t (γ' : C(ℝ≥0, ℝ)) ↦ -γ' t)) L γ = ⊤}
    MeasurableSet S_W ∧ 0 < m.P.real ((continuousPath m.W_cont) ⁻¹' S_W) := by
  have : IsProbabilityMeasure m.P := m.isProb
  let X_C : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := driftedBrownian (-ν) 1 (fun t γ' ↦ -γ' t)
  have hX_meas : ∀ t, Measurable (X_C t) := fun t ↦
    measurable_driftedBrownian (-ν) 1
      (fun s ↦ (ContinuousMap.measurable_eval s).neg) t
  have hX_cont : ∀ γ : C(ℝ≥0, ℝ), Continuous (X_C · γ) := fun γ ↦
    continuous_driftedBrownian (-ν) 1 γ.continuous.neg
  have hS_meas : MeasurableSet {γ : C(ℝ≥0, ℝ) | levelPassageTime X_C L γ = ⊤} :=
    (measurable_levelPassageTime hX_meas hX_cont L) (measurableSet_singleton ⊤)
  have hXeq : ∀ ω t, X_C t (continuousPath m.W_cont ω) = driftedBrownian (-ν) 1 (-m.W) t ω :=
    fun ω t ↦ by simp [X_C, driftedBrownian_apply]
  have hpre : (continuousPath m.W_cont) ⁻¹' {γ | levelPassageTime X_C L γ = ⊤} =
      {ω | levelPassageTime (driftedBrownian (-ν) 1 (-m.W)) L ω = ⊤} := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, levelPassageTime_def, hittingAfter_eq_top_iff, hXeq]
  have hWneg := isFilteredPreBrownianReal_neg m.hW
  have hlt1 := hWneg.probReal_levelPassageTime_driftedBrownian_lt_top_lt_one_of_neg
    (fun ω ↦ (m.W_cont ω).neg) (fun ω ↦ neg_eq_zero.mpr (m.W_zero ω)) (neg_lt_zero.mpr hν) hL
  have hcompl : {ω | levelPassageTime (driftedBrownian (-ν) 1 (-m.W)) L ω = ⊤} =
      {ω | levelPassageTime (driftedBrownian (-ν) 1 (-m.W)) L ω < ⊤}ᶜ := by
    ext ω; simp [lt_top_iff_ne_top]
  have hlt_meas : MeasurableSet
      {ω | levelPassageTime (driftedBrownian (-ν) 1 (-m.W)) L ω < ⊤} :=
    measurableSet_lt (measurable_levelPassageTime
      (fun t ↦ measurable_driftedBrownian (-ν) 1
        (fun s ↦ ((m.hW.adapted s).mono (m.ℱ.le s) le_rfl).neg) t)
      (fun ω ↦ continuous_driftedBrownian (-ν) 1 (m.W_cont ω).neg) L) measurable_const
  refine ⟨hS_meas, ?_⟩
  rw [hpre, hcompl, measureReal_compl hlt_meas, probReal_univ]
  linarith

private lemma affineExpFactor_lower_of_drift_lt {w : ℝ≥0 → ℝ} {a σ : ℝ} (hσ : 0 < σ)
    {t : ℝ≥0} (hlt : -((a - σ ^ 2 / 2) / (2 * σ)) * (t : ℝ) - w t < 1 / σ) :
    Real.exp (((a - σ ^ 2 / 2) / 2) * (t : ℝ) - 1) ≤ affineExpFactorPath a σ w t := by
  have hmul : σ * (-((a - σ ^ 2 / 2) / (2 * σ)) * (t : ℝ) - w t) < σ * (1 / σ) :=
    mul_lt_mul_of_pos_left hlt hσ
  have hs1 : σ * (-((a - σ ^ 2 / 2) / (2 * σ)) * (t : ℝ) - w t) =
      -((a - σ ^ 2 / 2) / 2) * (t : ℝ) - σ * w t := by
    field_simp [hσ.ne']
  have hs2 : σ * (1 / σ) = 1 := mul_one_div_cancel hσ.ne'
  rw [affineExpFactorPath_apply]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma integral_inv_affineExpFactor_le {w : ℝ≥0 → ℝ} (hw : Continuous w)
    {a σ μ_eff : ℝ} (hμ : 0 < μ_eff)
    (hlow : ∀ t : ℝ≥0, Real.exp ((μ_eff / 2) * (t : ℝ) - 1) ≤ affineExpFactorPath a σ w t)
    (t : ℝ≥0) :
    ∫ r in (0 : ℝ)..(t : ℝ), (affineExpFactorPath a σ w r.toNNReal)⁻¹ ≤ 2 * Real.exp 1 / μ_eff := by
  have hcont_inv : Continuous (fun r : ℝ ↦ (affineExpFactorPath a σ w r.toNNReal)⁻¹) :=
    Continuous.inv₀ ((continuous_affineExpFactorPath a σ hw).comp continuous_real_toNNReal)
      fun r ↦ (affineExpFactorPath_pos a σ w r.toNNReal).ne'
  have hcont_ub : Continuous (fun r : ℝ ↦ Real.exp 1 * Real.exp (-(μ_eff / 2) * r)) := by
    fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := volume) t.coe_nonneg
    (hcont_inv.intervalIntegrable 0 (t : ℝ)) (hcont_ub.intervalIntegrable 0 (t : ℝ))
    fun r hr ↦ by
      have hbd := hlow r.toNNReal
      rw [Real.coe_toNNReal r hr.1] at hbd
      have hinv := inv_anti₀ (Real.exp_pos _) hbd
      rwa [← Real.exp_neg, show -((μ_eff / 2) * r - 1) = 1 + -(μ_eff / 2) * r by ring,
        Real.exp_add] at hinv
  let F : ℝ → ℝ := fun r ↦ -(2 * Real.exp 1 / μ_eff) * Real.exp (-(μ_eff / 2) * r)
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) (t : ℝ),
      HasDerivAt F (Real.exp 1 * Real.exp (-(μ_eff / 2) * r)) r := fun r _ ↦ by
    have hexp := (Real.hasDerivAt_exp (-(μ_eff / 2) * r)).comp r
      ((hasDerivAt_id r).const_mul (-(μ_eff / 2)))
    refine (hexp.const_mul (-(2 * Real.exp 1 / μ_eff))).congr_deriv ?_
    field_simp [hμ.ne']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_ub.intervalIntegrable 0 (t : ℝ))
  rw [hftc] at hmono
  have hpos_exp : 0 < Real.exp (-(μ_eff / 2) * (t : ℝ)) := Real.exp_pos _
  have hF0 : F 0 = -(2 * Real.exp 1 / μ_eff) := by simp [F]
  have hFt : F (t : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hpos_exp.le
  linarith

private lemma affineDiffusionPath_div_affineExpFactor {a c σ u : ℝ} {w : ℝ≥0 → ℝ}
    (hw : Continuous w) (τ s : ℝ≥0) :
    affineDiffusionPath a c σ u (shiftW τ w) s / affineExpFactorPath a σ w (τ + s) =
      u / affineExpFactorPath a σ w τ +
        c * ∫ r in (τ : ℝ)..((τ + s : ℝ≥0) : ℝ), (affineExpFactorPath a σ w r.toNNReal)⁻¹ := by
  have hcont : Continuous (fun r : ℝ ↦ (affineExpFactorPath a σ w r.toNNReal)⁻¹) :=
    Continuous.inv₀ ((continuous_affineExpFactorPath a σ hw).comp continuous_real_toNNReal)
      fun r ↦ (affineExpFactorPath_pos a σ w r.toNNReal).ne'
  have hcomp : ∫ r in (τ : ℝ)..((τ + s : ℝ≥0) : ℝ),
      (affineExpFactorPath a σ w r.toNNReal)⁻¹ =
      (affineExpFactorPath a σ w τ)⁻¹ *
        ∫ r in (0 : ℝ)..(s : ℝ), (affineExpFactorPath a σ (shiftW τ w) r.toNNReal)⁻¹ := by
    have hshift : ∫ r in (τ : ℝ)..((τ + s : ℝ≥0) : ℝ),
        (affineExpFactorPath a σ w r.toNNReal)⁻¹ =
        ∫ r in (0 : ℝ)..(s : ℝ), (affineExpFactorPath a σ w ((τ : ℝ) + r).toNNReal)⁻¹ := by
      rw [NNReal.coe_add]
      simpa [zero_add] using (intervalIntegral.integral_comp_add_left
        (fun r ↦ (affineExpFactorPath a σ w r.toNNReal)⁻¹) (τ : ℝ) (a := 0) (b := (s : ℝ))).symm
    rw [hshift, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le s.coe_nonneg] at hr
    rw [Real.toNNReal_add τ.coe_nonneg hr.1, Real.toNNReal_coe,
      affineExpFactorPath_add_shift, mul_inv]
  have hEτ : affineExpFactorPath a σ w τ ≠ 0 := (affineExpFactorPath_pos a σ w τ).ne'
  have hEs : affineExpFactorPath a σ (shiftW τ w) s ≠ 0 :=
    (affineExpFactorPath_pos a σ (shiftW τ w) s).ne'
  rw [affineDiffusionPath_apply, affineExpFactorPath_add_shift, hcomp]
  field_simp [hEτ, hEs]

private lemma capitalPath_pos_of_uniform_asset_bounds {E : Type*} [Fintype E] [DecidableEq E]
    (env : RegimeEnv E) (i : E) {w : ℝ≥0 → ℝ} (hw : Continuous w) (hw0 : w 0 = 0)
    (waits : ℕ → E → ℝ) (marks : ℕ → E → Sum E ℝ)
    {a₀ σ₀ μ_eff C B B_tot : ℝ} (hμ_pos : 0 < μ_eff)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hB_tot : 0 ≤ B_tot)
    (ha_eq : ∀ j, env.a j = a₀) (hσ_eq : ∀ j, env.sigma j = σ₀) (hc_bd : ∀ j, |env.c j| ≤ C)
    (hE_low : ∀ t : ℝ≥0, Real.exp ((μ_eff / 2) * (t : ℝ) - 1) ≤ affineExpFactorPath a₀ σ₀ w t)
    (hnonexp : Tendsto (fun n ↦ (clockRec i waits marks n).2) atTop atTop)
    (hjump_bd : ∀ n, match marks n (clockRec i waits marks n).1 with
      | Sum.inl _ => True | Sum.inr z => -B ≤ z)
    (B_bound : ℕ → ℝ)
    (hB_step : ∀ n, B / affineExpFactorPath a₀ σ₀ w (clockRec i waits marks (n + 1)).2 ≤ B_bound n)
    (hB_sum : ∀ n, ∑ k ∈ Finset.range n, B_bound k ≤ B_tot) :
    let u₀ := C * (2 * Real.exp 1 / μ_eff) + B_tot + 1
    0 < u₀ ∧ ∀ t : ℝ≥0, 0 < capitalPath env i u₀ w waits marks t := by
  let u₀ := C * (2 * Real.exp 1 / μ_eff) + B_tot + 1
  have hu₀_pos : 0 < u₀ := by positivity
  refine ⟨hu₀_pos, fun t ↦ ?_⟩
  let E_path : ℝ≥0 → ℝ := affineExpFactorPath a₀ σ₀ w
  let τ : ℕ → ℝ≥0 := fun n ↦ (stepRec env i u₀ w waits marks n).2.1
  let U : ℕ → ℝ := fun n ↦ (stepRec env i u₀ w waits marks n).2.2.2
  let reg : ℕ → E := fun n ↦ (stepRec env i u₀ w waits marks n).1
  have hτ_clk : ∀ n, τ n = (clockRec i waits marks n).2 := fun n ↦
    congrArg Prod.snd (stepRec_fst_snd_eq_clockRec env i u₀ w waits marks n)
  have hreg_clk : ∀ n, reg n = (clockRec i waits marks n).1 := fun n ↦
    congrArg Prod.fst (stepRec_fst_snd_eq_clockRec env i u₀ w waits marks n)
  have hcont_inv : Continuous (fun r : ℝ ↦ (E_path r.toNNReal)⁻¹) :=
    Continuous.inv₀ ((continuous_affineExpFactorPath a₀ σ₀ hw).comp continuous_real_toNNReal)
      fun r ↦ (affineExpFactorPath_pos a₀ σ₀ w r.toNNReal).ne'
  have hint_pos : ∀ s₁ s₂ : ℝ≥0, s₁ ≤ s₂ →
      0 ≤ ∫ r in (s₁ : ℝ)..(s₂ : ℝ), (E_path r.toNNReal)⁻¹ := fun s₁ s₂ hs ↦
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hs) fun r _ ↦
      inv_nonneg.mpr (affineExpFactorPath_pos a₀ σ₀ w r.toNNReal).le
  have hU_ind : ∀ n : ℕ,
      u₀ - C * (∫ r in (0 : ℝ)..(τ n : ℝ), (E_path r.toNNReal)⁻¹) -
          ∑ k ∈ Finset.range n, B_bound k ≤ U n / E_path (τ n) := by
    intro n; induction n with
    | zero => simp [U, τ, E_path, stepRec_zero, affineExpFactorPath_apply, hw0]
    | succ n ih =>
      have hτ_le : τ n ≤ τ (n + 1) := stepRec_mono_time env i u₀ w waits marks (Nat.le_succ n)
      have hτ_succ : τ (n + 1) = τ n + (waits n (reg n)).toNNReal := by
        dsimp only [τ, reg]; rw [stepRec_succ, stepNext_def]
      let y := affineDiffusionPath a₀ (env.c (reg n)) σ₀ (U n) (shiftW (τ n) w)
        (waits n (reg n)).toNNReal
      have hy_div : y / E_path (τ (n + 1)) = U n / E_path (τ n) +
          env.c (reg n) * (∫ r in (τ n : ℝ)..(τ (n + 1) : ℝ), (E_path r.toNNReal)⁻¹) := by
        rw [hτ_succ]
        exact affineDiffusionPath_div_affineExpFactor hw (τ n) (waits n (reg n)).toNNReal
      have hstep_U : y - B ≤ U (n + 1) := by
        have hy_orig : affineDiffusionPath (env.a (reg n)) (env.c (reg n)) (env.sigma (reg n))
            (U n) (shiftW (τ n) w) (waits n (reg n)).toNNReal = y := by
          rw [ha_eq, hσ_eq]
        have hmk := hjump_bd n
        rw [← hreg_clk n] at hmk
        dsimp only [U]
        rw [stepRec_succ, stepNext_def]; dsimp only
        change y - B ≤ match marks n (reg n) with | Sum.inl _ => _ | Sum.inr z => _ + z
        cases hcase : marks n (reg n) with
        | inl j => dsimp only; rw [hy_orig]; linarith
        | inr z =>
          rw [hcase] at hmk; dsimp only; rw [hy_orig]; linarith
      have hE_pos : 0 < E_path (τ (n + 1)) := affineExpFactorPath_pos a₀ σ₀ w (τ (n + 1))
      have hU_div : y / E_path (τ (n + 1)) - B / E_path (τ (n + 1)) ≤
          U (n + 1) / E_path (τ (n + 1)) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right hstep_U hE_pos.le
      have hc_lo : -C ≤ env.c (reg n) := (abs_le.mp (hc_bd (reg n))).1
      have hmul_c : -C * (∫ r in (τ n : ℝ)..(τ (n + 1) : ℝ), (E_path r.toNNReal)⁻¹) ≤
          env.c (reg n) * (∫ r in (τ n : ℝ)..(τ (n + 1) : ℝ), (E_path r.toNNReal)⁻¹) :=
        mul_le_mul_of_nonneg_right hc_lo (hint_pos _ _ hτ_le)
      have hsplit : (∫ r in (0 : ℝ)..(τ (n + 1) : ℝ), (E_path r.toNNReal)⁻¹) =
          (∫ r in (0 : ℝ)..(τ n : ℝ), (E_path r.toNNReal)⁻¹) +
          (∫ r in (τ n : ℝ)..(τ (n + 1) : ℝ), (E_path r.toNNReal)⁻¹) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont_inv.intervalIntegrable _ _) (hcont_inv.intervalIntegrable _ _)).symm
      have hC_split : C * (∫ r in (0 : ℝ)..(τ (n + 1) : ℝ), (E_path r.toNNReal)⁻¹) =
          C * (∫ r in (0 : ℝ)..(τ n : ℝ), (E_path r.toNNReal)⁻¹) +
          C * (∫ r in (τ n : ℝ)..(τ (n + 1) : ℝ), (E_path r.toNNReal)⁻¹) := by
        rw [hsplit, mul_add]
      have hB_bd : B / E_path (τ (n + 1)) ≤ B_bound n := by
        rw [hτ_clk]; exact hB_step n
      change u₀ - C * (∫ r in (0 : ℝ)..(τ (n + 1) : ℝ), (E_path r.toNNReal)⁻¹) -
          ∑ k ∈ Finset.range (n + 1), B_bound k ≤ U (n + 1) / E_path (τ (n + 1))
      rw [hC_split, Finset.sum_range_succ]
      linarith
  classical
  have hex' : ∃ n : ℕ, t < τ (n + 1) := by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hnonexp (t + 1)
    exact ⟨N, by rw [hτ_clk]; exact lt_of_lt_of_le (lt_add_one t) (hN (N + 1) (Nat.le_succ N))⟩
  let k := Nat.find hex'
  have hle_t : τ k ≤ t := by
    cases hk0 : k with
    | zero => simp [τ, stepRec_zero]
    | succ m => exact not_lt.mp (Nat.find_min hex' (m := m) (by omega))
  have hlt_t : t < τ (k + 1) := Nat.find_spec hex'
  have hk : stepIdx env i w waits marks t = some k :=
    (stepIdx_eq_some_iff env i u₀ w waits marks t k).mpr ⟨hle_t, hlt_t⟩
  have hcap_eq : capitalPath env i u₀ w waits marks t =
      affineDiffusionPath a₀ (env.c (reg k)) σ₀ (U k) (shiftW (τ k) w) (t - τ k) := by
    rw [capitalPath_def, hk]; dsimp only
    rw [ha_eq, hσ_eq]
  have ht_add : τ k + (t - τ k) = t := add_tsub_cancel_of_le hle_t
  have hcap_div : capitalPath env i u₀ w waits marks t / E_path t =
      U k / E_path (τ k) +
        env.c (reg k) * (∫ r in (τ k : ℝ)..(t : ℝ), (E_path r.toNNReal)⁻¹) := by
    rw [hcap_eq]
    have h1 := affineDiffusionPath_div_affineExpFactor (a := a₀) (c := env.c (reg k))
      (σ := σ₀) (u := U k) hw (τ k) (t - τ k)
    rwa [ht_add] at h1
  have hc_lo : -C ≤ env.c (reg k) := (abs_le.mp (hc_bd (reg k))).1
  have hmul_c : -C * (∫ r in (τ k : ℝ)..(t : ℝ), (E_path r.toNNReal)⁻¹) ≤
      env.c (reg k) * (∫ r in (τ k : ℝ)..(t : ℝ), (E_path r.toNNReal)⁻¹) :=
    mul_le_mul_of_nonneg_right hc_lo (hint_pos _ _ hle_t)
  have hsplit : (∫ r in (0 : ℝ)..(t : ℝ), (E_path r.toNNReal)⁻¹) =
      (∫ r in (0 : ℝ)..(τ k : ℝ), (E_path r.toNNReal)⁻¹) +
      (∫ r in (τ k : ℝ)..(t : ℝ), (E_path r.toNNReal)⁻¹) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_inv.intervalIntegrable _ _) (hcont_inv.intervalIntegrable _ _)).symm
  have hint_ub : (∫ r in (0 : ℝ)..(t : ℝ), (E_path r.toNNReal)⁻¹) ≤ 2 * Real.exp 1 / μ_eff :=
    integral_inv_affineExpFactor_le hw hμ_pos hE_low t
  have hdiv_ge1 : 1 ≤ capitalPath env i u₀ w waits marks t / E_path t := by
    have h1 := hU_ind k
    have hB_k := hB_sum k
    have hC_int : C * (∫ r in (0 : ℝ)..(τ k : ℝ), (E_path r.toNNReal)⁻¹) +
        C * (∫ r in (τ k : ℝ)..(t : ℝ), (E_path r.toNNReal)⁻¹) ≤
        C * (2 * Real.exp 1 / μ_eff) := by
      rw [← mul_add, ← hsplit]
      exact mul_le_mul_of_nonneg_left hint_ub hC
    have hu₀_eq : u₀ = C * (2 * Real.exp 1 / μ_eff) + B_tot + 1 := rfl
    linarith
  exact lt_of_lt_of_le (affineExpFactorPath_pos a₀ σ₀ w t)
    ((one_mul _).symm.trans_le ((le_div_iff₀ (affineExpFactorPath_pos a₀ σ₀ w t)).mp hdiv_ge1))

private lemma probReal_wait_linear_lower {E Ω : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]
    (m : RandomEnvModel E Ω) (i : E) :
    let α := totalEventRate m.env i
    let S_wait : Set (SeqSpace E) :=
      {s | ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) / (8 * α) ≤ ∑ j ∈ Finset.range (k + 1), (s j).1 i}
    MeasurableSet S_wait ∧ 2 / 5 ≤ m.P.real ((stepSeq m) ⁻¹' S_wait) := by
  have : IsProbabilityMeasure m.P := m.isProb
  let α := totalEventRate m.env i
  have hα : 0 < α := totalEventRate_pos m.env i
  let T : ℕ → Ω → ℝ := fun j ω ↦ m.stepWait j i ω
  have hT_meas : ∀ j, Measurable (T j) := fun j ↦ m.measurable_stepWait j i
  have hT_law : ∀ j, HasLaw (T j) (expMeasure α) m.P := fun j ↦ m.hasLaw_stepWait j i
  have hT_indep : iIndepFun T m.P := by
    have hev : T = fun j ω ↦ ((fun r ↦ m.stepWait j r ω, fun r ↦ m.stepMark j r ω)).1 i := rfl
    rw [hev]
    exact m.iIndepFun_step.comp (fun j x ↦ x.1 i)
      fun j ↦ (measurable_pi_apply i).comp measurable_fst
  let S_wait : Set (SeqSpace E) :=
    {s | ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) / (8 * α) ≤ ∑ j ∈ Finset.range (k + 1), (s j).1 i}
  have hS_meas : MeasurableSet S_wait := by
    have heq : S_wait = ⋂ k : ℕ,
        {s : SeqSpace E | ((k + 1 : ℕ) : ℝ) / (8 * α) ≤ ∑ j ∈ Finset.range (k + 1), (s j).1 i} := by
      ext s; simp [S_wait]
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ measurableSet_le measurable_const
      (Finset.measurable_sum _ fun j _ ↦
        (measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply j)))
  have hmgf_negT : ∀ j, mgf (-T j) m.P (7 * α) = 1 / 8 := fun j ↦ by
    rw [mgf]
    have hcomp_eq : (fun ω ↦ Real.exp ((7 * α) * (-T j) ω)) =
        (fun x : ℝ ↦ Real.exp ((-7 * α) * x)) ∘ T j := by
      ext ω; simp [Function.comp_apply]
    rw [hcomp_eq, (hT_law j).integral_comp (by fun_prop)]
    have hmgf_val := TauCeti.Probability.mgf_id_expMeasure (r := α) (t := -7 * α) hα (by linarith)
    rw [mgf] at hmgf_val
    simp only [id_eq] at hmgf_val
    rw [hmgf_val]
    field_simp [hα.ne']; ring
  let E_k : ℕ → Set Ω := fun k ↦
    {ω | ∑ j ∈ Finset.range (k + 1), T j ω < ((k + 1 : ℕ) : ℝ) / (8 * α)}
  have hE_bd : ∀ k : ℕ, m.P.real (E_k k) ≤ (3 / 8 : ℝ) ^ (k + 1) := fun k ↦ by
    let S_sum : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range (k + 1), T j ω
    have hsub : E_k k ⊆ {ω | -((k + 1 : ℕ) : ℝ) / (8 * α) ≤ (-S_sum) ω} := fun ω hω ↦ by
      change ∑ j ∈ Finset.range (k + 1), T j ω < ((k + 1 : ℕ) : ℝ) / (8 * α) at hω
      simp only [mem_ofPred_eq, Pi.neg_apply, S_sum]
      rw [neg_div]
      exact neg_le_neg hω.le
    have hS_int : Integrable (fun ω ↦ Real.exp ((7 * α) * (-S_sum ω))) m.P := by
      have hae_pos : ∀ᵐ ω ∂m.P, ∀ j ∈ Finset.range (k + 1), 0 < T j ω :=
        ae_ball_iff (Finset.countable_toSet _) |>.mpr fun j _ ↦
          TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hT_law j)
      have hmeas_S : Measurable S_sum := Finset.measurable_sum _ fun j _ ↦ hT_meas j
      have hmeas : Measurable (fun ω ↦ Real.exp ((7 * α) * (-S_sum ω))) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul hmeas_S.neg)
      refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (hae_pos.mono fun ω hω ↦ ?_)
      have hnn : 0 ≤ S_sum ω := Finset.sum_nonneg fun j hj ↦ (hω j hj).le
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hnn)
    have hmarkov := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := m.P) (X := -S_sum)
      (-((k + 1 : ℕ) : ℝ) / (8 * α)) (by positivity : 0 ≤ 7 * α) hS_int
    have hneg_sum : -S_sum = ∑ j ∈ Finset.range (k + 1), (-T j) := by
      ext ω; simp [S_sum, Finset.sum_neg_distrib]
    have hind_neg : iIndepFun (fun j ↦ -T j) m.P :=
      hT_indep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg
    have hmgf_sum : mgf (-S_sum) m.P (7 * α) = (1 / 8 : ℝ) ^ (k + 1) := by
      rw [hneg_sum, hind_neg.mgf_sum (fun j ↦ (hT_meas j).neg)]
      simp [hmgf_negT]
    have hexp_eq : Real.exp (-(7 * α) * (-((k + 1 : ℕ) : ℝ) / (8 * α))) =
        Real.exp (7 / 8 : ℝ) ^ (k + 1) := by
      rw [← Real.exp_nat_mul]; congr 1
      field_simp [hα.ne']
    have hexp3 : Real.exp (7 / 8 : ℝ) / 8 ≤ 3 / 8 := by
      have h1 : Real.exp (7 / 8 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      linarith [Real.exp_one_lt_d9]
    calc m.P.real (E_k k)
        ≤ m.P.real {ω | -((k + 1 : ℕ) : ℝ) / (8 * α) ≤ (-S_sum) ω} := measureReal_mono hsub
      _ ≤ Real.exp (-(7 * α) * (-((k + 1 : ℕ) : ℝ) / (8 * α))) * mgf (-S_sum) m.P (7 * α) :=
          hmarkov
      _ = (Real.exp (7 / 8 : ℝ) / 8) ^ (k + 1) := by
          rw [hmgf_sum, hexp_eq, div_eq_mul_inv, ← mul_pow, mul_one_div]
      _ ≤ (3 / 8 : ℝ) ^ (k + 1) := pow_le_pow_left₀ (by positivity) hexp3 _
  have hcompl : ((stepSeq m) ⁻¹' S_wait)ᶜ = ⋃ k : ℕ, E_k k := by
    ext ω; simp [S_wait, E_k, T, stepSeq_def]
  have hunion_le : m.P ((stepSeq m) ⁻¹' S_wait)ᶜ ≤ ENNReal.ofReal (3 / 5 : ℝ) := by
    rw [hcompl]
    calc m.P (⋃ k : ℕ, E_k k)
        ≤ ∑' k : ℕ, m.P (E_k k) := measure_iUnion_le E_k
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((3 / 8 : ℝ) ^ (k + 1)) := by
          refine tsum_le_tsum fun k ↦ ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top m.P (E_k k)), ← measureReal_def]
          exact ENNReal.ofReal_le_ofReal (hE_bd k)
      _ = ∑' k : ℕ, (ENNReal.ofReal (3 / 8 : ℝ)) ^ (k + 1) := by
          congr 1; funext k; rw [← ENNReal.ofReal_pow (by positivity)]
      _ = ENNReal.ofReal (3 / 8 : ℝ) * (1 - ENNReal.ofReal (3 / 8 : ℝ))⁻¹ :=
          ENNReal.tsum_geometric_add_one _
      _ = ENNReal.ofReal (3 / 5 : ℝ) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num),
            ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have hpre_meas : MeasurableSet ((stepSeq m) ⁻¹' S_wait) := hS_meas.preimage (measurable_stepSeq m)
  have hcompl_real : m.P.real ((stepSeq m) ⁻¹' S_wait)ᶜ ≤ 3 / 5 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hunion_le).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  rw [measureReal_compl hpre_meas, probReal_univ] at hcompl_real
  exact ⟨hS_meas, by linarith⟩

/-- Sharp Section 2 scalar non-triviality sufficiency: in a single-regime (`[Subsingleton E]`)
model with `σ_i² / 2 < a_i` and jump distribution bounded below (`F_i((-∞, -B)) = 0` for some
`B ≥ 0`), there exists `u₀ > 0` with strictly positive survival probability `Φ_i(u₀) > 0`. -/
theorem scalar_nontrivial_of_bdd_below {E Ω : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω] [Subsingleton E]
    (m : RandomEnvModel E Ω) (i : E) (hdrift : m.env.sigma i ^ 2 / 2 < m.env.a i)
    (hbdd : ∃ B : ℝ, 0 ≤ B ∧ m.env.jumpDist i (Iio (-B)) = 0) :
    ∃ u₀ > 0, 0 < m.survivalProb i u₀ := by
  have : IsProbabilityMeasure m.P := m.isProb
  rcases hbdd with ⟨B, hB, hF_null⟩
  let a := m.env.a i
  let σ := m.env.sigma i
  have hσ : 0 < σ := m.env.sigma_pos i
  let μ_eff := a - σ ^ 2 / 2
  have hμ : 0 < μ_eff := by dsimp [μ_eff, a, σ]; linarith
  let ν := μ_eff / (2 * σ)
  let L := 1 / σ
  have hν : 0 < ν := by positivity
  have hL : 0 < L := by positivity
  let α := totalEventRate m.env i
  have hα : 0 < α := totalEventRate_pos m.env i
  obtain ⟨hS_W_meas, hW_pos⟩ := probReal_driftedNeg_never_hits m hν hL
  obtain ⟨hS_wait_meas, hwait_pos⟩ := probReal_wait_linear_lower m i
  let S_W : Set C(ℝ≥0, ℝ) :=
    {γ | levelPassageTime (driftedBrownian (-ν) 1 (fun t (γ' : C(ℝ≥0, ℝ)) ↦ -γ' t)) L γ = ⊤}
  let S_wait : Set (SeqSpace E) :=
    {s | ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) / (8 * α) ≤ ∑ j ∈ Finset.range (k + 1), (s j).1 i}
  let A_W := (continuousPath m.W_cont) ⁻¹' S_W
  let A_wait := (stepSeq m) ⁻¹' S_wait
  have hstep_eq : (fun ω n ↦ (fun j ↦ m.stepWait n j ω, fun j ↦ m.stepMark n j ω)) =
      stepSeq m := funext fun ω ↦ (stepSeq_def m ω).symm
  have hind : IndepFun (continuousPath m.W_cont) (stepSeq m) m.P :=
    indep_of_indep_of_le (hstep_eq ▸ m.indepFun_W_step) (comap_continuousPath_le' m.W_cont) le_rfl
  have hinter_pos : 0 < m.P.real (A_W ∩ A_wait) := by
    rw [measureReal_def, hind.measure_inter_preimage_eq_mul S_W S_wait hS_W_meas hS_wait_meas,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    exact mul_pos hW_pos (lt_of_lt_of_le (by norm_num) hwait_pos)
  have hae_pos_wait : ∀ᵐ ω ∂m.P, ∀ k : ℕ, 0 < m.stepWait k i ω :=
    ae_all_iff.mpr fun k ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (m.hasLaw_stepWait k i)
  have hae_jump : ∀ᵐ ω ∂m.P,
      ∀ k : ℕ, ∀ z : ℝ, m.stepMark k i ω = Sum.inr z → -B ≤ z := by
    refine ae_all_iff.mpr fun k ↦ ?_
    have hset_null : m.P ((m.stepMark k i) ⁻¹' (Sum.inr '' Iio (-B))) = 0 := by
      have hm_inr : MeasurableSet (Sum.inr '' Iio (-B) : Set (Sum E ℝ)) :=
        measurableSet_inr_image.mpr measurableSet_Iio
      rw [← Measure.map_apply (m.measurable_stepMark k i) hm_inr,
        (m.hasLaw_stepMark k i).map_eq, markMeasure_def, add_apply]
      have hsum0 : (∑ j ∈ Finset.univ.erase i,
          ENNReal.ofReal (m.env.qMatrix i j / totalEventRate m.env i) •
            Measure.dirac (Sum.inl j)) (Sum.inr '' Iio (-B)) = 0 := by
        have her : Finset.univ.erase i = ∅ :=
          Finset.eq_empty_of_forall_notMem fun j hj ↦
            (Finset.ne_of_mem_erase hj) (Subsingleton.elim j i)
        rw [her, Finset.sum_empty]; simp
      have hpre_inr : (Sum.inr : ℝ → Sum E ℝ) ⁻¹' (Sum.inr '' Iio (-B)) = Iio (-B) := by
        ext z; simp
      rw [hsum0, zero_add, smul_apply, smul_eq_mul, Measure.map_apply measurable_inr hm_inr,
        hpre_inr, hF_null, mul_zero]
    have hae : ∀ᵐ ω ∂m.P, ω ∉ (m.stepMark k i) ⁻¹' (Sum.inr '' Iio (-B)) :=
      compl_mem_ae_iff.mpr hset_null
    exact hae.mono fun ω hω z hz ↦ by
      by_contra hlt; push Not at hlt; exact hω ⟨z, hlt, hz.symm⟩
  let A_full := {ω | (∀ k : ℕ, 0 < m.stepWait k i ω) ∧
    (∀ k : ℕ, ∀ z : ℝ, m.stepMark k i ω = Sum.inr z → -B ≤ z)}
  have hfull_ae : ∀ᵐ ω ∂m.P, ω ∈ A_full := hae_pos_wait.and hae_jump
  let q := Real.exp (-(μ_eff / (16 * α)))
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  let B_tot := B * Real.exp 1 / (1 - q)
  let u₀ := |m.env.c i| * (2 * Real.exp 1 / μ_eff) + B_tot + 1
  have hu₀_pos : 0 < u₀ := by positivity
  refine ⟨u₀, hu₀_pos, ?_⟩
  have hsub : A_W ∩ A_wait ∩ A_full ⊆ {ω | m.ruinTime i u₀ ω = ⊤} := by
    rintro ω ⟨⟨hWω, hwaitω⟩, hposω, hjmpω⟩
    dsimp only [mem_ofPred_eq]; rw [m.ruinTime_eq_top_iff]
    let waits : ℕ → E → ℝ := fun k j ↦ m.stepWait k j ω
    let marks : ℕ → E → Sum E ℝ := fun k j ↦ m.stepMark k j ω
    have hτ_eq : ∀ n : ℕ,
        ((clockRec i waits marks n).2 : ℝ) = ∑ k ∈ Finset.range n, m.stepWait k i ω := fun n ↦ by
      induction n with
      | zero => simp [clockRec_zero]
      | succ n ih =>
        rw [clockRec_succ, clockNext_def, NNReal.coe_add, ih, Finset.sum_range_succ,
          Subsingleton.elim (clockRec i waits marks n).1 i,
          Real.coe_toNNReal _ (hposω n).le]
    have hτ_lb : ∀ n : ℕ, (n : ℝ) / (8 * α) ≤ ((clockRec i waits marks n).2 : ℝ) := fun n ↦ by
      cases n with
      | zero => simp [clockRec_zero]
      | succ k =>
        rw [hτ_eq (k + 1)]
        have hk := hwaitω k
        simpa only [A_wait, S_wait, mem_preimage, mem_ofPred_eq, stepSeq_def] using hk
    have hnonexp : Tendsto (fun n ↦ (clockRec i waits marks n).2) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b ↦ ?_
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp
        (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity : 0 < 8 * α)) (b : ℝ)
      exact ⟨N, fun n hn ↦ NNReal.coe_le_coe.mp ((hN n hn).trans (hτ_lb n))⟩
    have hE_low : ∀ t : ℝ≥0,
        Real.exp ((μ_eff / 2) * (t : ℝ) - 1) ≤ affineExpFactorPath a σ (m.W · ω) t := fun t ↦ by
      refine affineExpFactor_lower_of_drift_lt hσ ?_
      have htop := hittingAfter_eq_top_iff.mp hWω t bot_le
      simp only [driftedBrownian_apply, continuousPath_apply, one_mul, mem_Ici, not_le] at htop
      dsimp only [ν, μ_eff, L] at htop
      linarith
    let B_bound : ℕ → ℝ := fun k ↦ B * Real.exp 1 * q ^ (k + 1)
    have hB_step : ∀ k : ℕ,
        B / affineExpFactorPath a σ (m.W · ω) (clockRec i waits marks (k + 1)).2 ≤ B_bound k := by
      intro k
      have hE_k := hE_low (clockRec i waits marks (k + 1)).2
      have hτ_k := hτ_lb (k + 1)
      have harg : (μ_eff / 2) * ((k + 1 : ℕ) : ℝ) / (8 * α) - 1 ≤
          (μ_eff / 2) * ((clockRec i waits marks (k + 1)).2 : ℝ) - 1 := by
        have hm := mul_le_mul_of_nonneg_left hτ_k (by positivity : 0 ≤ μ_eff / 2)
        rw [← mul_div_assoc] at hm
        linarith
      have hpow_eq : Real.exp 1 * q ^ (k + 1) =
          (Real.exp ((μ_eff / 2) * ((k + 1 : ℕ) : ℝ) / (8 * α) - 1))⁻¹ := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      calc B / affineExpFactorPath a σ (m.W · ω) (clockRec i waits marks (k + 1)).2
          ≤ B * (Real.exp ((μ_eff / 2) * ((clockRec i waits marks (k + 1)).2 : ℝ) - 1))⁻¹ := by
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) hE_k) hB
        _ ≤ B * (Real.exp ((μ_eff / 2) * ((k + 1 : ℕ) : ℝ) / (8 * α) - 1))⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr harg)) hB
        _ = B_bound k := by rw [← hpow_eq]; dsimp [B_bound]; ring
    have hB_sum : ∀ n : ℕ, ∑ k ∈ Finset.range n, B_bound k ≤ B_tot := fun n ↦ by
      have hgeom : ∑ k ∈ Finset.range n, q ^ (k + 1) ≤ 1 / (1 - q) := by
        have hle : ∑ k ∈ Finset.range n, q ^ (k + 1) ≤ ∑ k ∈ Finset.range n, q ^ k :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_of_le_one hq_nn hq_lt1.le (Nat.le_succ k)
        have hsum_eq : ∑ k ∈ Finset.range n, q ^ k = (1 - q ^ n) / (1 - q) := by
          have h1 : 1 - q ≠ 0 := sub_ne_zero.mpr hq_lt1.ne'
          have h2 : q - 1 ≠ 0 := sub_ne_zero.mpr hq_lt1.ne
          rw [geom_sum_eq hq_lt1.ne n]; field_simp [h1, h2]; ring
        have hle1 : (1 - q ^ n) / (1 - q) ≤ 1 / (1 - q) :=
          div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq_nn n)) (sub_nonneg.mpr hq_lt1.le)
        exact hle.trans (hsum_eq.le.trans hle1)
      calc ∑ k ∈ Finset.range n, B_bound k
          = B * Real.exp 1 * ∑ k ∈ Finset.range n, q ^ (k + 1) := by
            simp [B_bound, Finset.mul_sum, mul_assoc]
        _ ≤ B * Real.exp 1 * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = B_tot := by dsimp [B_tot]; ring
    have hcap := (capitalPath_pos_of_uniform_asset_bounds m.env i (m.W_cont ω) (m.W_zero ω)
      waits marks hμ (abs_nonneg _) hB (by positivity)
      (fun j ↦ by rw [Subsingleton.elim j i]) (fun j ↦ by rw [Subsingleton.elim j i])
      (fun j ↦ by rw [Subsingleton.elim j i]) hE_low hnonexp
      (fun n ↦ by
        rw [Subsingleton.elim (clockRec i waits marks n).1 i]
        cases hmk : marks n i with
        | inl _ => trivial
        | inr z => exact hjmpω n z hmk)
      B_bound hB_step hB_sum).2
    intro t
    rw [m.capitalProcess_def]
    exact hcap t
  have hinter_full_pos : 0 < m.P.real (A_W ∩ A_wait ∩ A_full) := by
    have h_eq : m.P.real (A_W ∩ A_wait ∩ A_full) = m.P.real (A_W ∩ A_wait) := by
      rw [measureReal_def, measureReal_def]
      congr 1
      exact measure_congr (eventuallyEqSet_iff.mpr (hfull_ae.mono fun ω hω ↦
        ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩))
    rwa [h_eq]
  rw [m.survivalProb_apply]
  exact lt_of_lt_of_le hinter_full_pos (measureReal_mono hsub (measure_ne_top m.P _))

/-- Corollary of `scalar_nontrivial_of_bdd_below` when the jump distribution is supported on
`(0, ∞)` (`F_i((-∞, 0]) = 0`, the annuity case): `σ_i² / 2 < a_i` implies non-triviality
`∃ u₀ > 0, 0 < Φ_i(u₀)`. -/
theorem scalar_nontrivial_of_support_pos {E Ω : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω] [Subsingleton E]
    (m : RandomEnvModel E Ω) (i : E) (hdrift : m.env.sigma i ^ 2 / 2 < m.env.a i)
    (hpos : m.env.jumpDist i (Iic 0) = 0) :
    ∃ u₀ > 0, 0 < m.survivalProb i u₀ :=
  scalar_nontrivial_of_bdd_below m i hdrift
    ⟨0, le_rfl, measure_mono_null (fun _ hx ↦ le_of_lt (by simpa using mem_Iio.mp hx)) hpos⟩

end ScalarNontriviality

private lemma ae_stepMark_notMem_inr {E Ω : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]
    (m : RandomEnvModel E Ω) (k : ℕ) (i : E) {S : Set ℝ} (hS : MeasurableSet S)
    (hnull : m.env.jumpDist i S = 0) :
    ∀ᵐ ω ∂m.P, ∀ z : ℝ, m.stepMark k i ω = Sum.inr z → z ∉ S := by
  have hm_set : MeasurableSet (Sum.inr '' S : Set (E ⊕ ℝ)) := measurableSet_inr_image.mpr hS
  have hsum0 : (∑ j ∈ Finset.univ.erase i,
      ENNReal.ofReal (m.env.qMatrix i j / totalEventRate m.env i) •
        Measure.dirac (Sum.inl j)) (Sum.inr '' S) = 0 := by
    induction Finset.univ.erase i using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, add_apply, ih, add_zero, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hm_set, Set.indicator_of_notMem (by simp), mul_zero]
  have hpre : (Sum.inr : ℝ → E ⊕ ℝ) ⁻¹' (Sum.inr '' S) = S := by ext z; simp
  have hset_null : m.P ((m.stepMark k i) ⁻¹' (Sum.inr '' S)) = 0 := by
    rw [← Measure.map_apply (m.measurable_stepMark k i) hm_set,
      (m.hasLaw_stepMark k i).map_eq, markMeasure_def, add_apply, hsum0, zero_add,
      smul_apply, smul_eq_mul, Measure.map_apply measurable_inr hm_set, hpre, hnull, mul_zero]
  have hae : ∀ᵐ ω ∂m.P, ω ∉ (m.stepMark k i) ⁻¹' (Sum.inr '' S) :=
    compl_mem_ae_iff.mpr hset_null
  exact hae.mono fun ω hω z hz hzS ↦ hω ⟨z, hzS, hz.symm⟩

/-! ### 4. Heavy Negative-Jump Counterexample to Unconditional Non-Triviality -/

section Counterexample

private def counterexampleJumpDist : Measure ℝ :=
  Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) •
      Measure.dirac (-Real.exp (4 * ((k : ℝ) + 1)))

private lemma counterexampleJumpDist_sum_range (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      1 - 1 / ((N : ℝ) + 1) := by
  have hterm : ∀ k : ℕ, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := fun k ↦ by
    push_cast; field_simp; ring
  simp_rw [hterm]
  simpa using Finset.sum_range_sub' (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) N

private lemma counterexampleJumpDist_hasSum :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity) 1).mpr ?_
  simp_rw [counterexampleJumpDist_sum_range]
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma counterexampleJumpDist_tsum_eq_one :
    ∑' k : ℕ, ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
      counterexampleJumpDist_hasSum.summable,
    counterexampleJumpDist_hasSum.tsum_eq, ENNReal.ofReal_one]

private lemma isProbabilityMeasure_counterexampleJumpDist :
    IsProbabilityMeasure counterexampleJumpDist := by
  refine ⟨?_⟩
  rw [counterexampleJumpDist, Measure.sum_apply _ MeasurableSet.univ]
  simpa [smul_apply, smul_eq_mul] using counterexampleJumpDist_tsum_eq_one

private lemma counterexampleJumpDist_zero : counterexampleJumpDist {0} = 0 := by
  rw [counterexampleJumpDist, Measure.sum_apply _ (measurableSet_singleton 0)]
  simp [(Real.exp_pos _).ne']

private lemma counterexampleJumpDist_Ici_zero : counterexampleJumpDist (Ici 0) = 0 := by
  rw [counterexampleJumpDist, Measure.sum_apply _ measurableSet_Ici]
  have h0 : ∀ k : ℕ, Measure.dirac (-Real.exp (4 * ((k : ℝ) + 1))) (Ici 0) = 0 := fun k ↦ by
    rw [Measure.dirac_apply' _ measurableSet_Ici,
      Set.indicator_of_notMem (not_le.mpr (neg_lt_zero.mpr (Real.exp_pos _)))]
  simp [h0]

private lemma counterexampleJumpDist_tail_ge (m : ℕ) :
    ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤
      counterexampleJumpDist (Iic (-Real.exp (4 * ((m : ℝ) + 1)))) := by
  let r : ℕ → ℝ := fun k ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))
  have hhas : HasSum (fun j : ℕ ↦ r (j + m)) (1 / ((m : ℝ) + 1)) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by dsimp [r]; positivity) _).mpr ?_
    have hsum : ∀ N : ℕ, ∑ j ∈ Finset.range N, r (j + m) =
        1 / ((m : ℝ) + 1) - 1 / (((m + N : ℕ) : ℝ) + 1) := fun N ↦ by
      have hterm : ∀ j : ℕ, r (j + m) =
          1 / (((m + j : ℕ) : ℝ) + 1) - 1 / (((m + (j + 1) : ℕ) : ℝ) + 1) := fun j ↦ by
        dsimp [r]; push_cast; field_simp; ring
      simp_rw [hterm]
      simpa [add_zero] using Finset.sum_range_sub'
        (fun j : ℕ ↦ (1 : ℝ) / (((m + j : ℕ) : ℝ) + 1)) N
    simp_rw [hsum]
    have htend : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (((m + N : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
      have hfn : (fun N : ℕ ↦ (1 : ℝ) / (((m + N : ℕ) : ℝ) + 1)) =
          (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∘ (· + m) := by
        ext N; simp only [Function.comp_apply, Nat.cast_add]; ring
      rw [hfn]
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat m)
    simpa using tendsto_const_nhds.sub htend
  have htail_eq : ∑' j : ℕ, ENNReal.ofReal (r (j + m)) = ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by dsimp [r]; positivity) hhas.summable,
      hhas.tsum_eq]
  rw [counterexampleJumpDist, Measure.sum_apply _ measurableSet_Iic, ← htail_eq]
  let g : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (r k) *
    Measure.dirac (-Real.exp (4 * ((k : ℝ) + 1))) (Iic (-Real.exp (4 * ((m : ℝ) + 1))))
  have hle_g : ∀ j : ℕ, ENNReal.ofReal (r (j + m)) ≤ g (j + m) := fun j ↦ by
    have hdir : Measure.dirac (-Real.exp (4 * (((j + m : ℕ) : ℝ) + 1)))
        (Iic (-Real.exp (4 * ((m : ℝ) + 1)))) = 1 := by
      rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem (mem_Iic.mpr
        (neg_le_neg (Real.exp_le_exp.mpr (by push_cast; linarith))))]; rfl
    dsimp [g]; rw [hdir, mul_one]
  have hsum_g : ∑' j : ℕ, g (j + m) ≤ ∑' k : ℕ, g k :=
    tsum_comp_le_tsum_of_injective (add_left_injective m) g
  simpa [g, r, smul_apply, smul_eq_mul] using (tsum_le_tsum hle_g).trans hsum_g

private def counterexampleEnv : RegimeEnv Unit where
  qMatrix := 0
  isMarkovGenerator := Matrix.isMarkovGenerator_zero
  a _ := 1
  sigma _ := 1
  sigma_pos _ := zero_lt_one
  c _ := 0
  alpha _ := 2
  alpha_pos _ := zero_lt_two
  jumpDist _ := counterexampleJumpDist
  isProb_jumpDist _ := isProbabilityMeasure_counterexampleJumpDist
  jumpDist_zero _ := counterexampleJumpDist_zero

private lemma not_summable_ofReal_one_div_add_one :
    ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1)) = ⊤ := by
  by_contra hne
  have hbd : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1) ≤
      (∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1))).toReal := fun N ↦ by
    have hle : ENNReal.ofReal (∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1)) ≤
        ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      exact sum_le_tsum (Finset.range N)
    exact (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by positivity)).symm.trans_le
      (ENNReal.toReal_mono hne hle)
  have hsum : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hbd
  have hsum0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).mp
      (by simpa [Nat.cast_add, Nat.cast_one] using hsum)
  exact Real.not_summable_one_div_natCast hsum0

private lemma counterexample_wait_limsup_null :
    let m := canonicalRandomEnvModel counterexampleEnv
    m.P (limsup (fun n : ℕ ↦
      {p : PathSpace Unit | 2 * (n : ℝ) ≤ ∑ k ∈ Finset.range n, m.stepWait k () p}) atTop) = 0 := by
  let m := canonicalRandomEnvModel counterexampleEnv
  have : IsProbabilityMeasure m.P := m.isProb
  have hrate : totalEventRate counterexampleEnv () = 2 := by simp [counterexampleEnv]
  let T : ℕ → PathSpace Unit → ℝ := fun k p ↦ m.stepWait k () p
  have hT_meas : ∀ k, Measurable (T k) := fun k ↦ m.measurable_stepWait k ()
  have hT_law : ∀ k, HasLaw (T k) (expMeasure 2) m.P := fun k ↦ by
    have h := m.hasLaw_stepWait k ()
    rwa [canonicalRandomEnvModel_env, hrate] at h
  have hT_indep : iIndepFun T m.P := by
    have hev : T = fun k p ↦ ((fun r ↦ m.stepWait k r p, fun r ↦ m.stepMark k r p)).1 () := rfl
    rw [hev]
    exact m.iIndepFun_step.comp (fun _ x ↦ x.1 ())
      fun _ ↦ (measurable_pi_apply ()).comp measurable_fst
  refine measure_limsup_atTop_eq_zero ?_
  have hbd : ∀ n : ℕ, m.P {p | 2 * (n : ℝ) ≤ ∑ k ∈ Finset.range n, T k p} ≤
      ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := fun n ↦ by
    let S_n : PathSpace Unit → ℝ := fun p ↦ ∑ k ∈ Finset.range n, T k p
    have hT_int : ∀ k ∈ Finset.range n, Integrable (fun p ↦ Real.exp (1 * T k p)) m.P :=
      fun k _ ↦ (hT_law k).integrable_comp
        ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff (r := 2) (t := 1)
          (by norm_num)).mpr (by norm_num))
    have hS_int : Integrable (fun p ↦ Real.exp (1 * S_n p)) m.P := by
      simpa [S_n, Finset.sum_apply] using hT_indep.integrable_exp_mul_sum hT_meas hT_int
    have hmgf_T : ∀ k, mgf (T k) m.P 1 = 2 := fun k ↦ by
      rw [mgf, (by ext p; simp [Function.comp_apply] :
        (fun p ↦ Real.exp (1 * T k p)) = (fun x : ℝ ↦ Real.exp (1 * x)) ∘ T k),
        (hT_law k).integral_comp (by fun_prop)]
      have hval := TauCeti.Probability.mgf_id_expMeasure (r := 2) (t := 1) (by norm_num)
        (by norm_num)
      rw [mgf] at hval; simp only [id_eq] at hval; rw [hval]; norm_num
    have hmgf_S : mgf S_n m.P 1 = (2 : ℝ) ^ n := by
      have hS_eq : S_n = ∑ k ∈ Finset.range n, T k := by ext p; simp [S_n]
      rw [hS_eq, hT_indep.mgf_sum hT_meas]; simp [hmgf_T]
    have hmarkov : m.P.real {p | 2 * (n : ℝ) ≤ S_n p} ≤
        Real.exp (-(1 * (2 * (n : ℝ)))) * mgf S_n m.P 1 := by
      simpa using ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := m.P) (X := S_n)
        (2 * (n : ℝ)) zero_le_one hS_int
    have hexp3 : 2 * Real.exp (-2) ≤ 2 / 3 := by
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      rw [Real.exp_neg]
      have hinv : (Real.exp 2)⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
      linarith
    have hreal : m.P.real {p | 2 * (n : ℝ) ≤ S_n p} ≤ (2 / 3 : ℝ) ^ n := by
      have hexp_n : Real.exp (-(1 * (2 * (n : ℝ)))) = (Real.exp (-2)) ^ n := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      calc m.P.real {p | 2 * (n : ℝ) ≤ S_n p}
          ≤ Real.exp (-(1 * (2 * (n : ℝ)))) * mgf S_n m.P 1 := hmarkov
        _ = (2 * Real.exp (-2)) ^ n := by
            rw [hmgf_S, hexp_n, mul_comm _ ((2 : ℝ) ^ n), ← mul_pow]
        _ ≤ (2 / 3 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hexp3 n
    rw [← ENNReal.ofReal_toReal (measure_ne_top m.P _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsum : Summable (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  exact ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (tsum_le_tsum hbd)

private lemma probReal_brownian_exit_bound {Ω : Type*} [MeasurableSpace Ω]
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsBrownianReal W P) (n : ℕ) :
    P.real {p | ∃ s : ℝ≥0, s ≤ (2 * (n + 1) : ℕ) ∧ ((n + 1 : ℕ) : ℝ) < |W s p|} ≤
      4 * (4 / 5 : ℝ) ^ (n + 1) := by
  have hle := hB.probReal_exit_Icc_le_four_mul_exp (a := ((n + 1 : ℕ) : ℝ))
    (by positivity) (h := ((2 * (n + 1) : ℕ) : ℝ≥0)) (by positivity)
  have hexp45 : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
    have h54 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h54).trans_eq (by norm_num)
  have hpow_eq :
      Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) / (2 * (((2 * (n + 1) : ℕ) : ℝ≥0) : ℝ))) =
        Real.exp (-(1 / 4 : ℝ)) ^ (n + 1) := by
    rw [← Real.exp_nat_mul]; congr 1
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    push_cast; field_simp [hpos.ne']; ring
  calc P.real {p | ∃ s : ℝ≥0, s ≤ (2 * (n + 1) : ℕ) ∧ ((n + 1 : ℕ) : ℝ) < |W s p|}
      ≤ 4 * Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2) /
          (2 * (((2 * (n + 1) : ℕ) : ℝ≥0) : ℝ))) := hle
    _ = 4 * Real.exp (-(1 / 4 : ℝ)) ^ (n + 1) := by rw [hpow_eq]
    _ ≤ 4 * (4 / 5 : ℝ) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hexp45 _) (by norm_num)

private lemma counterexample_exit_limsup_null {E Ω : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]
    (m : RandomEnvModel E Ω) :
    m.P (limsup (fun n : ℕ ↦
      {p : Ω | ∃ s : ℝ≥0, s ≤ (2 * (n + 1) : ℕ) ∧ ((n + 1 : ℕ) : ℝ) < |m.W s p|})
      atTop) = 0 := by
  have : IsProbabilityMeasure m.P := m.isProb
  have hB : IsBrownianReal m.W m.P := ⟨m.hW.toIsPreBrownianReal, Eventually.of_forall m.W_cont⟩
  refine measure_limsup_atTop_eq_zero ?_
  have hbd : ∀ n : ℕ, m.P {p | ∃ s : ℝ≥0, s ≤ (2 * (n + 1) : ℕ) ∧
      ((n + 1 : ℕ) : ℝ) < |m.W s p|} ≤ ENNReal.ofReal (4 * (4 / 5 : ℝ) ^ (n + 1)) := fun n ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top m.P _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (probReal_brownian_exit_bound hB n)
  have hsum : Summable (fun n : ℕ ↦ 4 * (4 / 5 : ℝ) ^ (n + 1)) :=
    ((summable_geometric_of_lt_one (r := (4 / 5 : ℝ)) (by norm_num) (by norm_num)).comp_injective
      Nat.succ_injective).mul_left 4
  exact ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (tsum_le_tsum hbd)

private lemma counterexample_jump_limsup_compl_null :
    let m := canonicalRandomEnvModel counterexampleEnv
    m.P (limsup (fun n : ℕ ↦
      (m.stepMark n ()) ⁻¹' (Sum.inr '' Iic (-Real.exp (4 * ((n : ℝ) + 1))))) atTop)ᶜ = 0 := by
  let m := canonicalRandomEnvModel counterexampleEnv
  have : IsProbabilityMeasure m.P := m.isProb
  let J : ℕ → Set (PathSpace Unit) := fun n ↦
    (m.stepMark n ()) ⁻¹' (Sum.inr '' Iic (-Real.exp (4 * ((n : ℝ) + 1))))
  have hJ_meas : ∀ n, MeasurableSet (J n) := fun n ↦
    (measurableSet_inr_image.mpr measurableSet_Iic).preimage (m.measurable_stepMark n ())
  have hJ_indep : iIndepSet J m.P := by
    rw [iIndepSet_iff_iIndep]
    refine iIndep_of_iIndep_of_le m.iIndepFun_step.iIndep fun n ↦ ?_
    refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
    rw [mem_singleton_iff] at hs; subst hs
    exact ⟨(fun x : (Unit → ℝ) × (Unit → Unit ⊕ ℝ) ↦ x.2 ()) ⁻¹'
        (Sum.inr '' Iic (-Real.exp (4 * ((n : ℝ) + 1)))),
      (measurableSet_inr_image.mpr measurableSet_Iic).preimage
        ((measurable_pi_apply ()).comp measurable_snd), rfl⟩
  have hJ_prob : ∀ n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ m.P (J n) := fun n ↦ by
    have hm_set : MeasurableSet (Sum.inr '' Iic (-Real.exp (4 * ((n : ℝ) + 1))) : Set (Unit ⊕ ℝ)) :=
      measurableSet_inr_image.mpr measurableSet_Iic
    rw [← Measure.map_apply (m.measurable_stepMark n ()) hm_set,
      (m.hasLaw_stepMark n ()).map_eq, markMeasure_def, add_apply]
    have her : Finset.univ.erase () = (∅ : Finset Unit) := by decide
    have hpre : (Sum.inr : ℝ → Unit ⊕ ℝ) ⁻¹' (Sum.inr '' Iic (-Real.exp (4 * ((n : ℝ) + 1)))) =
        Iic (-Real.exp (4 * ((n : ℝ) + 1))) := by ext z; simp
    have hrate : totalEventRate m.env () = 2 := by simp [m, counterexampleEnv]
    rw [her, Finset.sum_empty]
    simp only [FunLike.coe_zero, Pi.zero_apply, zero_add, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_inr hm_set, hpre, hrate]
    have halpha : m.env.alpha () = 2 := rfl
    have hjmp : m.env.jumpDist () = counterexampleJumpDist := rfl
    rw [halpha, hjmp, div_self two_ne_zero, ENNReal.ofReal_one, one_mul]
    exact counterexampleJumpDist_tail_ge n
  have hJ_one : m.P (limsup J atTop) = 1 :=
    ProbabilityTheory.measure_limsup_eq_one hJ_meas hJ_indep
      (eq_top_iff.mpr (not_summable_ofReal_one_div_add_one ▸ tsum_le_tsum hJ_prob))
  have hlim_meas : MeasurableSet (limsup J atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun _ ↦ hJ_meas k
  change m.P (limsup J atTop)ᶜ = 0
  rw [measure_compl hlim_meas (measure_ne_top m.P _), hJ_one, measure_univ, tsub_self]

/-- Section 2 counterexample showing `σ² / 2 < a` alone does not yield `Φ(u) > 0` without a
lower-tail jump condition: an explicit scalar `RandomEnvModel Unit` with `a = 1`, `σ = 1`, `c = 0`,
`α = 2`, and heavy negative jumps satisfies `σ² / 2 < a` while `Φ(u) = 0` for all `u`. -/
theorem scalar_nontriviality_counterexample :
    ∃ m : RandomEnvModel Unit (PathSpace Unit),
      m.env.sigma () ^ 2 / 2 < m.env.a () ∧ ∀ u : ℝ, m.survivalProb () u = 0 := by
  let env := counterexampleEnv
  let m := canonicalRandomEnvModel env
  have : IsProbabilityMeasure m.P := m.isProb
  refine ⟨m, by norm_num [m, env, counterexampleEnv], fun u ↦ ?_⟩
  by_cases hu : u ≤ 0
  · exact m.survivalProb_eq_zero_of_nonpos () hu
  push Not at hu
  have hrate : totalEventRate env () = 2 := by simp [env, counterexampleEnv]
  have hae_pos_wait : m.P {p | ∃ k : ℕ, m.stepWait k () p ≤ 0} = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp (ae_all_iff.mpr fun k ↦
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (m.hasLaw_stepWait k ())))
    simpa using hp
  have hae_neg_jump : m.P {p | ∃ k : ℕ, ∃ z : ℝ, m.stepMark k () p = Sum.inr z ∧ 0 ≤ z} = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp (ae_all_iff.mpr fun k ↦
      ae_stepMark_notMem_inr m k () measurableSet_Ici counterexampleJumpDist_Ici_zero))
    simpa using hp
  have hruin_null : m.P {p | m.ruinTime () u p = ⊤} = 0 := by
    refine measure_mono_null ?_
      (measure_union_null (measure_union_null (measure_union_null (measure_union_null
        counterexample_wait_limsup_null (counterexample_exit_limsup_null m))
        counterexample_jump_limsup_compl_null) hae_pos_wait) hae_neg_jump)
    intro p hp
    by_contra hnot
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_exists, not_and,
      not_le, not_not] at hnot
    rcases hnot with ⟨⟨⟨⟨hpW, hpE⟩, hpJ⟩, hpos_wait⟩, hneg_jump⟩
    simp only [Filter.limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion,
      mem_iInter, mem_iUnion, mem_preimage, mem_image, mem_Iic, exists_prop, not_forall,
      not_exists, not_and] at hpW hpE hpJ
    rcases hpW with ⟨N₁, hN₁⟩
    rcases hpE with ⟨N₂, hN₂⟩
    let N₃ := ⌈u⌉₊ + 1
    rcases hpJ (max (max N₁ N₂) N₃) with ⟨n, hn_ge, z_n, hz_le, hmk_n⟩
    have hn1 : N₁ ≤ n + 1 :=
      (le_max_left _ _ |>.trans (le_max_left _ _) |>.trans hn_ge).trans (Nat.le_succ n)
    have hn2 : N₂ ≤ n := le_max_right _ _ |>.trans (le_max_left _ _) |>.trans hn_ge
    have hn3 : N₃ ≤ n := (le_max_right _ _).trans hn_ge
    let waits : ℕ → Unit → ℝ := fun k j ↦ m.stepWait k j p
    let marks : ℕ → Unit → Unit ⊕ ℝ := fun k j ↦ m.stepMark k j p
    let τ : ℕ → ℝ≥0 := fun k ↦ (stepRec env () u (m.W · p) waits marks k).2.1
    let U : ℕ → ℝ := fun k ↦ (stepRec env () u (m.W · p) waits marks k).2.2.2
    have hτ_eq : ∀ k : ℕ, (τ k : ℝ) = ∑ j ∈ Finset.range k, m.stepWait j () p := fun k ↦ by
      induction k with
      | zero => simp [τ, stepRec_zero]
      | succ k ih =>
        change (stepRec env () u (m.W · p) waits marks (k + 1)).2.1.toReal = _
        rw [stepRec_succ, stepNext_def]; dsimp only
        rw [NNReal.coe_add, ih, Finset.sum_range_succ,
          Subsingleton.elim (stepRec env () u (m.W · p) waits marks k).1 (),
          Real.coe_toNNReal _ (hpos_wait k).le]
    have hU_le : ∀ k : ℕ, U k ≤ u * affineExpFactorPath 1 1 (m.W · p) (τ k) := fun k ↦ by
      induction k with
      | zero =>
        dsimp only [U, τ]
        rw [stepRec_zero, affineExpFactorPath_zero _ _ (m.W_zero p), mul_one]
      | succ k ih =>
        have hτ_succ : τ (k + 1) = τ k + (waits k ()).toNNReal := by
          change (stepRec env () u (m.W · p) waits marks (k + 1)).2.1 = _
          rw [stepRec_succ, stepNext_def]
        let y := affineDiffusionPath 1 0 1 (U k) (shiftW (τ k) (m.W · p)) (waits k ()).toNNReal
        have hy_le : y ≤ u * affineExpFactorPath 1 1 (m.W · p) (τ (k + 1)) := by
          have hy_eq : y = U k * affineExpFactorPath 1 1 (shiftW (τ k) (m.W · p))
              (waits k ()).toNNReal := by
            dsimp only [y]; rw [affineDiffusionPath_apply, zero_mul, add_zero, mul_comm]
          rw [hy_eq, hτ_succ, affineExpFactorPath_add_shift, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right ih (affineExpFactorPath_pos _ _ _ _).le
        change (stepRec env () u (m.W · p) waits marks (k + 1)).2.2.2 ≤ _
        rw [stepRec_succ, stepNext_def]; dsimp only
        have hreg' : (stepRec env () u (m.W · p) waits marks k).1 = () := rfl
        have ha1 : env.a () = 1 := rfl
        have hc0 : env.c () = 0 := rfl
        have hσ1 : env.sigma () = 1 := rfl
        rw [hreg', ha1, hc0, hσ1]
        cases hmk : marks k () with
        | inl _ => exact hy_le
        | inr z => have hz_neg : z < 0 := hneg_jump k z hmk; linarith
    have hτ_n1_lt : (τ (n + 1) : ℝ) < (2 * (n + 1) : ℕ) := by
      have hbad := hN₁ (n + 1) hn1
      simp only [mem_ofPred_eq, not_le] at hbad
      rw [hτ_eq (n + 1)]; push_cast at hbad ⊢; simpa only [m, env] using hbad
    have hτ_n1_le : τ (n + 1) ≤ (2 * (n + 1) : ℕ) := NNReal.coe_le_coe.mp hτ_n1_lt.le
    have hW_n1_bd : |m.W (τ (n + 1)) p| ≤ ((n : ℝ) + 1) := by
      have hgood := hN₂ n hn2
      simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hgood
      have hgood' := hgood (τ (n + 1)) hτ_n1_le
      push_cast at hgood'
      exact hgood'
    have hE_n1_bd : affineExpFactorPath 1 1 (m.W · p) (τ (n + 1)) ≤
        Real.exp (2 * ((n : ℝ) + 1)) := by
      rw [affineExpFactorPath_apply]
      refine Real.exp_le_exp.mpr ?_
      have hW_ub : m.W (τ (n + 1)) p ≤ (n : ℝ) + 1 := (abs_le.mp hW_n1_bd).2
      have hτ_ub : (τ (n + 1) : ℝ) ≤ 2 * ((n : ℝ) + 1) := by
        push_cast at hτ_n1_lt; exact hτ_n1_lt.le
      linarith
    have hU_n1 : U (n + 1) ≤ u * Real.exp (2 * ((n : ℝ) + 1)) - Real.exp (4 * ((n : ℝ) + 1)) := by
      have hτ_succ : τ (n + 1) = τ n + (waits n ()).toNNReal := by
        change (stepRec env () u (m.W · p) waits marks (n + 1)).2.1 = _
        rw [stepRec_succ, stepNext_def]
      let y := affineDiffusionPath 1 0 1 (U n) (shiftW (τ n) (m.W · p)) (waits n ()).toNNReal
      have hy_ub : y ≤ u * Real.exp (2 * ((n : ℝ) + 1)) := by
        have hy_le : y ≤ u * affineExpFactorPath 1 1 (m.W · p) (τ (n + 1)) := by
          dsimp only [y]; rw [affineDiffusionPath_apply, zero_mul, add_zero, mul_comm]
          rw [hτ_succ, affineExpFactorPath_add_shift, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hU_le n) (affineExpFactorPath_pos _ _ _ _).le
        exact hy_le.trans (mul_le_mul_of_nonneg_left hE_n1_bd hu.le)
      change (stepRec env () u (m.W · p) waits marks (n + 1)).2.2.2 ≤ _
      rw [stepRec_succ, stepNext_def]; dsimp only
      have hreg' : (stepRec env () u (m.W · p) waits marks n).1 = () := rfl
      have ha1 : env.a () = 1 := rfl
      have hc0 : env.c () = 0 := rfl
      have hσ1 : env.sigma () = 1 := rfl
      have hmk_n' : marks n () = Sum.inr z_n := hmk_n.symm
      rw [hreg', ha1, hc0, hσ1, hmk_n']
      change y + z_n ≤ _
      linarith
    have hu_lt : u < Real.exp (2 * ((n : ℝ) + 1)) := by
      have hceil : u ≤ (N₃ : ℝ) := (Nat.le_ceil u).trans (by exact_mod_cast Nat.le_succ _)
      have h1 : (N₃ : ℝ) < 1 + 2 * ((n : ℝ) + 1) := by
        have hn' : (N₃ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        linarith
      exact hceil.trans_lt (h1.trans_le (by linarith [Real.add_one_le_exp (2 * ((n : ℝ) + 1))]))
    have hU_neg : U (n + 1) < 0 := by
      have hmul : u * Real.exp (2 * ((n : ℝ) + 1)) <
          Real.exp (2 * ((n : ℝ) + 1)) * Real.exp (2 * ((n : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right hu_lt (Real.exp_pos _)
      have hexp4 : Real.exp (2 * ((n : ℝ) + 1)) * Real.exp (2 * ((n : ℝ) + 1)) =
          Real.exp (4 * ((n : ℝ) + 1)) := by rw [← Real.exp_add]; congr 1; ring
      linarith
    have hτ_lt : τ (n + 1) < τ (n + 2) := by
      change (stepRec env () u (m.W · p) waits marks (n + 1)).2.1 <
        (stepRec env () u (m.W · p) waits marks (n + 1 + 1)).2.1
      rw [stepRec_succ env () u (m.W · p) waits marks (n + 1), stepNext_def]
      dsimp only
      have hpos : 0 < (waits (n + 1) (stepRec env () u (m.W · p) waits marks (n + 1)).1).toNNReal :=
        Real.toNNReal_pos.mpr (by
          rw [Subsingleton.elim (stepRec env () u (m.W · p) waits marks (n + 1)).1 ()]
          exact hpos_wait (n + 1))
      exact lt_add_of_pos_right _ hpos
    have hidx : stepIdx env () (m.W · p) waits marks (τ (n + 1)) = some (n + 1) :=
      (stepIdx_eq_some_iff env () u (m.W · p) waits marks (τ (n + 1)) (n + 1)).mpr ⟨le_rfl, hτ_lt⟩
    have hcap_eq : m.capitalProcess () u (τ (n + 1)) p = U (n + 1) := by
      rw [m.capitalProcess_def, capitalPath_def]
      change (match stepIdx env () (m.W · p) waits marks (τ (n + 1)) with
        | some k =>
          have st := stepRec env () u (m.W · p) waits marks k
          affineDiffusionPath (env.a st.1) (env.c st.1) (env.sigma st.1) st.2.2.2
            (shiftW st.2.1 (m.W · p)) (τ (n + 1) - st.2.1)
        | none => u) = U (n + 1)
      rw [hidx]; dsimp only
      rw [tsub_self, affineDiffusionPath_zero _ _ _ _ (by simp [shiftW_apply])]
    have hpos_cap := (m.ruinTime_eq_top_iff () u p).mp hp (τ (n + 1))
    linarith
  rw [m.survivalProb_apply, measureReal_def, hruin_null, ENNReal.toReal_zero]

end Counterexample

/-! ### 5. Concrete Non-Trivial Two-Regime Survival Witness -/

section TwoRegimeWitness

private def twoRegimeEnv : RegimeEnv Bool where
  qMatrix i j := if i = j then -1 else 1
  isMarkovGenerator := Matrix.isMarkovGenerator_iff.mpr
    ⟨(Matrix.isMetzler_iff_hasNonnegOffDiag _).mpr fun {i j} hij ↦ by simp [hij],
      fun i ↦ by cases i <;> simp⟩
  a _ := 2
  sigma _ := 1
  sigma_pos _ := zero_lt_one
  c b := if b then -1 else 1
  alpha _ := 1
  alpha_pos _ := zero_lt_one
  jumpDist _ := Measure.dirac 1
  isProb_jumpDist _ := inferInstance
  jumpDist_zero _ := by simp

/-- Existence of a genuine two-regime (`Bool`) `RandomEnvModel` with strictly positive transition
rates `λ_{ij} > 0` (`i ≠ j`), positive asset drifts `σ_i² / 2 < a_i`, mixed annuity/premium
drifts `c true < 0 < c false`, and non-trivial survival (`∃ u₀ > 0, Φ_i(u₀) > 0`) in every regime.
-/
theorem exists_nontrivial_twoRegime_model :
    ∃ m : RandomEnvModel Bool (PathSpace Bool),
      (∀ i j : Bool, i ≠ j → 0 < m.env.qMatrix i j) ∧
      (∀ i : Bool, m.env.sigma i ^ 2 / 2 < m.env.a i) ∧
      m.env.c true < 0 ∧ 0 < m.env.c false ∧
      ∀ i : Bool, ∃ u₀ > 0, 0 < m.survivalProb i u₀ := by
  let env := twoRegimeEnv
  let m := canonicalRandomEnvModel env
  have : IsProbabilityMeasure m.P := m.isProb
  refine ⟨m, fun i j hij ↦ by simp [m, env, twoRegimeEnv, hij],
    fun i ↦ by norm_num [m, env, twoRegimeEnv],
    by norm_num [m, env, twoRegimeEnv], by norm_num [m, env, twoRegimeEnv], fun i ↦ ?_⟩
  let ν : ℝ := (3 / 2 : ℝ) / 2
  let L : ℝ := 1
  obtain ⟨hS_W_meas, hW_pos⟩ := probReal_driftedNeg_never_hits m (by norm_num : 0 < ν) zero_lt_one
  let S_W : Set C(ℝ≥0, ℝ) :=
    {γ | levelPassageTime (driftedBrownian (-ν) 1 (fun t (γ' : C(ℝ≥0, ℝ)) ↦ -γ' t)) L γ = ⊤}
  let A_W := (continuousPath m.W_cont) ⁻¹' S_W
  have hae_jump : ∀ᵐ p ∂m.P,
      ∀ k : ℕ, ∀ j : Bool, ∀ z : ℝ, m.stepMark k j p = Sum.inr z → 0 ≤ z := by
    refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ ?_
    have hnull : m.env.jumpDist j (Iio 0) = 0 := by
      simp [m, env, twoRegimeEnv, Measure.dirac_apply' _ measurableSet_Iio]
    exact (ae_stepMark_notMem_inr m k j measurableSet_Iio hnull).mono fun p hp z hz ↦
      not_lt.mp (hp z hz)
  let A_full : Set (PathSpace Bool) :=
    {p | Tendsto (fun n ↦ m.arrivalTime i n p) atTop atTop ∧
      ∀ k : ℕ, ∀ j : Bool, ∀ z : ℝ, m.stepMark k j p = Sum.inr z → 0 ≤ z}
  have hfull_ae : ∀ᵐ p ∂m.P, p ∈ A_full := (m.ae_tendsto_arrivalTime_atTop i).and hae_jump
  let u₀ : ℝ := 1 * (2 * Real.exp 1 / (3 / 2 : ℝ)) + 0 + 1
  have hu₀_pos : 0 < u₀ := by positivity
  refine ⟨u₀, hu₀_pos, ?_⟩
  have hsub : A_W ∩ A_full ⊆ {p | m.ruinTime i u₀ p = ⊤} := by
    rintro p ⟨hWp, hnonexp, hjmp⟩
    dsimp only [mem_ofPred_eq]; rw [m.ruinTime_eq_top_iff]
    let waits : ℕ → Bool → ℝ := fun k j ↦ m.stepWait k j p
    let marks : ℕ → Bool → Bool ⊕ ℝ := fun k j ↦ m.stepMark k j p
    have hE_low : ∀ t : ℝ≥0,
        Real.exp (((3 / 2 : ℝ) / 2) * (t : ℝ) - 1) ≤ affineExpFactorPath 2 1 (m.W · p) t :=
      fun t ↦ by
        have htop := hittingAfter_eq_top_iff.mp hWp t bot_le
        simp only [driftedBrownian_apply, continuousPath_apply, one_mul, mem_Ici, not_le] at htop
        dsimp only [ν, L] at htop
        have hbd := affineExpFactor_lower_of_drift_lt (a := 2) (σ := 1) zero_lt_one (w := (m.W · p))
          (t := t) (by norm_num at htop ⊢; linarith)
        rwa [show (2 - (1 : ℝ) ^ 2 / 2) / 2 = (3 / 2 : ℝ) / 2 by norm_num] at hbd
    have hnonexp' : Tendsto (fun n ↦ (clockRec i waits marks n).2) atTop atTop := by
      simpa only [m.arrivalTime_def] using hnonexp
    have hcap := (capitalPath_pos_of_uniform_asset_bounds env i (m.W_cont p) (m.W_zero p)
      waits marks (by norm_num : (0 : ℝ) < 3 / 2) zero_le_one le_rfl le_rfl
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun j ↦ by cases j <;> norm_num [env, twoRegimeEnv])
      hE_low hnonexp'
      (fun n ↦ by
        cases hmk : marks n (clockRec i waits marks n).1 with
        | inl _ => trivial
        | inr z => simpa using hjmp n _ z hmk)
      (fun _ ↦ 0) (fun _ ↦ by simp) (fun _ ↦ by simp)).2
    intro t
    rw [m.capitalProcess_def]
    exact hcap t
  have h_eq : m.P.real (A_W ∩ A_full) = m.P.real A_W := by
    rw [measureReal_def, measureReal_def]
    congr 1
    exact measure_congr (eventuallyEqSet_iff.mpr (hfull_ae.mono fun p hp ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, hp⟩⟩))
  rw [m.survivalProb_apply]
  exact lt_of_lt_of_le (h_eq ▸ hW_pos) (measureReal_mono hsub (measure_ne_top m.P _))

end TwoRegimeWitness

end Papers.arxiv_2608_06565
