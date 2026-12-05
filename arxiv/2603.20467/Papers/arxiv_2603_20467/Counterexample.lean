module

/-
Source paper attribution (adapted work):
- Title: Goal-oriented learning of stochastic dynamical systems using error bounds on path-space
  observables
- Authors: Joanna Zou, Han Cheng Lie, Youssef Marzouk
- Copyright: Copyright (c) 2026 Joanna Zou, Han Cheng Lie, Youssef Marzouk (retained under
  CC BY 4.0)
- Source: https://arxiv.org/abs/2603.20467 (arXiv:2603.20467v2)
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of Warranties: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0).
- Adaptation Notice: AI-generated Lean 4 formalization adapted from the source preprint.
  No endorsement by or affiliation with the original authors or copyright holders is implied.
-/

public import Papers.arxiv_2603_20467.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import PaperLib.InformationTheory.KullbackLeibler.HellingerMomentBound
import PaperLib.Probability.BrownianMotion.BesselProcess
import PaperLib.Probability.StochasticCalculus.Girsanov
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticDifferentialEquation.PicardIteration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2603_20467.FokkerPlanck1D
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Counterexample Refuting `eq:kl_rer` and Proposition 3.5

Formal refutation under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
`eq:kl_rer` (`02_SDEs.tex:195`, Equation (2.12)) and Proposition 3.5 (`prop:golossineq`,
`03_GoalOrientedLearning.tex:119-128`) via a 1D OU system (`b y = -y`, `σ = 1`, `x₀ = 50`,
`T = 1`) with bounded perturbation on `[9, ∞)`, plus non-vacuity witness
`exists_valid_ou_counterexample_system` and positive stationary bound
`stationary_forwardGOLoss_bounds_observable_error`.
-/

public section
noncomputable section
namespace Papers.arxiv_2603_20467

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix Topology

/-! ### Section 1: Elementary Calculus, `u₀`, `U₀`, and Tail Bounds -/
section Helpers

private def fin1Equiv : StateSpace 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
private lemma mp_fin1 : MeasurePreserving (fun y : StateSpace 1 ↦ y.ofLp 0) volume volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
private lemma int_fin1 {g : ℝ → ℝ} :
    (∫ y : StateSpace 1, g (y.ofLp 0) ∂volume) = ∫ r : ℝ, g r ∂volume := by
  have h := fin1Equiv.measurableEmbedding.integral_map (μ := volume) g
  rw [show (fin1Equiv : StateSpace 1 → ℝ) = fun y ↦ y.ofLp 0 from rfl, mp_fin1.map_eq] at h
  exact h.symm
private lemma intbl_fin1 {g : ℝ → ℝ} :
    Integrable (fun y : StateSpace 1 ↦ g (y.ofLp 0)) volume ↔ Integrable g volume := by
  have h := fin1Equiv.measurableEmbedding.integrable_map_iff (μ := volume) (g := g)
  rw [show (fin1Equiv : StateSpace 1 → ℝ) = fun y ↦ y.ofLp 0 from rfl, mp_fin1.map_eq] at h
  exact h.symm
private lemma fin_nnvol (t : ℝ≥0) : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
  ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; simp⟩
private lemma const_intOn (t : ℝ≥0) (c : ℝ) :
    IntegrableOn (fun _ : ℝ≥0 ↦ c) (Set.Ioc 0 t) nnvolume :=
  integrableOn_const (by rw [nnvolume_Ioc]; simp)
private lemma const_setInt (t : ℝ≥0) (c : ℝ) :
    ∫ _ in Set.Ioc (0 : ℝ≥0) t, c ∂nnvolume = (t : ℝ) * c := by
      simp [Measure.real_def, nnvolume_Ioc]
private lemma nnvol_eq_interval {f : ℝ≥0 → ℝ} (T : ℝ≥0) :
    ∫ s in Set.Ioc 0 T, f s ∂nnvolume = ∫ r in (0 : ℝ)..(T : ℝ), f r.toNNReal := by
  rw [intervalIntegral.integral_of_le T.coe_nonneg, ← show ((↑) : ℝ≥0 → ℝ) ⁻¹'
      Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc 0 T by ext s; simp [Set.mem_Ioc],
    show (fun s : ℝ≥0 ↦ f s) = fun s : ℝ≥0 ↦ f (s : ℝ).toNNReal by ext s; simp,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map
      (fun r : ℝ ↦ f r.toNNReal) (Set.Ioc 0 (T : ℝ)), map_coe_nnvolume,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (T : ℝ)) ↦ hr.1.le]
private lemma cont_intOn {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    IntegrableOn f (Set.Ioc 0 T) nnvolume := by
  have hi : Integrable (fun r : ℝ ↦ f r.toNNReal) (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) :=
    ((hf.comp continuous_real_toNNReal).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hm : Measure.map ((↑) : ℝ≥0 → ℝ) (nnvolume.restrict (Set.Ioc 0 T)) =
      volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) := by
    rw [← show ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc 0 T by ext s; simp,
      ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc, map_coe_nnvolume,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (T : ℝ)) ↦ hr.1.le]
  exact (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mp
    (hm ▸ hi)).congr (.of_forall fun s ↦ by simp)
private lemma sq_setInt_le {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    (∫ s in Set.Ioc (0 : ℝ≥0) 1, f s ∂nnvolume) ^ 2 ≤
      ∫ s in Set.Ioc (0 : ℝ≥0) 1, f s ^ 2 ∂nnvolume := by
  have := fin_nnvol 1
  simpa [Measure.real_def,
    nnvolume_Ioc] using TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr (cont_intOn (hf.pow 2) 1))
    (memLp_const (1 : ℝ))
private def ouPert (r : ℝ) : ℝ := max 0 (min 1 (r - 9))
private lemma ouPert_nn (r : ℝ) : 0 ≤ ouPert r := le_max_left _ _
private lemma ouPert_le1 (r : ℝ) : ouPert r ≤ 1 := max_le zero_le_one (min_le_left _ _)
private lemma cont_ouPert : Continuous ouPert := by unfold ouPert; fun_prop
private lemma ouPert_zero {r : ℝ} (hr : r ≤ 9) : ouPert r = 0 := by
  simp only [ouPert, max_eq_left_iff, min_le_iff]; right; linarith
private lemma ouPert_one {r : ℝ} (hr : 10 ≤ r) : ouPert r = 1 := by
  simp [ouPert, min_eq_left (by linarith : (1 : ℝ) ≤ r - 9)]
private lemma lip_ouPert : LipschitzWith 1 ouPert :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, ouPert]
    have h1 := abs_min_sub_min_le_max (1 : ℝ) (a - 9) 1 (b - 9)
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), show (a - 9) - (b - 9) = a - b by ring]
      at h1
    exact le_trans (by rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ 0) h1
private def ouAnti (r : ℝ) : ℝ := ∫ u in (0 : ℝ)..r, ouPert u
private lemma cont_ouAnti : Continuous ouAnti :=
  intervalIntegral.continuous_primitive (μ :=
    volume) (fun a b ↦ cont_ouPert.intervalIntegrable a b) 0
private lemma hasDeriv_ouAnti (r : ℝ) : HasDerivAt ouAnti (ouPert r) r :=
  intervalIntegral.integral_hasDerivAt_right (cont_ouPert.intervalIntegrable 0 r)
    (cont_ouPert.stronglyMeasurableAtFilter _ _) cont_ouPert.continuousAt
private lemma ouAnti_zero {r : ℝ} (hr : r ≤ 9) : ouAnti r = 0 := by
  rw [ouAnti, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_,
    intervalIntegral.integral_zero]
  rcases Set.mem_uIcc.mp hu with h | h <;> exact ouPert_zero (by linarith [h.2])
private lemma ouAnti_nn (r : ℝ) : 0 ≤ ouAnti r := by
  by_cases hr : r ≤ 9
  · rw [ouAnti_zero hr]
  · exact intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ ouPert_nn _
private lemma gaussian_tail_bd :
    ∫ r in Set.Ioi (9 : ℝ), Real.exp (-r ^ 2) ∂volume ≤ (1 / 18 : ℝ) * Real.exp (-81) := by
  have hd : IntegrableOn (fun r : ℝ ↦ 2 * r * Real.exp (-r ^ 2)) (Set.Ioi 9) volume :=
    (((integrable_mul_exp_neg_mul_sq zero_lt_one).const_mul 2).congr
      (.of_forall fun r ↦ by simp [mul_assoc])).integrableOn
  have he : IntegrableOn (fun r : ℝ ↦ Real.exp (-r ^ 2)) (Set.Ioi 9) volume :=
    (by simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one :
      Integrable (fun r : ℝ ↦ Real.exp (-r ^ 2)) volume).integrableOn
  have hval : ∫ r in Set.Ioi (9 : ℝ), 2 * r * Real.exp (-r ^ 2) ∂volume = Real.exp (-81) := by
    have hi := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun x : ℝ ↦ -Real.exp (-x ^ 2))
      (fun r _ ↦ ((hasDerivAt_pow 2 r).neg.exp.neg).congr_deriv (by simp; ring)) hd (by
        simpa [neg_zero] using (Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop
          two_ne_zero).const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0))).neg)
    norm_num at hi; exact hi
  have hle := setIntegral_mono_on he (hd.const_mul (1 / 18 : ℝ)) measurableSet_Ioi fun r hr ↦ by
    have : Real.exp (-r ^ 2) ≤ (r / 9) * Real.exp (-r ^ 2) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [le_of_lt hr])
    linarith [show (r / 9) * Real.exp (-r ^ 2) = (1 / 18 : ℝ) * (2 * r * Real.exp (-r ^ 2)) by ring]
  rw [integral_const_mul, hval] at hle; exact hle
private lemma exp_neg81_bd : 5500 * Real.exp (-81) < (1 / 2000 : ℝ) := by
  have he1 : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h81 : Real.exp (-81) ≤ (1 / 2 : ℝ) ^ 81 := by
    rw [show (-81 : ℝ) = (81 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he1 81
  nlinarith [h81.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num : 25 ≤ 81))]
end Helpers

/-! ### Section 2: 1D OU Strong Solution, Girsanov Tilting, and Path Laws -/
section OUConstruction

private abbrev ouOmega : Type := Fin 1 → ℕ → C(unitInterval, ℝ)
private def ouP : Measure ouOmega := piGluedWienerMeasure (Fin 1)
private instance : IsProbabilityMeasure ouP := by unfold ouP; infer_instance
private def ouB : Fin 1 → ℝ≥0 → ouOmega → ℝ := piGluedWienerProcess (Fin 1)
private def ouFilt : Filtration ℝ≥0 (inferInstance : MeasurableSpace ouOmega) :=
  Filtration.natural (fun u ω (i : Fin 1) ↦ ouB i u ω) fun u ↦ (Measurable.of_eval fun i ↦
    (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
private lemma ouHB : IsFilteredIndepPreBrownian ouFilt ouB ouP :=
  isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1)
private def ouW : ℝ≥0 → ouOmega → ℝ := ouB 0
private lemma ouHW : IsFilteredPreBrownianReal ouFilt ouW ouP :=
    ouHB.coord_isFilteredPreBrownianReal 0
private lemma ouW_cont (ω : ouOmega) : Continuous (fun t ↦ ouW t ω) :=
    continuous_gluedWienerProcess (ω 0)
private def ouB0 (y : StateSpace 1) : StateSpace 1 := -y
private def ouSigma (_ : StateSpace 1) : Matrix (Fin 1) (Fin 1) ℝ := 1
private def ouX0 : StateSpace 1 := WithLp.toLp 2 ![(50 : ℝ)]
private lemma ouSigma_elliptic : EllipticityCondition ouSigma 1 := by
  rw [ellipticityCondition_iff]; refine ⟨zero_lt_one, fun y z ↦ ?_⟩
  rw [show (diffusionCov ouSigma y).pinv = 1 by simp [ouSigma, Matrix.pinv_one],
    Matrix.one_mulVec, inv_one, one_pow, one_mul,
    show dotProduct z.ofLp z.ofLp = ‖z‖ ^ 2 by rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]]
  exact ⟨sq_nonneg _, le_rfl⟩
private def ouProc (t : ℝ≥0) (ω : ouOmega) : StateSpace 1 :=
  WithLp.toLp 2 ![Real.exp (-(t : ℝ)) * 50 + ouW t ω -
    ∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (-((t : ℝ) - (s : ℝ))) * ouW s ω ∂nnvolume]
private lemma ouProc_0 (t : ℝ≥0) (ω : ouOmega) :
    (ouProc t ω).ofLp 0 = Real.exp (-(t : ℝ)) * 50 + ouW t ω -
      ∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (-((t : ℝ) - (s : ℝ))) * ouW s ω ∂nnvolume := rfl
private lemma ouProc_int_eq (t : ℝ≥0) (ω : ouOmega) :
    (∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (-((t : ℝ) - (s : ℝ))) * ouW s ω ∂nnvolume) =
      Real.exp (-(t : ℝ)) * ∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (s : ℝ) * ouW s ω ∂nnvolume := by
  rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]; congr 1; ring_nf
private lemma ouProc_cont (ω : ouOmega) : Continuous (fun t ↦ ouProc t ω) := by
  have hk : Continuous (fun r : ℝ ↦ Real.exp r * ouW r.toNNReal ω) :=
    Real.continuous_exp.mul ((ouW_cont ω).comp continuous_real_toNNReal)
  have hint_eq (t : ℝ≥0) : ∫ r in (0 : ℝ)..(t : ℝ), Real.exp (r.toNNReal : ℝ) * ouW r.toNNReal ω =
      ∫ r in (0 : ℝ)..(t : ℝ), Real.exp r * ouW r.toNNReal ω := intervalIntegral.integral_congr
    fun r hr ↦ by rw [Set.uIcc_of_le t.coe_nonneg] at hr; rw [Real.coe_toNNReal r hr.1]
  have hint_c : Continuous (fun t : ℝ≥0 ↦
      ∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (s : ℝ) * ouW s ω ∂nnvolume) := by
    simp_rw [nnvol_eq_interval, hint_eq]
    exact (intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ hk.intervalIntegrable a b) 0).comp NNReal.continuous_coe
  have hc0 : Continuous (fun t : ℝ≥0 ↦ (ouProc t ω).ofLp 0) := by
    simp_rw [ouProc_0, ouProc_int_eq]
    exact (((Real.continuous_exp.comp NNReal.continuous_coe.neg).mul continuous_const).add
      (ouW_cont ω)).sub ((Real.continuous_exp.comp NNReal.continuous_coe.neg).mul hint_c)
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; exact hc0)
private lemma ouProc_sa : StronglyAdapted ouFilt ouProc := fun t ↦ by
  have hexpW : StronglyAdapted ouFilt (fun s ω ↦ Real.exp (s : ℝ) * ouW s ω) := fun s ↦ by
    let _ : MeasurableSpace ouOmega := ouFilt s
    exact (ouHW.adapted s).stronglyMeasurable.const_mul (Real.exp (s : ℝ))
  have hcov := (isStronglyPredictable_itoCovariation (hexpW.isStronglyPredictable_of_continuous
    fun ω ↦ (Real.continuous_exp.comp NNReal.continuous_coe).mul (ouW_cont ω))
    (show StronglyMeasurable[ouFilt.predictable] (Function.uncurry (1 : ℝ≥0 → ouOmega → ℝ)) from
      stronglyMeasurable_const)).stronglyAdapted t
  have h0 : StronglyMeasurable[ouFilt t] (fun ω ↦ (ouProc t ω).ofLp 0) := by
    rw [show (fun ω ↦ (ouProc t ω).ofLp 0) = fun ω ↦ Real.exp (-(t : ℝ)) * 50 + ouW t ω -
        Real.exp (-(t : ℝ)) * itoCovariation (fun s ω ↦ Real.exp (s : ℝ) * ouW s ω)
          (1 : ℝ≥0 → ouOmega → ℝ) t ω by
      ext ω; rw [ouProc_0, ouProc_int_eq]; simp [itoCovariation_apply]]
    let _ : MeasurableSpace ouOmega := ouFilt t
    exact (stronglyMeasurable_const.add (ouHW.adapted t).stronglyMeasurable).sub (hcov.const_mul _)
  let _ : MeasurableSpace ouOmega := ouFilt t
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr
    fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; exact h0.measurable)).stronglyMeasurable
private lemma ouProc_pred : IsStronglyPredictable ouFilt ouProc :=
  ouProc_sa.isStronglyPredictable_of_continuous ouProc_cont
private lemma deriv_duhamel (c : ℝ) {g : ℝ≥0 → ℝ} (hg : Continuous g) (r : ℝ) :
    let K : ℝ → ℝ := fun x ↦ Real.exp (-x) * (c - ∫ u in (0 : ℝ)..x, Real.exp u * g u.toNNReal)
    HasDerivAt K (-K r - g r.toNNReal) r := by
  intro K
  have hk : Continuous (fun u : ℝ ↦ Real.exp u * g u.toNNReal) :=
    Real.continuous_exp.mul (hg.comp continuous_real_toNNReal)
  have hI := (intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 r)
    (hk.stronglyMeasurableAtFilter _ _) hk.continuousAt).const_sub c
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-r)) r :=
    ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_id r).neg).congr_deriv (by ring)
  exact (hexp.mul hI).congr_deriv (by
    dsimp only [K]; rw [show Real.exp (-r) * -(Real.exp r * g r.toNNReal) =
      -(Real.exp (-r) * Real.exp r) * g r.toNNReal by ring, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero]; ring)
private lemma duhamel_ker_eq (c : ℝ) (g : ℝ≥0 → ℝ) (u : ℝ≥0) :
    Real.exp (-(u : ℝ)) * (c - ∫ r in (0 : ℝ)..(u : ℝ), Real.exp r * g r.toNNReal) =
      Real.exp (-(u : ℝ)) * c -
        ∫ s in Set.Ioc (0 : ℝ≥0) u, Real.exp (-((u : ℝ) - (s : ℝ))) * g s ∂nnvolume := by
  rw [mul_sub, nnvol_eq_interval, ← intervalIntegral.integral_const_mul]
  congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le u.coe_nonneg] at hr; rw [Real.coe_toNNReal r hr.1, ← mul_assoc,
    ← Real.exp_add, show -(u : ℝ) + r = -((u : ℝ) - r) by ring]
private lemma duhamel_solve {h g : ℝ≥0 → ℝ} (hh : Continuous h) (hg : Continuous g) (c : ℝ)
    {t : ℝ≥0} (hode : ∀ u ≤ t, h u = c + ∫ s in Set.Ioc 0 u, (-h s - g s) ∂nnvolume) :
    h t = Real.exp (-(t : ℝ)) * c -
      ∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (-((t : ℝ) - (s : ℝ))) * g s ∂nnvolume := by
  let K : ℝ → ℝ := fun x ↦ Real.exp (-x) * (c - ∫ u in (0 : ℝ)..x, Real.exp u * g u.toNNReal)
  let H₁ : ℝ → ℝ := fun x ↦ c + ∫ u in (0 : ℝ)..x, (-h u.toNNReal - g u.toNNReal)
  have hhc : Continuous (fun r : ℝ ↦ -h r.toNNReal - g r.toNNReal) :=
    (hh.comp continuous_real_toNNReal).neg.sub (hg.comp continuous_real_toNNReal)
  have hH₁_eq {u : ℝ≥0} (hu : u ≤ t) : H₁ (u : ℝ) = h u := by
    rw [show H₁ (u : ℝ) = c + ∫ s in Set.Ioc 0 u, (-h s - g s) ∂nnvolume from by
      dsimp only [H₁]; rw [← nnvol_eq_interval (f := fun s ↦ -h s - g s)]]
    exact (hode u hu).symm
  have hderiv (r : ℝ) (hr : r ∈ Set.uIcc 0 (t : ℝ)) :
      HasDerivAt (fun x : ℝ ↦ Real.exp x * (H₁ x - K x)) 0 r := by
    rw [Set.uIcc_of_le t.coe_nonneg] at hr
    have hHr : H₁ r = h r.toNNReal := by
      have he := hH₁_eq (Real.toNNReal_le_iff_le_coe.mpr hr.2); rwa [Real.coe_toNNReal r hr.1] at he
    have hdH : HasDerivAt H₁ (-H₁ r - g r.toNNReal) r := by
      rw [hHr]; exact (intervalIntegral.integral_hasDerivAt_right (hhc.intervalIntegrable 0 r)
        (hhc.stronglyMeasurableAtFilter _ _) hhc.continuousAt).const_add c
    rw [show (0 : ℝ) = Real.exp r * (H₁ r - K r) +
        Real.exp r * ((-H₁ r - g r.toNNReal) - (-K r - g r.toNNReal)) by ring]
    exact (Real.hasDerivAt_exp r).mul (hdH.sub (deriv_duhamel c hg r))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, Real.exp_zero, H₁, K,
    intervalIntegral.integral_same, add_zero, sub_zero] at hftc
  have hHK : H₁ (t : ℝ) = K (t : ℝ) := by
    rcases mul_eq_zero.mp (by simpa [H₁, K] using hftc.symm :
        Real.exp (t : ℝ) * (H₁ (t : ℝ) - K (t : ℝ)) = 0) with h0 | h0
    · exact absurd h0 (Real.exp_ne_zero _)
    · linarith
  have heq := hH₁_eq le_rfl
  rw [hHK] at heq; dsimp only [K] at heq; rw [duhamel_ker_eq c g t] at heq; exact heq.symm
private lemma ouProc_ode (t : ℝ≥0) (ω : ouOmega) :
    (ouProc t ω).ofLp 0 =
      50 + (∫ s in Set.Ioc (0 : ℝ≥0) t, -(ouProc s ω).ofLp 0 ∂nnvolume) + ouW t ω := by
  let g : ℝ≥0 → ℝ := fun s ↦ ouW s ω
  let K : ℝ → ℝ := fun x ↦ Real.exp (-x) * (50 - ∫ u in (0 : ℝ)..x, Real.exp u * g u.toNNReal)
  have hk : Continuous (fun u : ℝ ↦ Real.exp u * g u.toNNReal) :=
    Real.continuous_exp.mul ((ouW_cont ω).comp continuous_real_toNNReal)
  have hKc : Continuous K := (Real.continuous_exp.comp continuous_neg).mul (continuous_const.sub
    (intervalIntegral.continuous_primitive (μ := volume) (fun a b ↦ hk.intervalIntegrable a b) 0))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ deriv_duhamel 50 (ouW_cont ω) r)
    ((hKc.neg.sub ((ouW_cont ω).comp continuous_real_toNNReal)).intervalIntegrable 0 (t : ℝ))
  have hcongr : ∫ r in (0 : ℝ)..(t : ℝ), (-K r - g r.toNNReal) =
      ∫ s in Set.Ioc (0 : ℝ≥0) t, -(ouProc s ω).ofLp 0 ∂nnvolume := by
    rw [nnvol_eq_interval]; refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le t.coe_nonneg] at hr
    rw [show K r = Real.exp (-r) * (50 - ∫ u in (0 : ℝ)..r, Real.exp u * g u.toNNReal) from rfl,
      show r = (r.toNNReal : ℝ) from (Real.coe_toNNReal r hr.1).symm,
      duhamel_ker_eq, ouProc_0]; simp only [Real.toNNReal_coe, g]; ring
  have hpt : (ouProc t ω).ofLp 0 = K (t : ℝ) + ouW t ω := by
    rw [ouProc_0]; dsimp only [K]; rw [duhamel_ker_eq 50 g t]; ring
  linarith [hftc, show K 0 = 50 by simp [K], hcongr, hpt]
private lemma ouProc_sol :
    IsStrongSDESolution ouHB ouB0
      (fun k y ↦ WithLp.toLp 2 (fun i ↦ ouSigma y i k)) (fun _ ↦ ouX0) ouProc := by
  have hdiff : ∀ i k : Fin 1, LocallyBrownianIntegrable ouFilt ouP
      (fun s ω ↦ (WithLp.toLp 2 (fun j ↦ ouSigma (ouProc s ω) j k)) i) := fun i k ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0; obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [show (fun s (ω : ouOmega) ↦
        (WithLp.toLp 2 (fun j ↦ ouSigma (ouProc s ω) j 0) : StateSpace 1) 0) =
        fun _ _ ↦ (1 : ℝ) by ext; simp [ouSigma]]
    exact (locallyBrownianIntegrable_const_iff (P := ouP)).mpr stronglyMeasurable_const
  refine ⟨ouProc_pred, .of_forall ouProc_cont, fun i ↦ .of_forall fun ω T ↦ ?_, hdiff, fun i ↦ ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    exact cont_intOn ((PiLp.continuous_apply 2 _ 0).comp (ouProc_cont ω)).neg T
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    filter_upwards [ouHW.localItoIntegral_one_indist (.of_forall ouW_cont)] with ω h1 t
    have hito : multiLocalItoIntegral ouHB
        (fun k s ω' ↦ (WithLp.toLp 2 (fun j ↦ ouSigma (ouProc s ω') j k)) 0) t ω = ouW t ω := by
      rw [multiLocalItoIntegral_apply, Fin.sum_univ_one, show (fun s (ω' : ouOmega) ↦
        (WithLp.toLp 2 (fun j ↦ ouSigma (ouProc s ω') j 0) : StateSpace 1) 0) = 1 by
        ext; simp [ouSigma]]; exact h1 t
    rw [hito]; simpa [ouX0, ouB0] using ouProc_ode t ω
private lemma ouProc_uniq (Y : ℝ≥0 → ouOmega → StateSpace 1) (hY : IsStrongSDESolution ouHB ouB0
    (fun k y ↦ WithLp.toLp 2 (fun i ↦ ouSigma y i k)) (fun _ ↦ ouX0) Y) : Y ≡ᵐ[ouP] ouProc := by
  have hb_lip : LipschitzWith 1 ouB0 := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm, ouB0, ouB0, show -a - -b = -(a - b) by abel,
      norm_neg, NNReal.coe_one, one_mul]
  have hσ_lip : ∀ k : Fin 1, LipschitzWith 1 (fun y ↦ WithLp.toLp 2 (fun i ↦ ouSigma y i k)) :=
    fun _ ↦ LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp [ouSigma]
  exact hY.indist_of_lipschitz
    (fun k ↦ by obtain rfl : k = 0 := Subsingleton.elim k 0; exact .of_forall ouW_cont)
    hb_lip hσ_lip ouProc_sol EventuallyEq.rfl
private def ouThetaSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {θ : EuclideanSpace ℝ (Fin 1) | 0 < θ.ofLp 0 ∧ θ.ofLp 0 < 2}
private def ouTheta0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
private lemma ouThetaSet_open : IsOpen ouThetaSet :=
  (isOpen_Ioo (a := (0 : ℝ)) (b := 2)).preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
private lemma ouTheta0_mem : ouTheta0 ∈ ouThetaSet := by simp [ouThetaSet, ouTheta0]
private def ouBTilde (θ : EuclideanSpace ℝ (Fin 1)) (y : StateSpace 1) : StateSpace 1 :=
  -y - (θ.ofLp 0) • WithLp.toLp 2 ![ouPert (y.ofLp 0)]
private lemma ouBTilde_0 (θ : EuclideanSpace ℝ (Fin 1)) (y : StateSpace 1) :
    (ouBTilde θ y).ofLp 0 = -(y.ofLp 0) - θ.ofLp 0 * ouPert (y.ofLp 0) := by
  simp [ouBTilde, smul_eq_mul]
private lemma ouBTilde_inj : Function.Injective ouBTilde := fun θ₁ θ₂ h ↦ by
  have h10 := congrArg (fun f : StateSpace 1 →
    StateSpace 1 ↦ (f (WithLp.toLp 2 ![(10 : ℝ)])).ofLp 0) h
  simp only [ouBTilde_0, Matrix.cons_val_fin_one, ouPert_one (le_rfl : (10 : ℝ) ≤ 10),
    mul_one] at h10
  ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; linarith
private lemma ouBTilde_diff_bdd (θ : EuclideanSpace ℝ (Fin 1)) :
    Measurable (fun y ↦ ouB0 y - ouBTilde θ y) ∧ ∀ y, ‖ouB0 y - ouBTilde θ y‖ ≤ |θ.ofLp 0| := by
  have heq (y : StateSpace 1) : ouB0 y - ouBTilde θ y =
      (θ.ofLp 0 * ouPert (y.ofLp 0)) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; simp [ouB0, ouBTilde]
  have hc : Continuous (fun y ↦ ouB0 y - ouBTilde θ y) := by
    simp_rw [heq]; exact (continuous_const.mul (cont_ouPert.comp
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0))).smul continuous_const
  refine ⟨hc.measurable, fun y ↦ ?_⟩
  rw [heq, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ouPert_nn _),
    show ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) : StateSpace 1)‖ = 1 by
      rw [PiLp.norm_eq_of_L2]; simp, mul_one]
  exact mul_le_of_le_one_right (abs_nonneg _) (ouPert_le1 _)
private lemma lip_ouBTilde0 : LipschitzWith 2 (ouBTilde ouTheta0) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, PiLp.sub_apply,
    ouBTilde_0, ouTheta0, Matrix.cons_val_fin_one, one_mul, NNReal.coe_ofNat]
  have hp := lip_ouPert.dist_le_mul (a.ofLp 0) (b.ofLp 0)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hp
  rw [show (-a.ofLp 0 - ouPert (a.ofLp 0)) - (-b.ofLp 0 - ouPert (b.ofLp 0)) =
      -(a.ofLp 0 - b.ofLp 0) - (ouPert (a.ofLp 0) - ouPert (b.ofLp 0)) by ring]
  exact (abs_sub _ _).trans (by rw [abs_neg]; linarith)
private def ouHgirs (s : ℝ≥0) (ω : ouOmega) : ℝ := -ouPert ((ouProc s ω).ofLp 0)
private lemma ouHgirs_locBM : LocallyBrownianIntegrable ouFilt ouP ouHgirs := by
  have hc (ω : ouOmega) : Continuous (fun s ↦ ouHgirs s ω) :=
    (cont_ouPert.comp ((PiLp.continuous_apply 2 _ 0).comp (ouProc_cont ω))).neg
  have hsa : StronglyAdapted ouFilt ouHgirs := fun t ↦ by
    let _ : MeasurableSpace ouOmega := ouFilt t
    exact ((cont_ouPert.comp
      (PiLp.continuous_apply 2 _ 0)).comp_stronglyMeasurable (ouProc_sa t)).neg
  refine ⟨hsa.isStronglyPredictable_of_continuous hc, .of_forall fun ω T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  exact MemLp.of_bound (hc ω).aestronglyMeasurable 1 (.of_forall fun s ↦ by
    simp only [ouHgirs, Real.norm_eq_abs, abs_neg, abs_of_nonneg (ouPert_nn _)]; exact ouPert_le1 _)
private def ouQ : Measure ouOmega := girsanovMeasure ouP (ouHW.stochasticExp ouHgirs) 1
private def ouWTilde : ℝ≥0 → ouOmega → ℝ := girsanovDrift ouW ouHgirs 1
private lemma ouQ_girsanov : IsProbabilityMeasure ouQ ∧ ouQ ≪ ouP ∧ ouP ≪ ouQ ∧
    IsFilteredPreBrownianReal ouFilt ouWTilde ouQ ∧ IsBrownianReal ouWTilde ouQ :=
  ouHW.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc (.of_forall ouW_cont)
    ouHgirs_locBM (T := 1) (K := 1) fun s _ ω ↦ by
      simp only [ouHgirs, abs_neg, abs_of_nonneg (ouPert_nn _)]; exact ouPert_le1 _
private instance : IsProbabilityMeasure ouQ := ouQ_girsanov.1
private lemma ouWTilde_cont (ω : ouOmega) : Continuous (fun t ↦ ouWTilde t ω) := by
  have hc_h : Continuous (fun s : ℝ≥0 ↦ ouHgirs s ω) :=
    (cont_ouPert.comp ((PiLp.continuous_apply 2 _ 0).comp (ouProc_cont ω))).neg
  have hc_int : Continuous (fun t : ℝ≥0 ↦
      ∫ s in Set.Ioc (0 : ℝ≥0) (min t 1), ouHgirs s ω ∂nnvolume) := by
    simp_rw [nnvol_eq_interval]
    exact (intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ (hc_h.comp continuous_real_toNNReal).intervalIntegrable a b) 0).comp
      (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
  rw [show (fun t ↦ ouWTilde t ω) = (fun t ↦ ouW t ω) -
      fun t ↦ ∫ s in Set.Ioc (0 : ℝ≥0) (min t 1), ouHgirs s ω ∂nnvolume from
    funext fun t ↦ by simp [ouWTilde, girsanovDrift_apply]]
  exact (ouW_cont ω).sub hc_int
private lemma ou_surr_Iic {t : ℝ≥0} (ht : t ≤ 1) (ω : ouOmega) :
    (ouProc t ω).ofLp 0 = 50 +
      (∫ s in Set.Ioc (0 : ℝ≥0) t, (ouBTilde ouTheta0 (ouProc s ω)).ofLp 0 ∂nnvolume) +
      ouWTilde t ω := by
  have hwt : ouWTilde t ω = ouW t ω - ∫ s in Set.Ioc (0 : ℝ≥0) t, ouHgirs s ω ∂nnvolume := by
    simp [ouWTilde, girsanovDrift_apply, min_eq_left ht]
  have h1 := cont_intOn ((PiLp.continuous_apply 2 _ 0).comp (ouProc_cont ω)).neg t
  have h2 := cont_intOn
    (cont_ouPert.comp ((PiLp.continuous_apply 2 _ 0).comp (ouProc_cont ω))).neg t
  have hadd : ∫ s in Set.Ioc (0 : ℝ≥0) t, (ouBTilde ouTheta0 (ouProc s ω)).ofLp 0 ∂nnvolume =
      (∫ s in Set.Ioc (0 : ℝ≥0) t, -(ouProc s ω).ofLp 0 ∂nnvolume) +
      ∫ s in Set.Ioc (0 : ℝ≥0) t, ouHgirs s ω ∂nnvolume := by
    rw [← integral_add (f := fun s ↦ -(ouProc s ω).ofLp 0) (g := fun s ↦ ouHgirs s ω) h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp [ouBTilde_0, ouTheta0, ouHgirs, sub_eq_add_neg]
  linarith [ouProc_ode t ω, hwt, hadd]
private lemma ouProc_duhamel_Q {t : ℝ≥0} (ht : t ≤ 1) (ω : ouOmega) :
    (ouProc t ω).ofLp 0 = Real.exp (-(t : ℝ)) * 50 + ouWTilde t ω -
      ∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (-((t : ℝ) - (s : ℝ))) *
        (ouWTilde s ω + ouPert ((ouProc s ω).ofLp 0)) ∂nnvolume := by
  have hh : Continuous (fun u ↦ (ouProc u ω).ofLp 0 - ouWTilde u ω) :=
    ((PiLp.continuous_apply 2 _ 0).comp (ouProc_cont ω)).sub (ouWTilde_cont ω)
  have hg : Continuous (fun s ↦ ouWTilde s ω + ouPert ((ouProc s ω).ofLp 0)) :=
    (ouWTilde_cont ω).add (cont_ouPert.comp ((PiLp.continuous_apply 2 _ 0).comp (ouProc_cont ω)))
  have hsol := duhamel_solve hh hg 50 (t := t) fun u hu ↦ by
    rw [setIntegral_congr_fun (g := fun s ↦ (ouBTilde ouTheta0 (ouProc s ω)).ofLp 0)
      measurableSet_Ioc fun s _ ↦ by simp [ouBTilde_0, ouTheta0]; ring]
    linarith [ou_surr_Iic (hu.trans ht) ω]
  linarith
private lemma ouHBQ : IsFilteredIndepPreBrownian ouFilt (fun (_ : Fin 1) ↦ ouWTilde) ouQ := by
  have hWQ := ouQ_girsanov.2.2.2.1
  refine ⟨ouQ_girsanov.1, fun _ ↦ hWQ.toIsPreBrownianReal, fun _ ↦ hWQ.adapted,
    fun s t hst ↦ ⟨iIndepFun.of_subsingleton, indep_of_indep_of_le_left (hWQ.indep_sub hst) ?_⟩⟩
  rw [show (fun ω (_ : Fin 1) ↦ ouWTilde t ω - ouWTilde s ω) =
      (fun r (_ : Fin 1) ↦ r) ∘ (ouWTilde t - ouWTilde s) from rfl, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_iff.mpr fun _ ↦ measurable_id).comap_le
private lemma gronwall_zero {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) (ht : 0 ≤ t)
    (hbd : ∀ r ∈ Set.Icc 0 t, |g r| ≤ 2 * |∫ u in (0 : ℝ)..r, g u|) :
    ∫ u in (0 : ℝ)..t, g u = 0 := by
  let D : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, g u
  let F : ℝ → ℝ := fun r ↦ Real.exp (-4 * r) * D r ^ 2
  let F' : ℝ → ℝ := fun r ↦ Real.exp (-4 * r) * (-4 * D r ^ 2 + 2 * D r * g r)
  have hDc := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b ↦ hg.intervalIntegrable a b) 0
  have hderiv (r : ℝ) : HasDerivAt F (F' r) r := by
    have hdD := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 r)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    have hdexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-4 * x)) (-4 * Real.exp (-4 * r)) r :=
      (((hasDerivAt_id' r).const_mul (-4 : ℝ)).exp).congr_deriv (by ring)
    exact (hdexp.mul (hdD.pow 2)).congr_deriv (by dsimp only [F', D, Pi.pow_apply]; ring)
  have hF'c : Continuous F' := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((continuous_const.mul (hDc.pow 2)).add ((continuous_const.mul hDc).mul hg))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
    (hF'c.intervalIntegrable 0 t)
  have hnonpos : ∫ r in (0 : ℝ)..t, F' r ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg ht fun r hr ↦ neg_nonneg.mpr ?_
    have h2Dg : 2 * D r * g r ≤ 4 * D r ^ 2 := calc 2 * D r * g r ≤ |2 * D r * g r| := le_abs_self _
      _ = 2 * |D r| * |g r| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * |D r| * (2 * |D r|) := by gcongr; exact hbd r hr
      _ = 4 * D r ^ 2 := by rw [← sq_abs (D r)]; ring
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right (by
    linarith [hftc, hnonpos, show F 0 = 0 by simp [F, D]]) (Real.exp_pos (-4 * t))) (sq_nonneg _))
private lemma ouSurr_sol_agrees : ∃ XTilde : ℝ≥0 → ouOmega → StateSpace 1,
    IsStrongSDESolution ouHBQ (ouBTilde ouTheta0)
      (fun k y ↦ WithLp.toLp 2 (fun i ↦ ouSigma y i k)) (fun _ ↦ ouX0) XTilde ∧
    (∀ Y : ℝ≥0 → ouOmega → StateSpace 1, IsStrongSDESolution ouHBQ (ouBTilde ouTheta0)
      (fun k y ↦ WithLp.toLp 2 (fun i ↦ ouSigma y i k)) (fun _ ↦ ouX0) Y → Y ≡ᵐ[ouQ] XTilde) ∧
    ∀ᵐ ω ∂ouQ, ∀ t ≤ (1 : ℝ≥0), XTilde t ω = ouProc t ω := by
  have hσ_lip : ∀ k : Fin 1, LipschitzWith 2 (fun y ↦ WithLp.toLp 2 (fun i ↦ ouSigma y i k)) :=
    fun _ ↦ LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm]; simp [ouSigma]
  obtain ⟨XTilde, hX_sol, hX_uniq⟩ := existsUnique_isStrongSDESolution_of_lipschitz
    ouHBQ (fun _ ↦ .of_forall ouWTilde_cont) lip_ouBTilde0 hσ_lip stronglyMeasurable_const
  have hWQ := ouQ_girsanov.2.2.2.1
  refine ⟨XTilde, hX_sol, hX_uniq, ?_⟩
  filter_upwards [hX_sol.ae_continuous_X, hX_sol.eq_indist 0,
    hWQ.localItoIntegral_one_indist (.of_forall ouWTilde_cont)] with ω hcX hsol h1
  have hX_eq (t : ℝ≥0) : (XTilde t ω).ofLp 0 = 50 + (∫ s in Set.Ioc (0 : ℝ≥0) t,
      (ouBTilde ouTheta0 (XTilde s ω)).ofLp 0 ∂nnvolume) + ouWTilde t ω := by
    have hito : multiLocalItoIntegral ouHBQ (fun k s ω' ↦
        (WithLp.toLp 2 (fun j ↦ ouSigma (XTilde s ω') j k)) 0) t ω = ouWTilde t ω := by
      rw [multiLocalItoIntegral_apply, Fin.sum_univ_one, show (fun s (ω' : ouOmega) ↦
        (WithLp.toLp 2 (fun j ↦ ouSigma (XTilde s ω') j 0) : StateSpace 1) 0) = 1 by
        ext; simp [ouSigma]]; exact h1 t
    have hs := hsol t; rw [hito] at hs; simpa [ouX0] using hs
  have hd_cont {Y : ℝ≥0 → StateSpace 1} (hYc : Continuous Y) :
      Continuous (fun s ↦ (ouBTilde ouTheta0 (Y s)).ofLp 0) := by
    simp_rw [ouBTilde_0]; exact ((PiLp.continuous_apply 2 _ 0).comp hYc).neg.sub
      (continuous_const.mul (cont_ouPert.comp ((PiLp.continuous_apply 2 _ 0).comp hYc)))
  let g : ℝ → ℝ := fun r ↦ (ouBTilde ouTheta0 (XTilde r.toNNReal ω)).ofLp 0 -
    (ouBTilde ouTheta0 (ouProc r.toNNReal ω)).ofLp 0
  have hg_cont : Continuous g :=
    ((hd_cont hcX).sub (hd_cont (ouProc_cont ω))).comp continuous_real_toNNReal
  have hD_eq {u : ℝ≥0} (hu : u ≤ 1) :
      (XTilde u ω).ofLp 0 - (ouProc u ω).ofLp 0 = ∫ r in (0 : ℝ)..(u : ℝ), g r := by
    have hd : (XTilde u ω).ofLp 0 - (ouProc u ω).ofLp 0 =
        (∫ s in Set.Ioc (0 : ℝ≥0) u, (ouBTilde ouTheta0 (XTilde s ω)).ofLp 0 ∂nnvolume) -
        (∫ s in Set.Ioc (0 : ℝ≥0) u, (ouBTilde ouTheta0 (ouProc s ω)).ofLp 0 ∂nnvolume) := by
      linarith [hX_eq u, ou_surr_Iic hu ω]
    rw [hd, ← integral_sub (cont_intOn (hd_cont hcX) u)
      (cont_intOn (hd_cont (ouProc_cont ω)) u), nnvol_eq_interval]
  intro t ht
  have hDt0 := gronwall_zero hg_cont (t : ℝ) t.coe_nonneg fun r hr ↦ by
    have hDr :
        (XTilde r.toNNReal ω).ofLp 0 - (ouProc r.toNNReal ω).ofLp 0 = ∫ u in (0 : ℝ)..r, g u := by
      have he := hD_eq ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht)
      rwa [Real.coe_toNNReal r hr.1] at he
    have hp := lip_ouPert.dist_le_mul ((XTilde r.toNNReal ω).ofLp 0) ((ouProc r.toNNReal ω).ofLp 0)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, hDr] at hp
    have hgeq : g r = -((XTilde r.toNNReal ω).ofLp 0 - (ouProc r.toNNReal ω).ofLp 0) -
        (ouPert ((XTilde r.toNNReal ω).ofLp 0) - ouPert ((ouProc r.toNNReal ω).ofLp 0)) := by
      dsimp only [g]; simp only [ouBTilde_0, ouTheta0, one_mul, Matrix.cons_val_fin_one]; ring
    rw [hDr] at hgeq; rw [hgeq]; exact (abs_sub _ _).trans (by rw [abs_neg]; linarith)
  ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; linarith [hD_eq ht, hDt0]
private def ouRestrict (ω : ouOmega) : FinitePathSpace 1 1 :=
  ⟨fun t ↦ ouProc t.1 ω, (ouProc_cont ω).comp continuous_subtype_val⟩
private lemma meas_ouRestrict : Measurable ouRestrict :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦ ((ouProc_sa t.1).mono (ouFilt.le t.1)).measurable
private def ouPPath : Measure (FinitePathSpace 1 1) := ouP.map ouRestrict
private def ouQPath : Measure (FinitePathSpace 1 1) := ouQ.map ouRestrict
private instance : IsProbabilityMeasure ouPPath := ⟨by
  rw [ouPPath, Measure.map_apply meas_ouRestrict .univ, Set.preimage_univ, measure_univ]⟩
private instance : IsProbabilityMeasure ouQPath := ⟨by
  rw [ouQPath, Measure.map_apply meas_ouRestrict .univ, Set.preimage_univ, measure_univ]⟩
private lemma ouQPath_ac : ouQPath ≪ ouPPath := ouQ_girsanov.2.1.map meas_ouRestrict
private lemma ouPPath_ac : ouPPath ≪ ouQPath := ouQ_girsanov.2.2.1.map meas_ouRestrict
end OUConstruction

/-! ### Section 3: Invariant Densities, Fokker–Planck, and Tail RER Bounds -/
section InvariantDensities

private def ouRefD1 (r : ℝ) : ℝ := (Real.sqrt Real.pi)⁻¹ * Real.exp (-r ^ 2)
private def ouRefD (y : StateSpace 1) : ℝ := ouRefD1 (y.ofLp 0)
private lemma ouRefD_nn (y : StateSpace 1) : 0 ≤ ouRefD y := by unfold ouRefD ouRefD1; positivity
private lemma ouRefD_intbl : Integrable ouRefD volume := by
  rw [show ouRefD = fun y : StateSpace 1 ↦ ouRefD1 (y.ofLp 0) from rfl, intbl_fin1]
  exact (by simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one :
    Integrable (fun r : ℝ ↦ Real.exp (-r ^ 2)) volume).const_mul _
private lemma ouRefD_int1 : ∫ y, ouRefD y ∂volume = 1 := by
  rw [show ouRefD = fun y : StateSpace 1 ↦ ouRefD1 (y.ofLp 0) from rfl, int_fin1,
    show ouRefD1 = fun r : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-1 * r ^ 2) from
      funext fun r ↦ by simp [ouRefD1], integral_const_mul, integral_gaussian, div_one,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']
private lemma ouRef_fp_unique :
    IsStationaryFokkerPlanck ouB0 ouSigma ouRefD ∧
      ∀ ρ, IsStationaryFokkerPlanck ouB0 ouSigma ρ → ρ =ᵐ[volume] ouRefD := by
  have hd : ∀ r : ℝ, HasDerivAt ouRefD1 (2 * (-r) * ouRefD1 r) r := fun r ↦
    (((hasDerivAt_pow 2 r).neg.exp).const_mul (Real.sqrt Real.pi)⁻¹).congr_deriv
      (by simp [ouRefD1]; ring)
  have hpos : ∀ r : ℝ, 0 < ouRefD1 r := fun r ↦ by unfold ouRefD1; positivity
  have hbdd : ∃ C : ℝ, ∀ r : ℝ, ouRefD1 r ≤ C := ⟨1, fun r ↦
    (mul_le_mul (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])))
      (Real.exp_le_one_iff.mpr (by nlinarith)) (Real.exp_pos _).le zero_le_one).trans_eq
      (mul_one _)⟩
  have hint1 : Integrable ouRefD1 volume := intbl_fin1.mp ouRefD_intbl
  have hone1 : ∫ r, ouRefD1 r ∂volume = 1 := by rw [← int_fin1]; exact ouRefD_int1
  exact ⟨isStationaryFokkerPlanck_oneD ouB0 ouSigma (fun r ↦ -r) ouRefD1
      (fun _ ↦ rfl) (fun _ ↦ rfl) continuous_neg (fun r ↦ (hpos r).le) hint1 hone1 hd,
    unique_isStationaryFokkerPlanck_oneD ouB0 ouSigma (fun r ↦ -r) ouRefD1
      (fun _ ↦ rfl) (fun _ ↦ rfl) continuous_neg (fun r ↦ (hpos r).le) hint1 hone1 hd hpos hbdd⟩
private def ouRefMeas : Measure (StateSpace 1) :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (ouRefD y))
private instance : IsProbabilityMeasure ouRefMeas := ⟨by
  rw [ouRefMeas, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ouRefD_intbl (.of_forall ouRefD_nn),
    ouRefD_int1, ENNReal.ofReal_one]⟩
private def ouWTheta (θ : EuclideanSpace ℝ (Fin 1)) (r : ℝ) : ℝ :=
  Real.exp (-r ^ 2 - 2 * θ.ofLp 0 * ouAnti r)
private lemma cont_ouWTheta (θ : EuclideanSpace ℝ (Fin 1)) : Continuous (ouWTheta θ) := by
  unfold ouWTheta
  exact Real.continuous_exp.comp ((continuous_pow 2).neg.sub (continuous_const.mul cont_ouAnti))
private lemma ouWTheta_intbl {θ : EuclideanSpace ℝ (Fin 1)} (hθ : 0 ≤ θ.ofLp 0) :
    Integrable (ouWTheta θ) volume := by
  refine (by simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one :
    Integrable (fun r : ℝ ↦ Real.exp (-r ^ 2)) volume).mono'
    (cont_ouWTheta θ).aestronglyMeasurable (.of_forall fun r ↦ ?_)
  rw [Real.norm_eq_abs, ouWTheta, abs_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (by nlinarith [ouAnti_nn r])
private def ouZTheta (θ : EuclideanSpace ℝ (Fin 1)) : ℝ := ∫ r, ouWTheta θ r ∂volume
private lemma exp_neg1_le_ouZTheta {θ : EuclideanSpace ℝ (Fin 1)} (hθ : 0 ≤ θ.ofLp 0) :
    Real.exp (-1) ≤ ouZTheta θ := by
  rw [ouZTheta, show Real.exp (-1) = ∫ _ in Set.Icc (0 : ℝ) 1, Real.exp (-1) ∂volume by simp]
  refine (setIntegral_mono_on (integrableOn_const (by simp)) (ouWTheta_intbl hθ).integrableOn
    measurableSet_Icc fun r hr ↦ ?_).trans (setIntegral_le_integral (ouWTheta_intbl hθ)
      (.of_forall fun _ ↦ (Real.exp_pos _).le))
  rw [ouWTheta, ouAnti_zero (hr.2.trans (by norm_num)), mul_zero, sub_zero]
  exact Real.exp_le_exp.mpr (by linarith [show r ^ 2 ≤ 1 by nlinarith [hr.1, hr.2]])
private lemma ouZTheta_pos {θ : EuclideanSpace ℝ (Fin 1)} (hθ : 0 ≤ θ.ofLp 0) :
    0 < ouZTheta θ := (Real.exp_pos (-1)).trans_le (exp_neg1_le_ouZTheta hθ)
private def ouPiTheta1 (θ : EuclideanSpace ℝ (Fin 1)) (r : ℝ) : ℝ :=
  (ouZTheta θ)⁻¹ * ouWTheta θ r
private def ouPiTheta (θ : EuclideanSpace ℝ (Fin 1)) (y : StateSpace 1) : ℝ :=
  ouPiTheta1 θ (y.ofLp 0)
private lemma ouPiTheta_fp_unique {θ : EuclideanSpace ℝ (Fin 1)} (hθ : 0 ≤ θ.ofLp 0) :
    IsStationaryFokkerPlanck (ouBTilde θ) ouSigma (ouPiTheta θ) ∧
      ∀ ρ, IsStationaryFokkerPlanck (ouBTilde θ) ouSigma ρ → ρ =ᵐ[volume] ouPiTheta θ := by
  let b1D : ℝ → ℝ := fun r ↦ -r - θ.ofLp 0 * ouPert r
  have hb : ∀ y, (ouBTilde θ y).ofLp 0 = b1D (y.ofLp 0) := fun y ↦ ouBTilde_0 θ y
  have hbc : Continuous b1D := continuous_neg.sub (continuous_const.mul cont_ouPert)
  have hpos : ∀ r, 0 < ouPiTheta1 θ r :=
    fun r ↦ mul_pos (inv_pos.mpr (ouZTheta_pos hθ)) (Real.exp_pos _)
  have hint : Integrable (ouPiTheta1 θ) volume := (ouWTheta_intbl hθ).const_mul _
  have hone : ∫ r, ouPiTheta1 θ r ∂volume = 1 := by
    dsimp only [ouPiTheta1]; rw [integral_const_mul, ← ouZTheta]
    exact inv_mul_cancel₀ (ouZTheta_pos hθ).ne'
  have hd : ∀ r, HasDerivAt (ouPiTheta1 θ) (2 * b1D r * ouPiTheta1 θ r) r := fun r ↦ by
    have hd_arg : HasDerivAt (fun s : ℝ ↦ -s ^ 2 - 2 * θ.ofLp 0 * ouAnti s)
        (-2 * r - 2 * θ.ofLp 0 * ouPert r) r := by
      convert ((hasDerivAt_pow 2 r).neg).sub ((hasDeriv_ouAnti r).const_mul (2 * θ.ofLp 0))
        using 1
      ring
    exact ((hd_arg.exp).const_mul (ouZTheta θ)⁻¹).congr_deriv
      (by dsimp only [ouPiTheta1, ouWTheta, b1D]; ring)
  have hbdd : ∃ C : ℝ, ∀ r, ouPiTheta1 θ r ≤ C := ⟨Real.exp 1, fun r ↦
    (mul_le_mul ((inv_anti₀ (Real.exp_pos _) (exp_neg1_le_ouZTheta hθ)).trans_eq
      (by rw [Real.exp_neg, inv_inv])) (Real.exp_le_one_iff.mpr (by nlinarith [ouAnti_nn r]))
      (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq (mul_one _)⟩
  exact ⟨isStationaryFokkerPlanck_oneD (ouBTilde θ) ouSigma b1D (ouPiTheta1 θ)
      hb (fun _ ↦ rfl) hbc (fun r ↦ (hpos r).le) hint hone hd,
    unique_isStationaryFokkerPlanck_oneD (ouBTilde θ) ouSigma b1D (ouPiTheta1 θ)
      hb (fun _ ↦ rfl) hbc (fun r ↦ (hpos r).le) hint hone hd hpos hbdd⟩
private def ouSurrD (y : StateSpace 1) : ℝ := ouPiTheta ouTheta0 y
private lemma ouSurrD_fp : IsStationaryFokkerPlanck (ouBTilde ouTheta0) ouSigma ouSurrD :=
  (ouPiTheta_fp_unique ouTheta0_mem.1.le).1
private lemma ouSurrD_nn (y : StateSpace 1) : 0 ≤ ouSurrD y := by
  have h := ouSurrD_fp; rw [isStationaryFokkerPlanck_def] at h; exact h.1 y
private lemma ouSurrD_intbl : Integrable ouSurrD volume := by
  have h := ouSurrD_fp; rw [isStationaryFokkerPlanck_def] at h; exact h.2.1
private lemma ouSurrD_int1 : ∫ y, ouSurrD y ∂volume = 1 := by
  have h := ouSurrD_fp; rw [isStationaryFokkerPlanck_def] at h; exact h.2.2.1
private def ouSurrMeas : Measure (StateSpace 1) :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (ouSurrD y))
private instance : IsProbabilityMeasure ouSurrMeas := ⟨by
  rw [ouSurrMeas, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ouSurrD_intbl (.of_forall ouSurrD_nn),
    ouSurrD_int1, ENNReal.ofReal_one]⟩
private lemma rer_le_of_bd {ρ1D : ℝ → ℝ} (hρ_c : Continuous ρ1D) (hρ_nn : ∀ r, 0 ≤ ρ1D r)
    {C : ℝ} (hC : C ≤ 18) (hC_nn : 0 ≤ C) (hρ_le : ∀ r, ρ1D r ≤ C * Real.exp (-r ^ 2)) :
    relativeEntropyRate ouB0 (ouBTilde ouTheta0) ouSigma
        (volume.withDensity (fun y ↦ ENNReal.ofReal (ρ1D (y.ofLp 0)))) ≤
      (1 / 2 : ℝ) * Real.exp (-81) := by
  let ρ (y : StateSpace 1) : ℝ := ρ1D (y.ofLp 0)
  have hsum (y : StateSpace 1) :
      ∑ j : Fin 1, ((ouSigma y).pinv *ᵥ (ouB0 y - ouBTilde ouTheta0 y).ofLp) j ^ 2 =
        ouPert (y.ofLp 0) ^ 2 := by simp [ouSigma, Matrix.pinv_one, ouB0, ouBTilde_0, ouTheta0]
  rw [relativeEntropyRate_def]; simp_rw [hsum]
  have hhof : AEMeasurable (fun y : StateSpace 1 ↦ ENNReal.ofReal (ρ y)) volume :=
    (ENNReal.measurable_ofReal.comp
      (hρ_c.comp (PiLp.continuous_apply 2 _ 0)).measurable).aemeasurable
  have hwd : (∫ y, ouPert (y.ofLp 0) ^ 2 ∂(volume.withDensity fun y ↦ ENNReal.ofReal (ρ y))) =
      ∫ y, ρ y * ouPert (y.ofLp 0) ^ 2 ∂volume := by
    rw [← setIntegral_univ, setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hhof.restrict
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ MeasurableSet.univ, setIntegral_univ]
    exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hρ_nn _)])
  rw [hwd, show (∫ y : StateSpace 1, ρ y * ouPert (y.ofLp 0) ^ 2 ∂volume) =
    ∫ r : ℝ, ρ1D r * ouPert r ^ 2 ∂volume from int_fin1 (g := fun r ↦ ρ1D r * ouPert r ^ 2)]
  have hint_exp : Integrable (fun r : ℝ ↦ C * Real.exp (-r ^ 2)) volume :=
    (by simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one :
      Integrable (fun r : ℝ ↦ Real.exp (-r ^ 2)) volume).const_mul C
  have hpt_le (r : ℝ) : ρ1D r * ouPert r ^ 2 ≤ C * Real.exp (-r ^ 2) :=
    (mul_le_of_le_one_right (hρ_nn r) (by nlinarith [ouPert_nn r, ouPert_le1 r])).trans (hρ_le r)
  have hint_prod : Integrable (fun r : ℝ ↦ ρ1D r * ouPert r ^ 2) volume := by
    refine hint_exp.mono'
      (hρ_c.mul (cont_ouPert.pow 2)).aestronglyMeasurable (.of_forall fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hρ_nn r) (sq_nonneg _))]; exact hpt_le r
  have hIoi : (∫ r : ℝ, ρ1D r * ouPert r ^ 2 ∂volume) =
      ∫ r in Set.Ioi (9 : ℝ), ρ1D r * ouPert r ^ 2 ∂volume := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (9 : ℝ)), setIntegral_union
      (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_prod.integrableOn hint_prod.integrableOn,
      setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by simp [ouPert_zero hr], zero_add]
  have hle_exp : ∫ r in Set.Ioi (9 : ℝ), ρ1D r * ouPert r ^ 2 ∂volume ≤
      C * ∫ r in Set.Ioi (9 : ℝ), Real.exp (-r ^ 2) ∂volume := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint_prod.integrableOn hint_exp.integrableOn measurableSet_Ioi
      fun r _ ↦ hpt_le r
  have htail : C * ∫ r in Set.Ioi (9 : ℝ), Real.exp (-r ^ 2) ∂volume ≤ Real.exp (-81) := calc
    C * ∫ r in Set.Ioi (9 : ℝ), Real.exp (-r ^ 2) ∂volume ≤
        C * ((1 / 18 : ℝ) * Real.exp (-81)) := mul_le_mul_of_nonneg_left gaussian_tail_bd hC_nn
    _ = (C / 18) * Real.exp (-81) := by ring
    _ ≤ 1 * Real.exp (-81) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = Real.exp (-81) := one_mul _
  linarith [hIoi, hle_exp, htail]
private lemma ouRef_rer_le :
    relativeEntropyRate ouB0 (ouBTilde ouTheta0) ouSigma ouRefMeas ≤ (1 / 2 : ℝ) * Real.exp (-81) :=
  rer_le_of_bd (by unfold ouRefD1; fun_prop) (fun r ↦ by unfold ouRefD1; positivity)
    (by norm_num) zero_le_one fun r ↦ by
      simpa [ouRefD1] using mul_le_mul_of_nonneg_right
        (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])))
        (Real.exp_pos _).le
private lemma ouSurr_rer_le :
    relativeEntropyRate ouB0 (ouBTilde ouTheta0) ouSigma ouSurrMeas ≤
      (1 / 2 : ℝ) * Real.exp (-81) := by
  have hθ0 : 0 ≤ ouTheta0.ofLp 0 := ouTheta0_mem.1.le
  have hZ_inv : (ouZTheta ouTheta0)⁻¹ ≤ Real.exp 1 :=
    (inv_anti₀ (Real.exp_pos _) (exp_neg1_le_ouZTheta hθ0)).trans_eq
      (by rw [Real.exp_neg, inv_inv])
  exact rer_le_of_bd (continuous_const.mul (cont_ouWTheta ouTheta0))
    (fun r ↦ mul_nonneg (inv_nonneg.mpr (ouZTheta_pos hθ0).le) (Real.exp_pos _).le)
    (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le fun r ↦
      mul_le_mul hZ_inv (Real.exp_le_exp.mpr (by nlinarith [ouAnti_nn r]))
        (Real.exp_pos _).le (Real.exp_pos _).le
end InvariantDensities

/-! ### Section 4: Path Functional `φ₁`, Moment Bounds, and Observable Error Gap -/
section ObservableBounds

private def ouPhi1 (Y : FinitePathSpace 1 1) : ℝ :=
  ∫ s in Set.Ioc (0 : ℝ≥0) 1, (Y ⟨min s 1, ⟨zero_le, min_le_right _ _⟩⟩).ofLp 0 ∂nnvolume
private lemma ouPhi1_eval_cont (Y : FinitePathSpace 1 1) :
    Continuous (fun s : ℝ≥0 ↦ (Y ⟨min s 1, ⟨zero_le, min_le_right _ _⟩⟩).ofLp 0) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
    (Y.continuous.comp ((continuous_id.min continuous_const).subtype_mk _))
private lemma cont_ouPhi1 : Continuous ouPhi1 := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun Y₁ Y₂ ↦ ?_)
  have hi₁ := cont_intOn (ouPhi1_eval_cont Y₁) 1
  have hi₂ := cont_intOn (ouPhi1_eval_cont Y₂) 1
  rw [NNReal.coe_one, one_mul, Real.dist_eq, ouPhi1, ouPhi1, ← integral_sub hi₁ hi₂]
  refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on (hi₁.sub hi₂).abs
    (const_intOn 1 (dist Y₁ Y₂)) measurableSet_Ioc fun s _ ↦ ?_).trans_eq
    (by rw [const_setInt, NNReal.coe_one, one_mul]))
  exact (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le ((Y₁ - Y₂)
    ⟨min s 1, ⟨zero_le, min_le_right _ _⟩⟩) 0).trans ((ContinuousMap.norm_coe_le_norm _ _).trans_eq
    (dist_eq_norm Y₁ Y₂).symm))
private lemma ouPhi1_ouRestrict (ω : ouOmega) :
    ouPhi1 (ouRestrict ω) = ∫ s in Set.Ioc (0 : ℝ≥0) 1, (ouProc s ω).ofLp 0 ∂nnvolume :=
  setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [ouRestrict, min_eq_left hs.2]
private lemma bm_pred {P : Measure ouOmega} {W : ℝ≥0 → ouOmega → ℝ}
    (hW : IsFilteredPreBrownianReal ouFilt W P) (hc : ∀ ω, Continuous (fun t ↦ W t ω)) :
    IsStronglyPredictable ouFilt W :=
  StronglyAdapted.isStronglyPredictable_of_continuous (fun s ↦ (hW.adapted s).stronglyMeasurable) hc
private lemma bm_sq_eval {P : Measure ouOmega} {W : ℝ≥0 → ouOmega → ℝ}
    (hW : IsFilteredPreBrownianReal ouFilt W P) (s : ℝ≥0) : ∫ ω, W s ω ^ 2 ∂P = (s : ℝ) := by
  have hlaw := hW.hasLaw_eval s
  rw [(integral_map hlaw.aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable).symm,
    hlaw.map_eq, integral_sq_gaussianReal]; ring
private lemma bm_prod_memLp {P : Measure ouOmega} {W : ℝ≥0 → ouOmega → ℝ}
    (hW : IsFilteredPreBrownianReal ouFilt W P) (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (T : ℝ≥0) :
    MemLp (Function.uncurry W) 2 ((nnvolume.restrict (Set.Ioc 0 T)).prod P) := by
  simpa only [timeMeasure_def, ← nnvolume_def] using
    (hW.brownianIntegrable_self (bm_pred hW hc)).memLp_timeMeasure T
private lemma bm_sq_Ioc_mom {P : Measure ouOmega} [IsProbabilityMeasure P]
    {W : ℝ≥0 → ouOmega → ℝ} (hW : IsFilteredPreBrownianReal ouFilt W P)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) :
    Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) 1, W s ω ^ 2 ∂nnvolume) P ∧
      ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) 1, W s ω ^ 2 ∂nnvolume) ∂P ≤ 1 := by
  have := fin_nnvol 1
  have hint_sq := (bm_prod_memLp hW hc 1).integrable_sq
  refine ⟨hint_sq.integral_prod_right, ?_⟩
  have hswap := (integral_prod_symm _ hint_sq).symm.trans (integral_prod _ hint_sq)
  change ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) 1, W s ω ^ 2 ∂nnvolume) ∂P =
    ∫ s in Set.Ioc (0 : ℝ≥0) 1, (∫ ω, W s ω ^ 2 ∂P) ∂nnvolume at hswap
  rw [hswap, setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ bm_sq_eval hW s]
  exact (setIntegral_mono_on (cont_intOn NNReal.continuous_coe 1) (const_intOn 1 1)
    measurableSet_Ioc fun s hs ↦ by exact_mod_cast hs.2).trans_eq (by rw [const_setInt]; simp)
private lemma ou_path_l2_bound {P : Measure ouOmega} [IsProbabilityMeasure P]
    {W : ℝ≥0 → ouOmega → ℝ} (hW : IsFilteredPreBrownianReal ouFilt W P)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω))
    {P_path : Measure (FinitePathSpace 1 1)} (hP_eq : P_path = P.map ouRestrict) {c : ℝ}
    (hrep : ∀ t ≤ (1 : ℝ≥0), ∀ ω, |(ouProc t ω).ofLp 0| ≤
      (50 + c) + (|W t ω| + ∫ s in Set.Ioc (0 : ℝ≥0) 1, |W s ω| ∂nnvolume)) :
    MemLp ouPhi1 2 P_path ∧ ∫ Y, ouPhi1 Y ^ 2 ∂P_path ≤ 2 * (50 + c) ^ 2 + 8 := by
  obtain ⟨hsq_int, hsq_le⟩ := bm_sq_Ioc_mom hW hc
  have hpt (ω : ouOmega) : ouPhi1 (ouRestrict ω) ^ 2 ≤
      2 * (50 + c) ^ 2 + 8 * ∫ s in Set.Ioc (0 : ℝ≥0) 1, W s ω ^ 2 ∂nnvolume := by
    have hI_int := cont_intOn (hc ω).abs 1
    have hc_int := cont_intOn ((PiLp.continuous_apply 2 _ 0).comp (ouProc_cont ω)) 1
    let Cw := ∫ r in Set.Ioc (0 : ℝ≥0) 1, |W r ω| ∂nnvolume
    have hconst_le := setIntegral_mono_on hc_int.abs
      ((const_intOn 1 (50 + c)).add (hI_int.add (const_intOn 1 Cw)))
      measurableSet_Ioc fun t ht ↦ hrep t ht.2 ω
    dsimp only [Pi.add_apply, Function.comp_apply] at hconst_le
    rw [integral_add (f := fun _ ↦ 50 + c) (g := fun s ↦ |W s ω| + Cw)
        (const_intOn 1 (50 + c)) (hI_int.add (const_intOn 1 Cw)),
      integral_add (f := fun s ↦ |W s ω|) (g := fun _ ↦ Cw) hI_int (const_intOn 1 Cw),
      const_setInt, const_setInt, NNReal.coe_one, one_mul, one_mul] at hconst_le
    have habs : |ouPhi1 (ouRestrict ω)| ≤ (50 + c) + 2 * Cw := by
      rw [ouPhi1_ouRestrict]; exact abs_integral_le_integral_abs.trans (by linarith)
    have hcs2 := sq_setInt_le (hc ω).abs; simp_rw [sq_abs] at hcs2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) habs 2; rw [sq_abs] at h1
    nlinarith [sq_nonneg ((50 + c) - 2 * Cw), h1, hcs2]
  have hint_rhs : Integrable (fun ω ↦ 2 * (50 + c) ^ 2 +
      8 * ∫ s in Set.Ioc (0 : ℝ≥0) 1, W s ω ^ 2 ∂nnvolume) P :=
    (integrable_const _).add (hsq_int.const_mul 8)
  have hcomp : Integrable (fun ω ↦ ouPhi1 (ouRestrict ω) ^ 2) P :=
    hint_rhs.mono' (((cont_ouPhi1.measurable.comp meas_ouRestrict).pow_const
      2).aestronglyMeasurable) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨by rw [hP_eq]; exact (memLp_map_measure_iff cont_ouPhi1.aestronglyMeasurable
    meas_ouRestrict.aemeasurable).mpr ((memLp_two_iff_integrable_sq
      ((cont_ouPhi1.measurable.comp meas_ouRestrict).aestronglyMeasurable)).mpr hcomp), ?_⟩
  rw [hP_eq, show (fun Y : FinitePathSpace 1 1 ↦ ouPhi1 Y ^ 2) = ouPhi1 ^ 2 from rfl,
    integral_map meas_ouRestrict.aemeasurable (cont_ouPhi1.pow 2).aestronglyMeasurable]
  dsimp only [Pi.pow_apply]
  have hmono := integral_mono hcomp hint_rhs hpt
  rw [integral_add (f := fun _ ↦ 2 * (50 + c) ^ 2) (integrable_const _) (hsq_int.const_mul 8),
    integral_const_mul (8 : ℝ), integral_const, smul_eq_mul, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_mul] at hmono
  linarith
private lemma exp_ker_le {g : ℝ≥0 → ℝ} (hg : Continuous g) {t : ℝ≥0} (ht : t ≤ 1) :
    ∫ s in Set.Ioc (0 : ℝ≥0) t, |Real.exp (-((t : ℝ) - (s : ℝ))) * g s| ∂nnvolume ≤
      ∫ s in Set.Ioc (0 : ℝ≥0) 1, |g s| ∂nnvolume := by
  have ha := cont_intOn ((Real.continuous_exp.comp
    ((continuous_const (y := (t : ℝ))).sub NNReal.continuous_coe).neg).mul hg) t
  have hb := cont_intOn hg.abs 1
  calc ∫ s in Set.Ioc (0 : ℝ≥0) t, |Real.exp (-((t : ℝ) - (s : ℝ))) * g s| ∂nnvolume
      ≤ ∫ s in Set.Ioc (0 : ℝ≥0) t, |g s| ∂nnvolume := by
        refine setIntegral_mono_on ha.abs (hb.mono_set (Set.Ioc_subset_Ioc_right ht))
          measurableSet_Ioc fun s hs ↦ ?_
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (by linarith [show (s : ℝ) ≤ (t : ℝ) from hs.2]))
    _ ≤ ∫ s in Set.Ioc (0 : ℝ≥0) 1, |g s| ∂nnvolume :=
        setIntegral_mono_set hb (.of_forall fun _ ↦ abs_nonneg _)
          (.of_forall fun _ hx ↦ ⟨hx.1, hx.2.trans ht⟩)
private lemma exp_ker_surr_le {s : ℝ≥0} (hs : s ≤ 1) (ω : ouOmega) :
    ∫ r in Set.Ioc (0 : ℝ≥0) s, |Real.exp (-((s : ℝ) - (r : ℝ))) *
        (ouWTilde r ω + ouPert ((ouProc r ω).ofLp 0))| ∂nnvolume ≤
      1 + ∫ r in Set.Ioc (0 : ℝ≥0) 1, |ouWTilde r ω| ∂nnvolume := by
  have hg : Continuous (fun r ↦ ouWTilde r ω + ouPert ((ouProc r ω).ofLp 0)) :=
    (ouWTilde_cont ω).add (cont_ouPert.comp ((PiLp.continuous_apply 2 _ 0).comp (ouProc_cont ω)))
  have hrhs : IntegrableOn (fun r ↦ 1 + |ouWTilde r ω|) (Set.Ioc 0 1) nnvolume :=
    (const_intOn 1 1).add (cont_intOn (ouWTilde_cont ω).abs 1)
  refine (exp_ker_le hg hs).trans ((setIntegral_mono_on (cont_intOn hg.abs 1) hrhs
    measurableSet_Ioc fun r _ ↦ ?_).trans_eq ?_)
  · have hup : |ouPert ((ouProc r ω).ofLp 0)| ≤ 1 := by
      rw [abs_of_nonneg (ouPert_nn _)]; exact ouPert_le1 _
    linarith [abs_add_le (ouWTilde r ω) (ouPert ((ouProc r ω).ofLp 0))]
  · rw [integral_add (const_intOn 1 1) (cont_intOn (ouWTilde_cont ω).abs 1),
      const_setInt, NNReal.coe_one, mul_one]
private lemma ouPert_meas : Measurable (fun p : ℝ≥0 × ouOmega ↦ ouPert ((ouProc p.1 p.2).ofLp 0)) :=
  cont_ouPert.measurable.comp ((PiLp.continuous_apply 2 _ 0).measurable.comp
    ((ouProc_pred.mono ouFilt.predictable_le_prod).measurable))
private lemma ouPert_mean_Q_ge {s : ℝ≥0} (hs : s ≤ 1) :
    (1 / 2 : ℝ) ≤ ∫ ω, ouPert ((ouProc s ω).ofLp 0) ∂ouQ := by
  have hWQ := ouQ_girsanov.2.2.2.1
  obtain ⟨hsq_int, hsq_le⟩ := bm_sq_Ioc_mom hWQ ouWTilde_cont
  have hWs_sq : Integrable (fun ω ↦ ouWTilde s ω ^ 2) ouQ :=
    ((hWQ.hasLaw_eval s).memLp (memLp_id_gaussianReal 2)).integrable_sq
  let Z : ouOmega → ℝ :=
    fun ω ↦ ouWTilde s ω ^ 2 + ∫ r in Set.Ioc (0 : ℝ≥0) 1, ouWTilde r ω ^ 2 ∂nnvolume
  have hZ_int : Integrable Z ouQ := hWs_sq.add hsq_int
  have hZ_le : ∫ ω, Z ω ∂ouQ ≤ 2 := by
    rw [integral_add hWs_sq hsq_int, bm_sq_eval hWQ s]
    linarith [show (s : ℝ) ≤ 1 from hs, hsq_le]
  have hWT_sm : StronglyMeasurable (fun p : ouOmega × ℝ≥0 ↦ ouWTilde p.2 p.1 ^ 2) :=
    (continuous_pow 2).comp_stronglyMeasurable (((bm_pred hWQ ouWTilde_cont).mono
      ouFilt.predictable_le_prod).comp_measurable measurable_swap)
  have hZ_meas : Measurable Z := ((continuous_pow 2).measurable.comp
    ((hWQ.adapted s).mono (ouFilt.le s) le_rfl)).add hWT_sm.integral_prod_right'.measurable
  let B : Set ouOmega := {ω | 6 ≤ Z ω}
  have hB_meas : MeasurableSet B := measurableSet_le measurable_const hZ_meas
  have hB_le : ouQ.real B ≤ 1 / 3 := by
    have hm := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦ add_nonneg (sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)) hZ_int 6
    change 6 * ouQ.real B ≤ ∫ ω, Z ω ∂ouQ at hm; linarith
  let A : Set ouOmega := {ω | Z ω < 6}
  have hA_meas : MeasurableSet A := measurableSet_lt hZ_meas measurable_const
  have hA_ge : (1 / 2 : ℝ) ≤ ouQ.real A := by
    have hprob := measureReal_add_measureReal_compl (μ := ouQ) hB_meas
    rw [show Bᶜ = A by ext ω; simp [A, B], show ouQ.real univ =
      1 by simp [Measure.real_def]] at hprob; linarith
  have hpert_int : Integrable (fun ω ↦ ouPert ((ouProc s ω).ofLp 0)) ouQ :=
    Integrable.of_bound (ouPert_meas.comp measurable_prodMk_left).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (ouPert_nn _)]; exact ouPert_le1 _)
  have hge_on_A : ∀ ω ∈ A, (1 : ℝ) ≤ ouPert ((ouProc s ω).ofLp 0) := fun ω (hω : Z ω < 6) ↦ by
    have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-(s : ℝ)) := by
      have h13 : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _)
          (by linarith [Real.exp_one_lt_d9])
      exact h13.trans ((Real.exp_neg 1).symm ▸ Real.exp_le_exp.mpr
        (by linarith [show (s : ℝ) ≤ 1 from hs]))
    have hc_ker : Continuous (fun r : ℝ≥0 ↦ Real.exp (-((s : ℝ) - (r : ℝ))) *
        (ouWTilde r ω + ouPert ((ouProc r ω).ofLp 0))) :=
      (Real.continuous_exp.comp ((continuous_const (y := (s : ℝ))).sub
        NNReal.continuous_coe).neg).mul ((ouWTilde_cont ω).add
          (cont_ouPert.comp ((PiLp.continuous_apply 2 _ 0).comp (ouProc_cont ω))))
    have hint_le : ∫ r in Set.Ioc (0 : ℝ≥0) s, Real.exp (-((s : ℝ) - (r : ℝ))) *
        (ouWTilde r ω + ouPert ((ouProc r ω).ofLp 0)) ∂nnvolume ≤
        1 + ∫ r in Set.Ioc (0 : ℝ≥0) 1, |ouWTilde r ω| ∂nnvolume :=
      (setIntegral_mono_on (cont_intOn hc_ker s) (cont_intOn hc_ker.abs s) measurableSet_Ioc
        fun _ _ ↦ le_abs_self _).trans (exp_ker_surr_le hs ω)
    dsimp only [Z] at hω
    have hI_nn : 0 ≤ ∫ r in Set.Ioc (0 : ℝ≥0) 1, ouWTilde r ω ^ 2 ∂nnvolume :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : |ouWTilde s ω| ≤ 5 / 2 := by
      rw [← sq_abs (ouWTilde s ω)] at hω; nlinarith [abs_nonneg (ouWTilde s ω), hω, hI_nn]
    have hcs := sq_setInt_le (ouWTilde_cont ω).abs; simp_rw [sq_abs] at hcs
    have h2 : ∫ r in Set.Ioc (0 : ℝ≥0) 1, |ouWTilde r ω| ∂nnvolume ≤ 5 / 2 := by
      have hint_nn : 0 ≤ ∫ r in Set.Ioc (0 : ℝ≥0) 1, |ouWTilde r ω| ∂nnvolume :=
        integral_nonneg fun _ ↦ abs_nonneg _
      nlinarith [sq_nonneg (ouWTilde s ω), hcs, hω, hint_nn]
    have h50e : (50 / 3 : ℝ) ≤ Real.exp (-(s : ℝ)) * 50 := by linarith
    have hwt_lb : -|ouWTilde s ω| ≤ ouWTilde s ω := neg_le.mp (neg_le_abs (ouWTilde s ω))
    rw [ouPert_one (by linarith [ouProc_duhamel_Q hs ω, h50e, hint_le, hwt_lb, h1, h2])]
  calc (1 / 2 : ℝ) ≤ ouQ.real A := hA_ge
    _ = ∫ _ in A, (1 : ℝ) ∂ouQ := by simp [Measure.real_def]
    _ ≤ ∫ ω in A, ouPert ((ouProc s ω).ofLp 0) ∂ouQ :=
        setIntegral_mono_on (integrableOn_const (by simp)) hpert_int.integrableOn hA_meas hge_on_A
    _ ≤ ∫ ω, ouPert ((ouProc s ω).ofLp 0) ∂ouQ :=
        setIntegral_le_integral hpert_int (.of_forall fun ω ↦ ouPert_nn _)
private lemma bm_kernel_zero {P : Measure ouOmega} [IsProbabilityMeasure P]
    {W : ℝ≥0 → ouOmega → ℝ} (hW : IsFilteredPreBrownianReal ouFilt W P)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (t : ℝ≥0) :
    Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t,
      Real.exp (-((t : ℝ) - (s : ℝ))) * W s ω ∂nnvolume) P ∧
      ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (-((t : ℝ) - (s : ℝ))) * W s ω ∂nnvolume) ∂P =
        0 := by
  have := fin_nnvol t
  have hWm := (bm_prod_memLp hW hc t).integrable one_le_two
  have hker : Integrable (fun p : ℝ≥0 × ouOmega ↦ Real.exp (-((t : ℝ) - (p.1 : ℝ))) * W p.1 p.2)
      ((nnvolume.restrict (Set.Ioc 0 t)).prod P) := by
    refine hWm.abs.mono' (((Real.continuous_exp.comp ((continuous_const (y := (t : ℝ))).sub
      NNReal.continuous_coe).neg).comp continuous_fst).aestronglyMeasurable.mul
      hWm.aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by linarith [show (p.1 : ℝ) ≤ (t : ℝ) from hp.2]))
  refine ⟨hker.integral_prod_right, ?_⟩
  have hswap := (integral_prod_symm _ hker).symm.trans (integral_prod _ hker)
  change ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (-((t : ℝ) - (s : ℝ))) * W s ω ∂nnvolume) ∂P =
    ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ ω, Real.exp (-((t : ℝ) - (s : ℝ))) * W s ω ∂P) ∂nnvolume at hswap
  rw [hswap]; exact setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ by
    rw [integral_const_mul, hW.integral_eval s, mul_zero]
private lemma ouProc_prod_integrable {P : Measure ouOmega} [IsProbabilityMeasure P]
    {W : ℝ≥0 → ouOmega → ℝ} (hW : IsFilteredPreBrownianReal ouFilt W P)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) {c : ℝ}
    (hrep : ∀ t ≤ (1 : ℝ≥0), ∀ ω, |(ouProc t ω).ofLp 0| ≤
      (50 + c) + (|W t ω| + ∫ s in Set.Ioc (0 : ℝ≥0) 1, |W s ω| ∂nnvolume)) :
    Integrable (fun p : ℝ≥0 × ouOmega ↦ (ouProc p.1 p.2).ofLp 0)
      ((nnvolume.restrict (Set.Ioc 0 1)).prod P) := by
  have := fin_nnvol 1
  have hWm := ((bm_prod_memLp hW hc 1).integrable one_le_two).abs
  have hI_int : Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) 1, |W s ω| ∂nnvolume) P :=
    hWm.integral_prod_right
  have hint_bnd : Integrable (fun p : ℝ≥0 × ouOmega ↦ (50 + c) +
      (|W p.1 p.2| + ∫ s in Set.Ioc (0 : ℝ≥0) 1, |W s p.2| ∂nnvolume))
      ((nnvolume.restrict (Set.Ioc 0 1)).prod P) :=
    (integrable_const _).add (hWm.add (hI_int.comp_snd (nnvolume.restrict (Set.Ioc 0 1))))
  have hsm : StronglyMeasurable (fun p : ℝ≥0 × ouOmega ↦ (ouProc p.1 p.2).ofLp 0) :=
    (PiLp.continuous_apply 2 _ 0).comp_stronglyMeasurable
      (ouProc_pred.mono ouFilt.predictable_le_prod)
  refine hint_bnd.mono' hsm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with p hp
  rw [Real.norm_eq_abs]
  exact hrep p.1 hp.2 p.2
private lemma ouProc_bd_P (t : ℝ≥0) (ht : t ≤ 1) (ω : ouOmega) :
    |(ouProc t ω).ofLp 0| ≤
      (50 + 0) + (|ouW t ω| + ∫ s in Set.Ioc (0 : ℝ≥0) 1, |ouW s ω| ∂nnvolume) := by
  have h50 : |Real.exp (-(t : ℝ)) * 50| ≤ 50 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by norm_num) (Real.exp_le_one_iff.mpr (by simp))
  have hw := abs_integral_le_integral_abs.trans (exp_ker_le (ouW_cont ω) ht)
  rw [ouProc_0, add_zero]
  linarith [abs_sub (Real.exp (-(t : ℝ)) * 50 + ouW t ω)
    (∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (-((t : ℝ) - (s : ℝ))) * ouW s ω ∂nnvolume),
    abs_add_le (Real.exp (-(t : ℝ)) * 50) (ouW t ω), h50, hw]
private lemma ouProc_bd_Q (t : ℝ≥0) (ht : t ≤ 1) (ω : ouOmega) :
    |(ouProc t ω).ofLp 0| ≤
      (50 + 1) + (|ouWTilde t ω| + ∫ s in Set.Ioc (0 : ℝ≥0) 1, |ouWTilde s ω| ∂nnvolume) := by
  have h50 : |Real.exp (-(t : ℝ)) * 50| ≤ 50 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by norm_num) (Real.exp_le_one_iff.mpr (by simp))
  have hw := abs_integral_le_integral_abs.trans (exp_ker_surr_le ht ω)
  rw [ouProc_duhamel_Q ht ω]
  linarith [abs_sub (Real.exp (-(t : ℝ)) * 50 + ouWTilde t ω)
    (∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (-((t : ℝ) - (s : ℝ))) *
      (ouWTilde s ω + ouPert ((ouProc s ω).ofLp 0)) ∂nnvolume),
    abs_add_le (Real.exp (-(t : ℝ)) * 50) (ouWTilde t ω), h50, hw]
private lemma ouProc_mean_P (t : ℝ≥0) :
    ∫ ω, (ouProc t ω).ofLp 0 ∂ouP = 50 * Real.exp (-(t : ℝ)) := by
  obtain ⟨hker_int, hker_zero⟩ := bm_kernel_zero ouHW ouW_cont t
  have heq : (fun ω ↦ (ouProc t ω).ofLp 0) = fun ω ↦ (Real.exp (-(t : ℝ)) * 50 + ouW t ω) -
      ∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (-((t : ℝ) - (s : ℝ))) * ouW s ω ∂nnvolume := by
    ext ω; rw [ouProc_0]
  have hsum_p : Integrable (fun ω ↦ Real.exp (-(t : ℝ)) * 50 + ouW t ω) ouP :=
    (integrable_const _).add (ouHW.integrable_eval t)
  rw [heq, integral_sub hsum_p hker_int, integral_add (f := fun _ ↦ Real.exp (-(t : ℝ)) * 50)
    (g := fun ω ↦ ouW t ω) (integrable_const _) (ouHW.integrable_eval t), integral_const,
    smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
    ouHW.integral_eval t, hker_zero]
  ring
private lemma ouProc_mean_Q {t : ℝ≥0} (ht : t ≤ 1) :
    ∫ ω, (ouProc t ω).ofLp 0 ∂ouQ = 50 * Real.exp (-(t : ℝ)) -
      ∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (-((t : ℝ) - (s : ℝ))) *
        (∫ ω, ouPert ((ouProc s ω).ofLp 0) ∂ouQ) ∂nnvolume := by
  have hWQ := ouQ_girsanov.2.2.2.1
  obtain ⟨hker_int, hker_zero⟩ := bm_kernel_zero hWQ ouWTilde_cont t
  have := fin_nnvol t
  have hpert_prod : Integrable (fun p : ℝ≥0 × ouOmega ↦
      Real.exp (-((t : ℝ) - (p.1 : ℝ))) * ouPert ((ouProc p.1 p.2).ofLp 0))
      ((nnvolume.restrict (Set.Ioc 0 t)).prod ouQ) := by
    have hm : Measurable (fun p : ℝ≥0 × ouOmega ↦
        Real.exp (-((t : ℝ) - (p.1 : ℝ))) * ouPert ((ouProc p.1 p.2).ofLp 0)) :=
      ((Real.continuous_exp.comp ((continuous_const (y := (t : ℝ))).sub
        NNReal.continuous_coe).neg).measurable.comp measurable_fst).mul ouPert_meas
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (ouPert_nn _)]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (ouPert_le1 _)).trans
      (Real.exp_le_one_iff.mpr (by linarith [show (p.1 : ℝ) ≤ (t : ℝ) from hp.2]))
  have heq : (fun ω ↦ (ouProc t ω).ofLp 0) = fun ω ↦ (Real.exp (-(t : ℝ)) * 50 + ouWTilde t ω -
        ∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (-((t : ℝ) - (s : ℝ))) * ouWTilde s ω ∂nnvolume) -
      ∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (-((t : ℝ) - (s : ℝ))) *
        ouPert ((ouProc s ω).ofLp 0) ∂nnvolume := by
    ext ω; rw [ouProc_duhamel_Q ht ω]
    have hc_e : Continuous (fun s : ℝ≥0 ↦ Real.exp (-((t : ℝ) - (s : ℝ)))) :=
      Real.continuous_exp.comp ((continuous_const (y := (t : ℝ))).sub NNReal.continuous_coe).neg
    have ha : IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (-((t : ℝ) - (s : ℝ))) * ouWTilde s ω)
        (Set.Ioc 0 t) nnvolume := cont_intOn (hc_e.mul (ouWTilde_cont ω)) t
    have hb : IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (-((t : ℝ) - (s : ℝ))) *
        ouPert ((ouProc s ω).ofLp 0)) (Set.Ioc 0 t) nnvolume := cont_intOn
      (hc_e.mul (cont_ouPert.comp ((PiLp.continuous_apply 2 _ 0).comp (ouProc_cont ω)))) t
    simp_rw [mul_add]; rw [integral_add ha hb]; ring
  have hsum_q : Integrable (fun ω ↦ Real.exp (-(t : ℝ)) * 50 + ouWTilde t ω) ouQ :=
    (integrable_const _).add (hWQ.integrable_eval t)
  have hsplit_q : Integrable (fun ω ↦ Real.exp (-(t : ℝ)) * 50 + ouWTilde t ω -
      ∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (-((t : ℝ) - (s : ℝ))) * ouWTilde s ω ∂nnvolume) ouQ :=
    hsum_q.sub hker_int
  have hpi : Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t,
      Real.exp (-((t : ℝ) - (s : ℝ))) * ouPert ((ouProc s ω).ofLp 0) ∂nnvolume) ouQ :=
    hpert_prod.integral_prod_right
  rw [heq, integral_sub hsplit_q hpi, integral_sub hsum_q hker_int,
    integral_add (f := fun _ ↦ Real.exp (-(t : ℝ)) * 50) (g := fun ω ↦ ouWTilde t ω)
      (integrable_const _) (hWQ.integrable_eval t),
    integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
    hWQ.integral_eval t, hker_zero]
  have hswap := (integral_prod_symm _ hpert_prod).symm.trans (integral_prod _ hpert_prod)
  change ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) t, Real.exp (-((t : ℝ) - (s : ℝ))) *
      ouPert ((ouProc s ω).ofLp 0) ∂nnvolume) ∂ouQ =
    ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ ω, Real.exp (-((t : ℝ) - (s : ℝ))) *
      ouPert ((ouProc s ω).ofLp 0) ∂ouQ) ∂nnvolume at hswap
  simp_rw [integral_const_mul] at hswap; rw [hswap]; ring
private lemma ouPhi1_mean_P :
    finitePathObservable ouPPath ouPhi1 =
      ∫ t in Set.Ioc (0 : ℝ≥0) 1, 50 * Real.exp (-(t : ℝ)) ∂nnvolume := by
  rw [finitePathObservable_apply, ouPPath, integral_map meas_ouRestrict.aemeasurable
    cont_ouPhi1.aestronglyMeasurable]
  simp_rw [ouPhi1_ouRestrict]
  have hp := ouProc_prod_integrable ouHW ouW_cont ouProc_bd_P
  have hswap := (integral_prod_symm _ hp).symm.trans (integral_prod _ hp)
  dsimp only at hswap
  rw [hswap]; exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ouProc_mean_P t
private lemma ouPhi1_diff_ge :
    (1 / 24 : ℝ) ≤ finitePathObservable ouPPath ouPhi1 - finitePathObservable ouQPath ouPhi1 := by
  have hWQ := ouQ_girsanov.2.2.2.1
  have hq := ouProc_prod_integrable hWQ ouWTilde_cont ouProc_bd_Q
  have hQ_fubini : finitePathObservable ouQPath ouPhi1 =
      ∫ t in Set.Ioc (0 : ℝ≥0) 1, (∫ ω, (ouProc t ω).ofLp 0 ∂ouQ) ∂nnvolume := by
    rw [finitePathObservable_apply, ouQPath, integral_map meas_ouRestrict.aemeasurable
      cont_ouPhi1.aestronglyMeasurable]
    simp_rw [ouPhi1_ouRestrict]
    exact (integral_prod_symm _ hq).symm.trans (integral_prod _ hq)
  let Δ : ℝ≥0 → ℝ := fun t ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t,
    Real.exp (-((t : ℝ) - (s : ℝ))) * ∫ ω, ouPert ((ouProc s ω).ofLp 0) ∂ouQ ∂nnvolume
  have hP_int : IntegrableOn (fun t : ℝ≥0 ↦ 50 * Real.exp (-(t : ℝ))) (Set.Ioc 0 1) nnvolume :=
    cont_intOn (continuous_const.mul (Real.continuous_exp.comp NNReal.continuous_coe.neg)) 1
  have hQ_int : IntegrableOn (fun t : ℝ≥0 ↦ ∫ ω, (ouProc t ω).ofLp 0 ∂ouQ) (Set.Ioc 0 1)
      nnvolume := hq.integral_prod_left
  have hdiff_eq : finitePathObservable ouPPath ouPhi1 - finitePathObservable ouQPath ouPhi1 =
      ∫ t in Set.Ioc (0 : ℝ≥0) 1, Δ t ∂nnvolume := by
    rw [ouPhi1_mean_P, hQ_fubini, ← integral_sub hP_int hQ_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [ouProc_mean_Q ht.2]; ring
  have hΔ_int : IntegrableOn Δ (Set.Ioc (0 : ℝ≥0) 1) nnvolume :=
    (hP_int.sub hQ_int).congr ((ae_restrict_iff' measurableSet_Ioc).mpr
      (.of_forall fun t ht ↦ by dsimp only [Pi.sub_apply]; rw [ouProc_mean_Q ht.2]; ring))
  have hΔ_nn (t : ℝ≥0) : 0 ≤ Δ t :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ ouPert_nn _)
  have hsub_int : ∫ t in Set.Ioc (1 / 2 : ℝ≥0) 1, Δ t ∂nnvolume ≤
      ∫ t in Set.Ioc (0 : ℝ≥0) 1, Δ t ∂nnvolume :=
    setIntegral_mono_set hΔ_int (.of_forall fun _ ↦ hΔ_nn _)
      (.of_forall fun _ hx ↦ ⟨(by norm_num : (0 : ℝ≥0) ≤ 1 / 2).trans_lt hx.1, hx.2⟩)
  have hexp_lb : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hm_pert : Measurable (fun s : ℝ≥0 ↦ ∫ ω, ouPert ((ouProc s ω).ofLp 0) ∂ouQ) :=
    ouPert_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hpt_lb : ∀ t ∈ Set.Ioc (1 / 2 : ℝ≥0) 1, (1 / 12 : ℝ) ≤ Δ t := fun t ht ↦ by
    have := fin_nnvol t
    have hker_int_s : IntegrableOn (fun s : ℝ≥0 ↦ Real.exp (-((t : ℝ) - (s : ℝ))) *
        ∫ ω, ouPert ((ouProc s ω).ofLp 0) ∂ouQ) (Set.Ioc 0 t) nnvolume := by
      have hm : Measurable (fun s : ℝ≥0 ↦ Real.exp (-((t : ℝ) - (s : ℝ))) *
          ∫ ω, ouPert ((ouProc s ω).ofLp 0) ∂ouQ) :=
        ((Real.continuous_exp.comp ((continuous_const (y := (t : ℝ))).sub
          NNReal.continuous_coe).neg).measurable).mul hm_pert
      refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have h1 : |∫ ω, ouPert ((ouProc s ω).ofLp 0) ∂ouQ| ≤ 1 := by
        have hi_p : Integrable (fun ω ↦ |ouPert ((ouProc s ω).ofLp 0)|) ouQ :=
          Integrable.of_bound (continuous_abs.comp_stronglyMeasurable
            (ouPert_meas.comp measurable_prodMk_left).stronglyMeasurable).aestronglyMeasurable 1
            (.of_forall fun ω ↦ by simp [abs_of_nonneg (ouPert_nn _), ouPert_le1 _])
        simpa [Measure.real_def] using (abs_integral_le_integral_abs).trans (integral_mono hi_p
          (integrable_const _) fun ω ↦ by simpa [abs_of_nonneg (ouPert_nn _)] using ouPert_le1 _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le h1).trans
        (Real.exp_le_one_iff.mpr (by linarith [show (s : ℝ) ≤ (t : ℝ) from hs.2]))
    have hlow : (t : ℝ) * (1 / 6 : ℝ) ≤ Δ t := by
      rw [← const_setInt t (1 / 6 : ℝ)]
      refine setIntegral_mono_on (const_intOn t _) hker_int_s measurableSet_Ioc fun s hs ↦ ?_
      have hexp_s : (1 / 3 : ℝ) ≤ Real.exp (-((t : ℝ) - (s : ℝ))) :=
        hexp_lb.trans (Real.exp_le_exp.mpr (by linarith [show (t : ℝ) ≤ 1 from ht.2, s.coe_nonneg]))
      calc (1 / 6 : ℝ) = (1 / 3) * (1 / 2) := by norm_num
        _ ≤ Real.exp (-((t : ℝ) - (s : ℝ))) * ∫ ω, ouPert ((ouProc s ω).ofLp 0) ∂ouQ :=
          mul_le_mul hexp_s (ouPert_mean_Q_ge (hs.2.trans ht.2)) (by norm_num) (Real.exp_pos _).le
    have ht_ge : (1 / 2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1.le
    linarith
  have hfinal : (1 / 24 : ℝ) ≤ ∫ t in Set.Ioc (1 / 2 : ℝ≥0) 1, Δ t ∂nnvolume := by
    have hconst : (1 / 24 : ℝ) = ∫ _ in Set.Ioc (1 / 2 : ℝ≥0) 1, (1 / 12 : ℝ) ∂nnvolume := by
      simp [Measure.real_def, nnvolume_Ioc]; norm_num
    rw [hconst]
    exact setIntegral_mono_on (integrableOn_const (by rw [nnvolume_Ioc]; simp))
      (hΔ_int.mono_set (Set.Ioc_subset_Ioc_left (by norm_num))) measurableSet_Ioc hpt_lb
  linarith [hdiff_eq, hsub_int, hfinal]
private lemma ou_loss_bounds :
    let Mφ := ∫ Y, ouPhi1 Y ^ 2 ∂ouPPath
    let μ := finitePathObservable ouPPath ouPhi1
    let μTilde := finitePathObservable ouQPath ouPhi1
    let secondMoment : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ ∫ Y, ouPhi1 Y ^ 2 ∂ouQPath
    forwardGOLoss 1 Mφ secondMoment ouB0 ouBTilde ouSigma ouRefMeas ouTheta0 <
        (1 / 2 : ℝ) * (μ - μTilde) ^ 2 ∧
      reverseGOLoss 1 Mφ secondMoment ouB0 ouBTilde ouSigma (fun _ ↦ ouSurrMeas)
        ouTheta0 < (1 / 2 : ℝ) * (μ - μTilde) ^ 2 := by
  intro Mφ μ μTilde secondMoment
  obtain ⟨_, hP_sq⟩ := ou_path_l2_bound ouHW ouW_cont rfl ouProc_bd_P
  obtain ⟨_, hQ_sq⟩ := ou_path_l2_bound ouQ_girsanov.2.2.2.1 ouWTilde_cont rfl ouProc_bd_Q
  have hsum_le : Mφ + secondMoment ouTheta0 ≤ 11000 := by
    dsimp only [Mφ, secondMoment]
    change ∫ Y, ouPhi1 Y ^ 2 ∂(ouP.map ouRestrict) + ∫ Y, ouPhi1 Y ^ 2 ∂(ouQ.map ouRestrict) ≤ 11000
    linarith
  have herr_gt : (1 / 2000 : ℝ) < (1 / 2 : ℝ) * (μ - μTilde) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by norm_num) ouPhi1_diff_ge 2; linarith
  have hbd (ν : Measure (StateSpace 1))
      (hν : relativeEntropyRate ouB0 (ouBTilde ouTheta0) ouSigma ν ≤ (1 / 2 : ℝ) * Real.exp (-81)) :
      (Mφ + secondMoment ouTheta0) * relativeEntropyRate ouB0 (ouBTilde ouTheta0) ouSigma ν <
        1 / 2000 := by
    have hnn : 0 ≤ relativeEntropyRate ouB0 (ouBTilde ouTheta0) ouSigma ν := by
      rw [relativeEntropyRate_def]; exact mul_nonneg (by norm_num)
        (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc (Mφ + secondMoment ouTheta0) * relativeEntropyRate ouB0 (ouBTilde ouTheta0) ouSigma ν
        ≤ 11000 * ((1 / 2 : ℝ) * Real.exp (-81)) := mul_le_mul hsum_le hν hnn (by norm_num)
      _ = 5500 * Real.exp (-81) := by ring
      _ < 1 / 2000 := exp_neg81_bd
  have hfg :
      forwardGOLoss 1 Mφ secondMoment ouB0 ouBTilde ouSigma ouRefMeas ouTheta0 < 1 / 2000 := by
    rw [forwardGOLoss_eq_mul_relativeEntropyRate, one_mul]; exact hbd ouRefMeas ouRef_rer_le
  have hrg : reverseGOLoss 1 Mφ secondMoment ouB0 ouBTilde ouSigma (fun _ ↦ ouSurrMeas)
      ouTheta0 < 1 / 2000 := by
    rw [reverseGOLoss_eq_mul_relativeEntropyRate, one_mul]; exact hbd ouSurrMeas ouSurr_rer_le
  exact ⟨hfg.trans herr_gt, hrg.trans herr_gt⟩
end ObservableBounds

/-! ### Section 5: Refutations, Non-Vacuity Witness, and Stationary Positive Bound -/
section PublicTheorems

private lemma ou_witness_base :
    Nontrivial ouOmega ∧ ouQ ≪ ouP ∧ ouP ≪ ouQ ∧
    IsProbabilityMeasure ouPPath ∧ IsProbabilityMeasure ouQPath ∧
    ouQPath ≪ ouPPath ∧ ouPPath ≪ ouQPath ∧
    ouPPath = ouP.map (fun ω ↦ ⟨fun t ↦ ouProc t.1 ω,
      (ouProc_cont ω).comp continuous_subtype_val⟩) ∧
    ouQPath = ouQ.map (fun ω ↦ ⟨fun t ↦ ouProc t.1 ω,
      (ouProc_cont ω).comp continuous_subtype_val⟩) ∧
    UniqueStrongSolutionAndInvariantDensity ouHB ouB0 ouSigma ouX0 ouProc ouRefD ∧
    EllipticityCondition ouSigma 1 ∧ IsOpen ouThetaSet ∧ ouTheta0 ∈ ouThetaSet ∧
    Function.Injective ouBTilde ∧
    (∀ θ ∈ ouThetaSet, Measurable (fun y ↦ ouB0 y - ouBTilde θ y) ∧
      (∃ C : ℝ, ∀ y, ‖ouB0 y - ouBTilde θ y‖ ≤ C) ∧
      ∃ piθ, IsStationaryFokkerPlanck (ouBTilde θ) ouSigma piθ ∧
        ∀ ρ, IsStationaryFokkerPlanck (ouBTilde θ) ouSigma ρ → ρ =ᵐ[volume] piθ) ∧
    IsFilteredPreBrownianReal ouFilt ouWTilde ouQ ∧ IsBrownianReal ouWTilde ouQ ∧
    (∀ t ≤ (1 : ℝ≥0), ∀ ω, (ouProc t ω).ofLp 0 = ouX0.ofLp 0 +
      (∫ s in Set.Ioc (0 : ℝ≥0) t, (ouBTilde ouTheta0 (ouProc s ω)).ofLp 0 ∂nnvolume) +
      ouWTilde t ω) ∧
    (∃ (hBQ : IsFilteredIndepPreBrownian ouFilt (fun _ ↦ ouWTilde) ouQ)
       (XTilde : ℝ≥0 → ouOmega → StateSpace 1),
      UniqueStrongSolutionAndInvariantDensity hBQ (ouBTilde ouTheta0) ouSigma ouX0 XTilde
        ouSurrD ∧ ∀ᵐ ω ∂ouQ, ∀ t ≤ (1 : ℝ≥0), XTilde t ω = ouProc t ω) ∧
    (∃ f : StateSpace 1 → ℝ, Continuous f ∧ ∀ Y, ouPhi1 Y =
      ∫ s in Set.Ioc (0 : ℝ≥0) 1, f (Y ⟨min s 1, ⟨zero_le, min_le_right _ _⟩⟩) ∂nnvolume) ∧
    Continuous ouPhi1 ∧ MemLp ouPhi1 2 ouPPath ∧ MemLp ouPhi1 2 ouQPath ∧
    ∫ Y, ouPhi1 Y ^ 2 ∂ouPPath ≤ ∫ Y, ouPhi1 Y ^ 2 ∂ouPPath := by
  obtain ⟨XTilde, hX_sol, hX_uniq, hX_eq⟩ := ouSurr_sol_agrees
  obtain ⟨hSurr_fp, hSurr_uniq⟩ := ouPiTheta_fp_unique ouTheta0_mem.1.le
  exact ⟨inferInstance, ouQ_girsanov.2.1, ouQ_girsanov.2.2.1, inferInstance, inferInstance,
    ouQPath_ac, ouPPath_ac, rfl, rfl,
    ⟨ouProc_sol, ouProc_uniq, ouRef_fp_unique.1, ouRef_fp_unique.2⟩,
    ouSigma_elliptic, ouThetaSet_open, ouTheta0_mem, ouBTilde_inj,
    fun θ hθ ↦ ⟨(ouBTilde_diff_bdd θ).1, ⟨|θ.ofLp 0|, (ouBTilde_diff_bdd θ).2⟩,
      ouPiTheta θ, ouPiTheta_fp_unique hθ.1.le⟩,
    ouQ_girsanov.2.2.2.1, ouQ_girsanov.2.2.2.2,
    fun t ht ω ↦ by simpa [ouX0] using ou_surr_Iic ht ω,
    ⟨ouHBQ, XTilde, ⟨hX_sol, hX_uniq, hSurr_fp, hSurr_uniq⟩, hX_eq⟩,
    ⟨fun y ↦ y.ofLp 0, PiLp.continuous_apply 2 _ 0, fun _ ↦ rfl⟩, cont_ouPhi1,
    (ou_path_l2_bound ouHW ouW_cont rfl ouProc_bd_P).1,
    (ou_path_l2_bound ouQ_girsanov.2.2.2.1 ouWTilde_cont rfl ouProc_bd_Q).1, le_rfl⟩

/-- **Standing-hypothesis non-vacuity witness**: our concrete 1D Ornstein–Uhlenbeck system
satisfies all standing and local hypotheses of `arXiv:2603.20467v2`. -/
theorem exists_valid_ou_counterexample_system :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 1 → ℝ≥0 → Ω → ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
      (Q : Measure Ω) (_ : IsProbabilityMeasure Q) (WTilde : ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω →
      StateSpace 1) (hXc : ∀ ω, Continuous (fun t ↦ X t ω)) (b : StateSpace 1 → StateSpace 1)
      (Θ : Set (EuclideanSpace ℝ (Fin 1))) (bTilde : EuclideanSpace ℝ (Fin 1) → StateSpace 1 →
      StateSpace 1) (σ : StateSpace 1 → Matrix (Fin 1) (Fin 1) ℝ) (x₀ : StateSpace 1)
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (piRef piSurr : StateSpace 1 → ℝ)
      (P_path Q_path : Measure (FinitePathSpace 1 1)) (φ₁ : FinitePathSpace 1 1 → ℝ) (Mφ : ℝ),
      Nontrivial Ω ∧ Q ≪ P ∧ P ≪ Q ∧ IsProbabilityMeasure P_path ∧ IsProbabilityMeasure Q_path ∧
      Q_path ≪ P_path ∧ P_path ≪ Q_path ∧
      P_path = P.map (fun ω ↦ ⟨fun t ↦ X t.1 ω, (hXc ω).comp continuous_subtype_val⟩) ∧
      Q_path = Q.map (fun ω ↦ ⟨fun t ↦ X t.1 ω, (hXc ω).comp continuous_subtype_val⟩) ∧
      UniqueStrongSolutionAndInvariantDensity hB b σ x₀ X piRef ∧
      EllipticityCondition σ 1 ∧ IsOpen Θ ∧ θ₀ ∈ Θ ∧ Function.Injective bTilde ∧
      (∀ θ ∈ Θ, Measurable (fun y ↦ b y - bTilde θ y) ∧
        (∃ C : ℝ, ∀ y, ‖b y - bTilde θ y‖ ≤ C) ∧
        ∃ piθ, IsStationaryFokkerPlanck (bTilde θ) σ piθ ∧
          ∀ ρ, IsStationaryFokkerPlanck (bTilde θ) σ ρ → ρ =ᵐ[volume] piθ) ∧
      IsFilteredPreBrownianReal ℱ WTilde Q ∧ IsBrownianReal WTilde Q ∧
      (∀ t ≤ (1 : ℝ≥0), ∀ ω, (X t ω).ofLp 0 =
        x₀.ofLp 0 + (∫ s in Set.Ioc (0 : ℝ≥0) t, (bTilde θ₀ (X s ω)).ofLp 0 ∂nnvolume) +
          WTilde t ω) ∧
      (∃ (hBQ : IsFilteredIndepPreBrownian ℱ (fun _ ↦ WTilde) Q) (XTilde : ℝ≥0 → Ω → StateSpace 1),
        UniqueStrongSolutionAndInvariantDensity hBQ (bTilde θ₀) σ x₀ XTilde piSurr ∧
        ∀ᵐ ω ∂Q, ∀ t ≤ (1 : ℝ≥0), XTilde t ω = X t ω) ∧
      (∃ f : StateSpace 1 → ℝ, Continuous f ∧ ∀ Y, φ₁ Y =
        ∫ s in Set.Ioc (0 : ℝ≥0) 1, f (Y ⟨min s 1, ⟨zero_le, min_le_right _ _⟩⟩) ∂nnvolume) ∧
      Continuous φ₁ ∧ MemLp φ₁ 2 P_path ∧ MemLp φ₁ 2 Q_path ∧ ∫ Y, φ₁ Y ^ 2 ∂P_path ≤ Mφ := by
  exact ⟨ouOmega, inferInstance, ouP, inferInstance, ouFilt, ouB, ouHB, ouQ, ouQ_girsanov.1,
    ouWTilde, ouProc, ouProc_cont, ouB0, ouThetaSet, ouBTilde, ouSigma, ouX0, ouTheta0, ouRefD,
    ouSurrD, ouPPath, ouQPath, ouPhi1, ∫ Y, ouPhi1 Y ^ 2 ∂ouPPath, ou_witness_base⟩

/-- **Refutation of Proposition 3.5 (forward inequality, `prop:golossineq`,
`03_GoalOrientedLearning.tex:119-128`)**: `forwardGOLoss < (1 / 2) * (μ - μ̃) ^ 2`. -/
theorem not_forwardGOLoss_bounds_observable_error :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 1 → ℝ≥0 → Ω → ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
      (Q : Measure Ω) (_ : IsProbabilityMeasure Q) (WTilde : ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω →
      StateSpace 1) (hXc : ∀ ω, Continuous (fun t ↦ X t ω)) (b : StateSpace 1 → StateSpace 1)
      (Θ : Set (EuclideanSpace ℝ (Fin 1))) (bTilde : EuclideanSpace ℝ (Fin 1) → StateSpace 1 →
      StateSpace 1) (σ : StateSpace 1 → Matrix (Fin 1) (Fin 1) ℝ) (x₀ : StateSpace 1)
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (piRef piSurr : StateSpace 1 → ℝ)
      (P_path Q_path : Measure (FinitePathSpace 1 1)) (φ₁ : FinitePathSpace 1 1 → ℝ) (Mφ : ℝ),
      Nontrivial Ω ∧ Q ≪ P ∧ P ≪ Q ∧ IsProbabilityMeasure P_path ∧ IsProbabilityMeasure Q_path ∧
      Q_path ≪ P_path ∧ P_path ≪ Q_path ∧
      P_path = P.map (fun ω ↦ ⟨fun t ↦ X t.1 ω, (hXc ω).comp continuous_subtype_val⟩) ∧
      Q_path = Q.map (fun ω ↦ ⟨fun t ↦ X t.1 ω, (hXc ω).comp continuous_subtype_val⟩) ∧
      UniqueStrongSolutionAndInvariantDensity hB b σ x₀ X piRef ∧
      EllipticityCondition σ 1 ∧ IsOpen Θ ∧ θ₀ ∈ Θ ∧ Function.Injective bTilde ∧
      (∀ θ ∈ Θ, Measurable (fun y ↦ b y - bTilde θ y) ∧
        (∃ C : ℝ, ∀ y, ‖b y - bTilde θ y‖ ≤ C) ∧
        ∃ piθ, IsStationaryFokkerPlanck (bTilde θ) σ piθ ∧
          ∀ ρ, IsStationaryFokkerPlanck (bTilde θ) σ ρ → ρ =ᵐ[volume] piθ) ∧
      IsFilteredPreBrownianReal ℱ WTilde Q ∧ IsBrownianReal WTilde Q ∧
      (∀ t ≤ (1 : ℝ≥0), ∀ ω, (X t ω).ofLp 0 =
        x₀.ofLp 0 + (∫ s in Set.Ioc (0 : ℝ≥0) t, (bTilde θ₀ (X s ω)).ofLp 0 ∂nnvolume) +
          WTilde t ω) ∧
      (∃ (hBQ : IsFilteredIndepPreBrownian ℱ (fun _ ↦ WTilde) Q) (XTilde : ℝ≥0 → Ω → StateSpace 1),
        UniqueStrongSolutionAndInvariantDensity hBQ (bTilde θ₀) σ x₀ XTilde piSurr ∧
        ∀ᵐ ω ∂Q, ∀ t ≤ (1 : ℝ≥0), XTilde t ω = X t ω) ∧
      (∃ f : StateSpace 1 → ℝ, Continuous f ∧ ∀ Y, φ₁ Y =
        ∫ s in Set.Ioc (0 : ℝ≥0) 1, f (Y ⟨min s 1, ⟨zero_le, min_le_right _ _⟩⟩) ∂nnvolume) ∧
      Continuous φ₁ ∧ MemLp φ₁ 2 P_path ∧ MemLp φ₁ 2 Q_path ∧ ∫ Y, φ₁ Y ^ 2 ∂P_path ≤ Mφ ∧
      let piRefMeas := volume.withDensity (fun y ↦ ENNReal.ofReal (piRef y))
      let μ := finitePathObservable P_path φ₁
      let μTilde := finitePathObservable Q_path φ₁
      let secondMoment : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ ∫ Y, φ₁ Y ^ 2 ∂Q_path
      forwardGOLoss 1 Mφ secondMoment b bTilde σ piRefMeas θ₀ < (1 / 2 : ℝ) * (μ - μTilde) ^ 2 ∧
      ¬ ((1 / 2 : ℝ) * (μ - μTilde) ^ 2 ≤
        forwardGOLoss 1 Mφ secondMoment b bTilde σ piRefMeas θ₀) := by
  rcases ou_witness_base with ⟨hnt, hqp, hpq, hpP, hpQ, hqpa, hpqa, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10, h11, h12, hf, hcφ, hφP, hφQ, hMφ⟩
  exact ⟨ouOmega, inferInstance, ouP, inferInstance, ouFilt, ouB, ouHB, ouQ, ouQ_girsanov.1,
    ouWTilde, ouProc, ouProc_cont, ouB0, ouThetaSet, ouBTilde, ouSigma, ouX0, ouTheta0, ouRefD,
    ouSurrD, ouPPath, ouQPath, ouPhi1, ∫ Y, ouPhi1 Y ^ 2 ∂ouPPath, hnt, hqp, hpq, hpP, hpQ,
    hqpa, hpqa, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hf, hcφ, hφP, hφQ, hMφ,
    ou_loss_bounds.1, not_le_of_gt ou_loss_bounds.1⟩

/-- **Refutation of Proposition 3.5 (reverse inequality, `prop:golossineq`,
`03_GoalOrientedLearning.tex:119-128`)**: `reverseGOLoss < (1 / 2) * (μ - μ̃) ^ 2`. -/
theorem not_reverseGOLoss_bounds_observable_error :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 1 → ℝ≥0 → Ω → ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
      (Q : Measure Ω) (_ : IsProbabilityMeasure Q) (WTilde : ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω →
      StateSpace 1) (hXc : ∀ ω, Continuous (fun t ↦ X t ω)) (b : StateSpace 1 → StateSpace 1)
      (Θ : Set (EuclideanSpace ℝ (Fin 1))) (bTilde : EuclideanSpace ℝ (Fin 1) → StateSpace 1 →
      StateSpace 1) (σ : StateSpace 1 → Matrix (Fin 1) (Fin 1) ℝ) (x₀ : StateSpace 1)
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (piRef piSurr : StateSpace 1 → ℝ)
      (P_path Q_path : Measure (FinitePathSpace 1 1)) (φ₁ : FinitePathSpace 1 1 → ℝ) (Mφ : ℝ),
      Nontrivial Ω ∧ Q ≪ P ∧ P ≪ Q ∧ IsProbabilityMeasure P_path ∧ IsProbabilityMeasure Q_path ∧
      Q_path ≪ P_path ∧ P_path ≪ Q_path ∧
      P_path = P.map (fun ω ↦ ⟨fun t ↦ X t.1 ω, (hXc ω).comp continuous_subtype_val⟩) ∧
      Q_path = Q.map (fun ω ↦ ⟨fun t ↦ X t.1 ω, (hXc ω).comp continuous_subtype_val⟩) ∧
      UniqueStrongSolutionAndInvariantDensity hB b σ x₀ X piRef ∧
      EllipticityCondition σ 1 ∧ IsOpen Θ ∧ θ₀ ∈ Θ ∧ Function.Injective bTilde ∧
      (∀ θ ∈ Θ, Measurable (fun y ↦ b y - bTilde θ y) ∧
        (∃ C : ℝ, ∀ y, ‖b y - bTilde θ y‖ ≤ C) ∧
        ∃ piθ, IsStationaryFokkerPlanck (bTilde θ) σ piθ ∧
          ∀ ρ, IsStationaryFokkerPlanck (bTilde θ) σ ρ → ρ =ᵐ[volume] piθ) ∧
      IsFilteredPreBrownianReal ℱ WTilde Q ∧ IsBrownianReal WTilde Q ∧
      (∀ t ≤ (1 : ℝ≥0), ∀ ω, (X t ω).ofLp 0 =
        x₀.ofLp 0 + (∫ s in Set.Ioc (0 : ℝ≥0) t, (bTilde θ₀ (X s ω)).ofLp 0 ∂nnvolume) +
          WTilde t ω) ∧
      (∃ (hBQ : IsFilteredIndepPreBrownian ℱ (fun _ ↦ WTilde) Q) (XTilde : ℝ≥0 → Ω → StateSpace 1),
        UniqueStrongSolutionAndInvariantDensity hBQ (bTilde θ₀) σ x₀ XTilde piSurr ∧
        ∀ᵐ ω ∂Q, ∀ t ≤ (1 : ℝ≥0), XTilde t ω = X t ω) ∧
      (∃ f : StateSpace 1 → ℝ, Continuous f ∧ ∀ Y, φ₁ Y =
        ∫ s in Set.Ioc (0 : ℝ≥0) 1, f (Y ⟨min s 1, ⟨zero_le, min_le_right _ _⟩⟩) ∂nnvolume) ∧
      Continuous φ₁ ∧ MemLp φ₁ 2 P_path ∧ MemLp φ₁ 2 Q_path ∧ ∫ Y, φ₁ Y ^ 2 ∂P_path ≤ Mφ ∧
      let piSurrMeas := volume.withDensity (fun y ↦ ENNReal.ofReal (piSurr y))
      let μ := finitePathObservable P_path φ₁
      let μTilde := finitePathObservable Q_path φ₁
      let secondMoment : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ ∫ Y, φ₁ Y ^ 2 ∂Q_path
      reverseGOLoss 1 Mφ secondMoment b bTilde σ (fun _ ↦ piSurrMeas) θ₀ <
        (1 / 2 : ℝ) * (μ - μTilde) ^ 2 ∧
      ¬ ((1 / 2 : ℝ) * (μ - μTilde) ^ 2 ≤
        reverseGOLoss 1 Mφ secondMoment b bTilde σ (fun _ ↦ piSurrMeas) θ₀) := by
  rcases ou_witness_base with ⟨hnt, hqp, hpq, hpP, hpQ, hqpa, hpqa, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10, h11, h12, hf, hcφ, hφP, hφQ, hMφ⟩
  exact ⟨ouOmega, inferInstance, ouP, inferInstance, ouFilt, ouB, ouHB, ouQ, ouQ_girsanov.1,
    ouWTilde, ouProc, ouProc_cont, ouB0, ouThetaSet, ouBTilde, ouSigma, ouX0, ouTheta0, ouRefD,
    ouSurrD, ouPPath, ouQPath, ouPhi1, ∫ Y, ouPhi1 Y ^ 2 ∂ouPPath, hnt, hqp, hpq, hpP, hpQ,
    hqpa, hpqa, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hf, hcφ, hφP, hφQ, hMφ,
    ou_loss_bounds.2, not_le_of_gt ou_loss_bounds.2⟩

/-- **Refutation of `eq:kl_rer` (`02_SDEs.tex:195`, Equation (2.12))**: for deterministic initial
condition `X_0 = x₀`, the finite-horizon path KL divergence does not equal `T` times the
invariant-measure relative entropy rate in either direction. -/
theorem not_pathKLDivergence_eq_mul_relativeEntropyRate :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 1 → ℝ≥0 → Ω → ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
      (Q : Measure Ω) (_ : IsProbabilityMeasure Q) (WTilde : ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω →
      StateSpace 1) (hXc : ∀ ω, Continuous (fun t ↦ X t ω)) (b : StateSpace 1 → StateSpace 1)
      (Θ : Set (EuclideanSpace ℝ (Fin 1))) (bTilde : EuclideanSpace ℝ (Fin 1) → StateSpace 1 →
      StateSpace 1) (σ : StateSpace 1 → Matrix (Fin 1) (Fin 1) ℝ) (x₀ : StateSpace 1)
      (θ₀ : EuclideanSpace ℝ (Fin 1)) (piRef piSurr : StateSpace 1 → ℝ)
      (P_path Q_path : Measure (FinitePathSpace 1 1)),
      Nontrivial Ω ∧ Q ≪ P ∧ P ≪ Q ∧ IsProbabilityMeasure P_path ∧ IsProbabilityMeasure Q_path ∧
      Q_path ≪ P_path ∧ P_path ≪ Q_path ∧
      P_path = P.map (fun ω ↦ ⟨fun t ↦ X t.1 ω, (hXc ω).comp continuous_subtype_val⟩) ∧
      Q_path = Q.map (fun ω ↦ ⟨fun t ↦ X t.1 ω, (hXc ω).comp continuous_subtype_val⟩) ∧
      UniqueStrongSolutionAndInvariantDensity hB b σ x₀ X piRef ∧
      EllipticityCondition σ 1 ∧ IsOpen Θ ∧ θ₀ ∈ Θ ∧ Function.Injective bTilde ∧
      (∀ θ ∈ Θ, Measurable (fun y ↦ b y - bTilde θ y) ∧
        (∃ C : ℝ, ∀ y, ‖b y - bTilde θ y‖ ≤ C) ∧
        ∃ piθ, IsStationaryFokkerPlanck (bTilde θ) σ piθ ∧
          ∀ ρ, IsStationaryFokkerPlanck (bTilde θ) σ ρ → ρ =ᵐ[volume] piθ) ∧
      IsFilteredPreBrownianReal ℱ WTilde Q ∧ IsBrownianReal WTilde Q ∧
      (∀ t ≤ (1 : ℝ≥0), ∀ ω, (X t ω).ofLp 0 =
        x₀.ofLp 0 + (∫ s in Set.Ioc (0 : ℝ≥0) t, (bTilde θ₀ (X s ω)).ofLp 0 ∂nnvolume) +
          WTilde t ω) ∧
      (∃ (hBQ : IsFilteredIndepPreBrownian ℱ (fun _ ↦ WTilde) Q) (XTilde : ℝ≥0 → Ω → StateSpace 1),
        UniqueStrongSolutionAndInvariantDensity hBQ (bTilde θ₀) σ x₀ XTilde piSurr ∧
        ∀ᵐ ω ∂Q, ∀ t ≤ (1 : ℝ≥0), XTilde t ω = X t ω) ∧
      let piRefMeas := volume.withDensity (fun y ↦ ENNReal.ofReal (piRef y))
      let piSurrMeas := volume.withDensity (fun y ↦ ENNReal.ofReal (piSurr y))
      pathKLDivergence P_path Q_path ≠
        ENNReal.ofReal ((1 : ℝ) * relativeEntropyRate b (bTilde θ₀) σ piRefMeas) ∧
      pathKLDivergence Q_path P_path ≠
        ENNReal.ofReal ((1 : ℝ) * relativeEntropyRate b (bTilde θ₀) σ piSurrMeas) := by
  rcases ou_witness_base with ⟨hnt, hqp, hpq, hpP, hpQ, hqpa, hpqa, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10, h11, h12, _, _, hφP, hφQ, _⟩
  obtain ⟨hfg, hrg⟩ := ou_loss_bounds
  have hrer_nn (μ : Measure (StateSpace 1)) :
      0 ≤ relativeEntropyRate ouB0 (ouBTilde ouTheta0) ouSigma μ := by
    rw [relativeEntropyRate_def]; exact mul_nonneg (by norm_num)
      (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcsP := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hφP (memLp_const (1 : ℝ))
  simp only [mul_one, one_pow, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
    ENNReal.toReal_one] at hcsP
  have hexp : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  have hp1 : 1 ≤ ∫ Y, ouPhi1 Y ^ 2 ∂ouPPath := by
    have hp := ouPhi1_mean_P; rw [finitePathObservable_apply] at hp
    have h1_le : 1 ≤ ∫ t in Set.Ioc (0 : ℝ≥0) 1, 50 * Real.exp (-(t : ℝ)) ∂nnvolume := by
      rw [show (1 : ℝ) = ∫ _ in Set.Ioc (0 : ℝ≥0) 1, (1 : ℝ) ∂nnvolume by
        rw [const_setInt]; norm_num]
      exact setIntegral_mono_on (const_intOn 1 1) (cont_intOn (continuous_const.mul
        (Real.continuous_exp.comp NNReal.continuous_coe.neg)) 1) measurableSet_Ioc fun t ht ↦ by
        linarith [hexp.trans (Real.exp_le_exp.mpr (neg_le_neg (show (t : ℝ) ≤ 1 from ht.2)))]
    nlinarith [hp, h1_le, hcsP]
  have hge1 : 1 ≤ ∫ Y, ouPhi1 Y ^ 2 ∂ouPPath + ∫ Y, ouPhi1 Y ^ 2 ∂ouQPath := by
    linarith [integral_nonneg (μ := ouQPath) fun Y ↦ sq_nonneg (ouPhi1 Y)]
  have hne_aux {P₁ P₂ : Measure (FinitePathSpace 1 1)} [IsProbabilityMeasure P₁]
      [IsProbabilityMeasure P₂] (h₁ : MemLp ouPhi1 2 P₁) (h₂ : MemLp ouPhi1 2 P₂)
      (ν : Measure (StateSpace 1)) (h12 : 1 ≤ ∫ Y, ouPhi1 Y ^ 2 ∂P₁ + ∫ Y, ouPhi1 Y ^ 2 ∂P₂)
      (hbd : (∫ Y, ouPhi1 Y ^ 2 ∂P₁ + ∫ Y, ouPhi1 Y ^ 2 ∂P₂) *
          relativeEntropyRate ouB0 (ouBTilde ouTheta0) ouSigma ν <
        (1 / 2 : ℝ) * (∫ Y, ouPhi1 Y ∂P₁ - ∫ Y, ouPhi1 Y ∂P₂) ^ 2) :
      pathKLDivergence P₁ P₂ ≠
        ENNReal.ofReal ((1 : ℝ) * relativeEntropyRate ouB0 (ouBTilde ouTheta0) ouSigma ν) :=
    fun heq ↦ by
      have hkl := InformationTheory.half_sq_integral_sub_le_klDiv
        (by rw [show InformationTheory.klDiv P₁ P₂ = pathKLDivergence P₁ P₂ from rfl, heq]
            exact ENNReal.ofReal_ne_top) h₁ h₂
      rw [show InformationTheory.klDiv P₁ P₂ = pathKLDivergence P₁ P₂ from rfl,
        heq, ENNReal.toReal_ofReal (by simpa using hrer_nn ν), one_mul] at hkl
      linarith [hkl, hbd, le_mul_of_one_le_left (hrer_nn ν) h12]
  rw [forwardGOLoss_eq_mul_relativeEntropyRate, one_mul, finitePathObservable_apply,
    finitePathObservable_apply] at hfg
  rw [reverseGOLoss_eq_mul_relativeEntropyRate, one_mul, finitePathObservable_apply,
    finitePathObservable_apply] at hrg
  exact ⟨ouOmega, inferInstance, ouP, inferInstance, ouFilt, ouB, ouHB, ouQ, ouQ_girsanov.1,
    ouWTilde, ouProc, ouProc_cont, ouB0, ouThetaSet, ouBTilde, ouSigma, ouX0, ouTheta0, ouRefD,
    ouSurrD, ouPPath, ouQPath, hnt, hqp, hpq, hpP, hpQ, hqpa, hpqa, h1, h2, h3, h4, h5, h6, h7,
    h8, h9, h10, h11, h12, hne_aux hφP hφQ ouRefMeas hge1 hfg,
    hne_aux hφQ hφP ouSurrMeas (by rw [add_comm]; exact hge1) (by
      rw [add_comm (∫ Y, ouPhi1 Y ^ 2 ∂ouQPath), show (∫ Y, ouPhi1 Y ∂ouQPath -
        ∫ Y, ouPhi1 Y ∂ouPPath) ^ 2 = (∫ Y, ouPhi1 Y ∂ouPPath - ∫ Y, ouPhi1 Y ∂ouQPath) ^ 2 by
        ring]; exact hrg)⟩

/-- **Stationary-initialization positive theorem**: whenever `eq:kl_rer` holds, the forward
goal-oriented bound of Proposition 3.5 follows via
`InformationTheory.half_sq_integral_sub_le_klDiv`. -/
theorem stationary_forwardGOLoss_bounds_observable_error {d m n : ℕ} {T : ℝ≥0}
    (P_path Q_path : Measure (FinitePathSpace m T)) [IsProbabilityMeasure P_path]
      [IsProbabilityMeasure Q_path]
    (b : StateSpace m → StateSpace m) (bTilde : EuclideanSpace ℝ (Fin d) → StateSpace m →
      StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ) (piMeas : Measure (StateSpace m))
    (θ : EuclideanSpace ℝ (Fin d)) (φT : FinitePathSpace m T → ℝ)
    (hφP : MemLp φT 2 P_path) (hφQ : MemLp φT 2 Q_path) (Mφ : ℝ) (hMφ : ∫ Y, φT Y ^ 2 ∂P_path ≤ Mφ)
    (secondMoment : EuclideanSpace ℝ (Fin d) → ℝ) (hsec : ∫ Y, φT Y ^ 2 ∂Q_path ≤ secondMoment θ)
    (hkl : pathKLDivergence P_path Q_path =
      ENNReal.ofReal ((T : ℝ) * relativeEntropyRate b (bTilde θ) σ piMeas)) :
    (1 / 2 : ℝ) * (finitePathObservable P_path φT - finitePathObservable Q_path φT) ^ 2 ≤
      forwardGOLoss T Mφ secondMoment b bTilde σ piMeas θ := by
  have hrer_nn : 0 ≤ relativeEntropyRate b (bTilde θ) σ piMeas := by
    rw [relativeEntropyRate_def]
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hprod_nn : 0 ≤ (T : ℝ) * relativeEntropyRate b (bTilde θ) σ piMeas :=
    mul_nonneg T.coe_nonneg hrer_nn
  have hkl_bd := InformationTheory.half_sq_integral_sub_le_klDiv
    (by rw [show InformationTheory.klDiv P_path Q_path = pathKLDivergence P_path Q_path from rfl,
          hkl]; exact ENNReal.ofReal_ne_top) hφP hφQ
  rw [show InformationTheory.klDiv P_path Q_path = pathKLDivergence P_path Q_path from rfl,
    hkl, ENNReal.toReal_ofReal hprod_nn] at hkl_bd
  have hmul_le := mul_le_mul_of_nonneg_right (add_le_add hMφ hsec) hprod_nn
  rw [finitePathObservable_apply, finitePathObservable_apply,
    forwardGOLoss_eq_mul_relativeEntropyRate]
  linarith [hkl_bd, hmul_le]

end PublicTheorems
end Papers.arxiv_2603_20467
end
