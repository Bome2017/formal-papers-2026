module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Xie, Yijin Gao, "Joint Pricing and
   Innovation Control in Regulated Recycling-Rate Diffusion", arXiv:2604.01402,
   https://arxiv.org/abs/2604.01402. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01402.Control

import PaperLib.Probability.FunctionalLimit.BrownianGluing
import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.LevyProcess.ReflectedOde
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Order.MonotoneConvergence
import Papers.arxiv_2604_01402.HJB
import TauCeti.Probability.BrownianMotion.Filtered

/-!
# Wiener-Space Feedback Construction for Reflected Recycling-Rate Controls

This module constructs admissible controlled reflected diffusions on canonical Wiener space
`(stdWienerInfinitePi, gluedWienerProcess)` from arbitrary continuous Lipschitz feedback drifts
`μ(r) = R(u_fb(r), r)` and bounded prices `p_fb(r) ∈ (0, p₀]` on `[0, 1]`, using
`twoSidedSkorokhodOdeReflect` and the reflected space-time Itô formula to prove uniform `L¹` bounds
and infinite-horizon convergence of the net profit functional.

## Main declarations

* `exists_isAdmissibleControl_of_feedback_drift`: constructs an admissible reflected diffusion for
  any continuous Lipschitz feedback `(u_fb, p_fb)` on `[0, 1]`.
* `exists_isAdmissibleControl_of_general_params`: proves nonemptiness of `admissibleObjectives` for
  arbitrary valid model parameters `(r₀, p₀, γ, δ, σ, a₀, a₁, a₂, cᵥ, α, C_L)`.

## Source correspondence

* `main.tex` (`arXiv:2604.01402v1`), Section 3.2
  (`sec: stochastic control problem`) and Section 4 (weak/strong solution existence for
  `(eq: optimal r*)` in Theorem 3 (`An optimal control`)).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_01402

section FeedbackControl

private lemma integral_exp_neg_mul {α a b : ℝ} (hα : α ≠ 0) :
    ∫ s in a..b, Real.exp (-α * s) = (Real.exp (-α * a) - Real.exp (-α * b)) / α := by
  have hd : ∀ s ∈ uIcc a b,
      HasDerivAt (fun x : ℝ ↦ -(Real.exp (-α * x) / α)) (Real.exp (-α * s)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -α * x) (-α) s := by
      simpa using (hasDerivAt_id s).const_mul (-α)
    exact ((h1.exp.div_const α).neg).congr_deriv (by field_simp [hα])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)]
  ring

private lemma stronglyAdapted_comp_continuousOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {r : ℝ≥0 → Ω → ℝ} (hr_sa : StronglyAdapted ℱ r)
    (hr_mem : ∀ t ω, r t ω ∈ Icc (0 : ℝ) 1) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    StronglyAdapted ℱ (fun t ω ↦ g (r t ω)) := fun t ↦ by
  have hproj : Continuous (fun y : ℝ ↦ (Set.projIcc 0 1 zero_le_one y : ℝ)) :=
    continuous_subtype_val.comp
      ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)
  have hgc : Continuous (fun y : ℝ ↦ g (Set.projIcc 0 1 zero_le_one y : ℝ)) :=
    hg.comp_continuous hproj fun _ ↦ Subtype.coe_prop _
  have heq : (fun ω ↦ g (r t ω)) = fun ω ↦ g (Set.projIcc 0 1 zero_le_one (r t ω) : ℝ) := by
    ext ω; rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hr_mem t ω))]
  change StronglyMeasurable[ℱ t] (fun ω ↦ g (r t ω))
  rw [heq]
  exact ((hgc.measurable).comp (hr_sa t).measurable).stronglyMeasurable

/-- Given any continuous Lipschitz feedback drift `μ` on `[0, 1]` realized by continuous feedback
policies `(u_fb, p_fb)` with `0 ≤ u_fb`, `0 < p_fb ≤ p₀`, `twoSidedSkorokhodOdeReflect`
constructs an admissible control system on Wiener space `(stdWienerInfinitePi,
gluedWienerProcess)` with exact reflected trajectories `(r, L, U)`. -/
theorem exists_isAdmissibleControl_of_feedback_drift
    {r₀ p₀ γ δ σ a₀ a₁ a₂ cᵥ α C_L K : ℝ} {μ u_fb p_fb : ℝ → ℝ}
    (hr₀ : r₀ ∈ Icc 0 1) (hγ : 1 < γ) (ha₂ : 0 ≤ a₂) (hα : 0 < α)
    (hK : 0 ≤ K) (hμ_cont : ContinuousOn μ (Icc 0 1))
    (hμ_lip : ∀ z₁ ∈ Icc 0 1, ∀ z₂ ∈ Icc 0 1, |μ z₁ - μ z₂| ≤ K * |z₁ - z₂|)
    (hu_cont : ContinuousOn u_fb (Icc 0 1)) (hp_cont : ContinuousOn p_fb (Icc 0 1))
    (hu_nn : ∀ z ∈ Icc 0 1, 0 ≤ u_fb z) (hp_pos : ∀ z ∈ Icc 0 1, 0 < p_fb z)
    (hp_le : ∀ z ∈ Icc 0 1, p_fb z ≤ p₀)
    (hμ_eq : ∀ z ∈ Icc 0 1, μ z = recyclingDrift γ δ (u_fb z) z) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : Measure Ω) (W u p r L U : ℝ≥0 → Ω → ℝ),
      IsAdmissibleControl ℱ P W r₀ (some p₀) γ δ σ a₀ a₁ a₂ cᵥ α C_L u p r L U ∧
        (∀ t ω, u t ω = u_fb (r t ω) ∧ p t ω = p_fb (r t ω)) := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let mΩ : MeasurableSpace Ω := inferInstance
  let ℱ := Filtration.natural gluedWienerProcess
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let P := stdWienerInfinitePi
  let W := gluedWienerProcess
  have hB : IsBrownianReal W P := isBrownianReal_gluedWienerProcess
  have hF : IsFilteredPreBrownianReal ℱ W P :=
    hB.toIsPreBrownianReal.isFilteredPreBrownianReal_natural
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hprob : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let μ₂ : ℝ → ℝ → ℝ := fun _ z ↦ μ z
  have hμ₂_cont : ContinuousOn (Function.uncurry μ₂) (Ici 0 ×ˢ Icc 0 1) :=
    hμ_cont.comp continuousOn_snd fun _ hx ↦ hx.2
  have hμ₂_lip : ∀ T ≥ 0, ∃ K' ≥ 0, ∀ s ∈ Icc 0 T, ∀ z₁ ∈ Icc 0 1, ∀ z₂ ∈ Icc 0 1,
      |μ₂ s z₁ - μ₂ s z₂| ≤ K' * |z₁ - z₂| :=
    fun _ _ ↦ ⟨K, hK, fun _ _ z₁ hz₁ z₂ hz₂ ↦ hμ_lip z₁ hz₁ z₂ hz₂⟩
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ σ * W t ω
  have hX_sa : StronglyAdapted ℱ X := fun t ↦ ((hF.adapted t).const_mul σ).stronglyMeasurable
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦
    continuous_const.mul (continuous_gluedWienerProcess ω)
  let r : ℝ≥0 → Ω → ℝ :=
    fun t ω ↦ twoSidedSkorokhodOdeReflect 0 1 μ₂ r₀ (fun s ↦ X s.toNNReal ω) (t : ℝ)
  let L : ℝ≥0 → Ω → ℝ :=
    fun t ω ↦ twoSidedSkorokhodOdeLower 0 1 μ₂ r₀ (fun s ↦ X s.toNNReal ω) (t : ℝ)
  let U : ℝ≥0 → Ω → ℝ :=
    fun t ω ↦ twoSidedSkorokhodOdeUpper 0 1 μ₂ r₀ (fun s ↦ X s.toNNReal ω) (t : ℝ)
  let u : ℝ≥0 → Ω → ℝ := fun t ω ↦ u_fb (r t ω)
  let p : ℝ≥0 → Ω → ℝ := fun t ω ↦ p_fb (r t ω)
  have hr_sa : StronglyAdapted ℱ r :=
    stronglyAdapted_twoSidedSkorokhodOdeReflect ℱ zero_le_one r₀ hμ₂_cont hμ₂_lip hX_sa hX_cont
  have hL_sa : StronglyAdapted ℱ L :=
    stronglyAdapted_twoSidedSkorokhodOdeLower ℱ zero_le_one r₀ hμ₂_cont hμ₂_lip hX_sa hX_cont
  have hU_sa : StronglyAdapted ℱ U :=
    stronglyAdapted_twoSidedSkorokhodOdeUpper ℱ zero_le_one r₀ hμ₂_cont hμ₂_lip hX_sa hX_cont
  have hx_cont (ω : Ω) : ContinuousOn (fun s : ℝ ↦ X s.toNNReal ω) (Ici 0) :=
    ((hX_cont ω).comp continuous_real_toNNReal).continuousOn
  have hr_mem (t : ℝ≥0) (ω : Ω) : r t ω ∈ Icc 0 1 :=
    twoSidedSkorokhodOdeReflect_mem_Icc zero_le_one r₀ hμ₂_cont hμ₂_lip (hx_cont ω) t.coe_nonneg
  have hr0 (ω : Ω) : r 0 ω = r₀ :=
    twoSidedSkorokhodOdeReflect_zero zero_le_one hr₀ hμ₂_cont hμ₂_lip (hx_cont ω)
  have hsol (ω : Ω) : IsTwoSidedSkorokhodSolution 0 1
      (twoSidedSkorokhodOdeDriver μ₂ r₀ (fun s ↦ X s.toNNReal ω)
        (twoSidedSkorokhodOdeReflect 0 1 μ₂ r₀ (fun s ↦ X s.toNNReal ω)))
      (twoSidedSkorokhodOdeReflect 0 1 μ₂ r₀ (fun s ↦ X s.toNNReal ω))
      (twoSidedSkorokhodOdeLower 0 1 μ₂ r₀ (fun s ↦ X s.toNNReal ω))
      (twoSidedSkorokhodOdeUpper 0 1 μ₂ r₀ (fun s ↦ X s.toNNReal ω)) :=
    isTwoSidedSkorokhodSolution_twoSidedSkorokhodOdeReflect zero_lt_one hr₀ hμ₂_cont hμ₂_lip
      (hx_cont ω)
  have hcont_r (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ r t ω) :=
    (continuousOn_twoSidedSkorokhodOdeReflect zero_le_one r₀ hμ₂_cont hμ₂_lip
      (hx_cont ω)).comp_continuous NNReal.continuous_coe fun t ↦ t.coe_nonneg
  have hcont_L (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ L t ω) :=
    (hsol ω).2.2.2.2.2.1.comp_continuous NNReal.continuous_coe fun t ↦ t.coe_nonneg
  have hcont_U (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ U t ω) :=
    (hsol ω).2.2.2.2.2.2.1.comp_continuous NNReal.continuous_coe fun t ↦ t.coe_nonneg
  have hmono_L (ω : Ω) : Monotone (fun t : ℝ≥0 ↦ L t ω) := fun s t hst ↦
    (hsol ω).2.2.2.1 s.coe_nonneg t.coe_nonneg hst
  have hmono_U (ω : Ω) : Monotone (fun t : ℝ≥0 ↦ U t ω) := fun s t hst ↦
    (hsol ω).2.2.2.2.1 s.coe_nonneg t.coe_nonneg hst
  have hL0 (ω : Ω) : L 0 ω = 0 := (hsol ω).2.1
  have hU0 (ω : Ω) : U 0 ω = 0 := (hsol ω).2.2.1
  have hu_sa : StronglyAdapted ℱ u := stronglyAdapted_comp_continuousOn hr_sa hr_mem hu_cont
  have hp_sa : StronglyAdapted ℱ p := stronglyAdapted_comp_continuousOn hr_sa hr_mem hp_cont
  have hsde (ω : Ω) (t : ℝ≥0) :
      IntervalIntegrable (fun s : ℝ ↦ recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω))
        volume 0 (t : ℝ) ∧
      r t ω = r₀ + (∫ s in (0 : ℝ)..(t : ℝ),
        recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω)) +
        σ * (W t ω - W 0 ω) + L t ω - U t ω := by
    have hcr : Continuous (fun s : ℝ ↦ r s.toNNReal ω) :=
      (hcont_r ω).comp continuous_real_toNNReal
    have hcu : Continuous (fun s : ℝ ↦ u s.toNNReal ω) :=
      hu_cont.comp_continuous hcr fun s ↦ hr_mem s.toNNReal ω
    have hcb : Continuous (fun s : ℝ ↦ recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω)) := by
      refine Continuous.sub ?_ (continuous_const.mul hcr)
      exact (continuous_const.mul (hcu.rpow_const fun _ ↦
        Or.inr (div_pos one_pos (by linarith)).le)).mul (continuous_const.sub hcr)
    refine ⟨hcb.intervalIntegrable 0 (t : ℝ), ?_⟩
    have hdec := (hsol ω).2.2.2.2.2.2.2.1 (t : ℝ) t.coe_nonneg
    change r t ω = twoSidedSkorokhodOdeDriver μ₂ r₀ (fun s ↦ X s.toNNReal ω)
      (twoSidedSkorokhodOdeReflect 0 1 μ₂ r₀ (fun s ↦ X s.toNNReal ω)) (t : ℝ) +
      L t ω - U t ω at hdec
    rw [twoSidedSkorokhodOdeDriver_apply] at hdec
    have hint_eq : ∫ s in (0 : ℝ)..(t : ℝ),
        μ₂ s (twoSidedSkorokhodOdeReflect 0 1 μ₂ r₀ (fun r' ↦ X r'.toNNReal ω) s) =
        ∫ s in (0 : ℝ)..(t : ℝ), recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le t.coe_nonneg] at hs
      have hsr : twoSidedSkorokhodOdeReflect 0 1 μ₂ r₀ (fun r' ↦ X r'.toNNReal ω) s =
          r s.toNNReal ω := by simp only [r, Real.coe_toNNReal s hs.1]
      dsimp only [μ₂]; rw [hsr, hμ_eq _ (hr_mem s.toNNReal ω)]
    rw [hint_eq] at hdec
    simpa only [X, Real.toNNReal_coe, Real.toNNReal_zero, mul_sub] using hdec
  have hcompl (ω : Ω) (T : ℝ≥0) :
      (pathStieltjes (fun t ↦ L t ω)).measure {s ∈ Ioc 0 (T : ℝ) | 0 < r s.toNNReal ω} = 0 ∧
      (pathStieltjes (fun t ↦ U t ω)).measure {s ∈ Ioc 0 (T : ℝ) | r s.toNNReal ω < 1} = 0 := by
    obtain ⟨⟨FL, hFL_eq, hFL_null⟩, ⟨FU, hFU_eq, hFU_null⟩⟩ :=
      (hsol ω).2.2.2.2.2.2.2.2 (T : ℝ) T.coe_nonneg
    have hL_res : (pathStieltjes (fun t ↦ L t ω)).measure.restrict (Ioc 0 (T : ℝ)) =
        FL.measure.restrict (Ioc 0 (T : ℝ)) :=
      stieltjesFunction_measure_restrict_Ioc_eq fun s hs ↦ by
        rw [pathStieltjes_apply (hL0 ω) (hmono_L ω) (hcont_L ω) s, ite_eq_left hs.1,
          hFL_eq s hs.1]
        dsimp only [L]; rw [Real.coe_toNNReal s hs.1]
    have hU_res : (pathStieltjes (fun t ↦ U t ω)).measure.restrict (Ioc 0 (T : ℝ)) =
        FU.measure.restrict (Ioc 0 (T : ℝ)) :=
      stieltjesFunction_measure_restrict_Ioc_eq fun s hs ↦ by
        rw [pathStieltjes_apply (hU0 ω) (hmono_U ω) (hcont_U ω) s, ite_eq_left hs.1,
          hFU_eq s hs.1]
        dsimp only [U]; rw [Real.coe_toNNReal s hs.1]
    have hcr : Continuous (fun s : ℝ ↦ r s.toNNReal ω) :=
      (hcont_r ω).comp continuous_real_toNNReal
    have hmL : MeasurableSet {s : ℝ | 0 < r s.toNNReal ω} :=
      (isOpen_lt continuous_const hcr).measurableSet
    have hmU : MeasurableSet {s : ℝ | r s.toNNReal ω < 1} :=
      (isOpen_lt hcr continuous_const).measurableSet
    have hsL : {s ∈ Ioc 0 (T : ℝ) | 0 < r s.toNNReal ω} =
        {s : ℝ | 0 < r s.toNNReal ω} ∩ Ioc 0 (T : ℝ) := by ext s; simp [and_comm]
    have hsU : {s ∈ Ioc 0 (T : ℝ) | r s.toNNReal ω < 1} =
        {s : ℝ | r s.toNNReal ω < 1} ∩ Ioc 0 (T : ℝ) := by ext s; simp [and_comm]
    have heL : {s : ℝ | 0 < r s.toNNReal ω} ∩ Ioc 0 (T : ℝ) =
        {s ∈ Ioc 0 (T : ℝ) | 0 < twoSidedSkorokhodOdeReflect 0 1 μ₂ r₀
          (fun r' ↦ X r'.toNNReal ω) s} := by
      ext s; simp only [mem_inter_iff, mem_ofPred_eq, r, and_comm]
      exact and_congr_right fun hs ↦ by rw [Real.coe_toNNReal s hs.1.le]
    have heU : {s : ℝ | r s.toNNReal ω < 1} ∩ Ioc 0 (T : ℝ) =
        {s ∈ Ioc 0 (T : ℝ) | twoSidedSkorokhodOdeReflect 0 1 μ₂ r₀
          (fun r' ↦ X r'.toNNReal ω) s < 1} := by
      ext s; simp only [mem_inter_iff, mem_ofPred_eq, r, and_comm]
      exact and_congr_right fun hs ↦ by rw [Real.coe_toNNReal s hs.1.le]
    refine ⟨?_, ?_⟩
    · rw [hsL, ← Measure.restrict_apply hmL, hL_res, Measure.restrict_apply hmL, heL, hFL_null]
    · rw [hsU, ← Measure.restrict_apply hmU, hU_res, Measure.restrict_apply hmU, heU, hFU_null]
  obtain ⟨M_u, hM_u⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  let M_b : ℝ := γ * (1 + M_u) + |δ|
  have hM_b_bd : ∀ t ω, |recyclingDrift γ δ (u t ω) (r t ω)| ≤ M_b := fun t ω ↦
    (abs_recyclingDrift_le hγ (hu_nn _ (hr_mem t ω)) (hr_mem t ω)).trans <| by
      have hu_bd : u t ω ≤ M_u := (le_abs_self _).trans <| by
        simpa [Real.norm_eq_abs] using hM_u (r t ω) (hr_mem t ω)
      dsimp only [M_b]; gcongr
  have hpi_cont : ContinuousOn (fun z : ℝ ↦ profitFn a₀ a₁ a₂ cᵥ (p_fb z) (u_fb z) z)
      (Icc 0 1) := by
    have hD : ContinuousOn (fun z : ℝ ↦ cobbDouglasDemand a₀ a₁ a₂ (p_fb z) z) (Icc 0 1) :=
      (continuousOn_const.mul (hp_cont.rpow_const fun z hz ↦ Or.inl (hp_pos z hz).ne')).mul
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr ha₂)
    exact ((hp_cont.sub
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).mul hD).sub hu_cont
  obtain ⟨M_π, hM_π⟩ := isCompact_Icc.exists_bound_of_continuousOn hpi_cont
  have hpi_bd : ∀ t ω, |profitFn a₀ a₁ a₂ cᵥ (p t ω) (u t ω) (r t ω)| ≤ M_π := fun t ω ↦ by
    simpa [Real.norm_eq_abs] using hM_π (r t ω) (hr_mem t ω)
  have hpi_int (ω : Ω) (T : ℝ≥0) : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-α * s) *
      profitFn a₀ a₁ a₂ cᵥ (p s.toNNReal ω) (u s.toNNReal ω) (r s.toNNReal ω))
      volume 0 (T : ℝ) := by
    have hc : Continuous (fun s : ℝ ↦ Real.exp (-α * s) *
        profitFn a₀ a₁ a₂ cᵥ (p s.toNNReal ω) (u s.toNNReal ω) (r s.toNNReal ω)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hpi_cont.comp_continuous ((hcont_r ω).comp continuous_real_toNNReal)
          fun s ↦ hr_mem s.toNNReal ω)
    exact hc.intervalIntegrable 0 (T : ℝ)
  have hprof_int (T : ℝ≥0) : Integrable (finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r T) P := by
    let S (m : ℕ) (ω : Ω) : ℝ := ∑ i : Fin (2 ^ m),
      (Real.exp (-α * (dyadicGrid T m i.castSucc : ℝ)) *
        profitFn a₀ a₁ a₂ cᵥ (p (dyadicGrid T m i.castSucc) ω)
          (u (dyadicGrid T m i.castSucc) ω) (r (dyadicGrid T m i.castSucc) ω)) *
        ((dyadicGrid T m i.succ : ℝ) - dyadicGrid T m i.castSucc)
    have hS_sm (m : ℕ) : StronglyMeasurable (S m) := by
      have hsum : S m = ∑ i : Fin (2 ^ m), fun ω ↦
          (Real.exp (-α * (dyadicGrid T m i.castSucc : ℝ)) *
            profitFn a₀ a₁ a₂ cᵥ (p (dyadicGrid T m i.castSucc) ω)
              (u (dyadicGrid T m i.castSucc) ω) (r (dyadicGrid T m i.castSucc) ω)) *
            ((dyadicGrid T m i.succ : ℝ) - dyadicGrid T m i.castSucc) := by ext ω; simp [S]
      rw [hsum]
      refine Finset.stronglyMeasurable_sum _ fun i _ ↦ ?_
      have hproj : Continuous (fun z : ℝ ↦ profitFn a₀ a₁ a₂ cᵥ
          (p_fb (Set.projIcc 0 1 zero_le_one z : ℝ)) (u_fb (Set.projIcc 0 1 zero_le_one z : ℝ))
          (Set.projIcc 0 1 zero_le_one z : ℝ)) :=
        hpi_cont.comp_continuous (continuous_subtype_val.comp
          ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _))
          fun _ ↦ Subtype.coe_prop _
      have hev : (fun ω ↦ profitFn a₀ a₁ a₂ cᵥ (p (dyadicGrid T m i.castSucc) ω)
          (u (dyadicGrid T m i.castSucc) ω) (r (dyadicGrid T m i.castSucc) ω)) =
          fun ω ↦ profitFn a₀ a₁ a₂ cᵥ
            (p_fb (Set.projIcc 0 1 zero_le_one (r (dyadicGrid T m i.castSucc) ω) : ℝ))
            (u_fb (Set.projIcc 0 1 zero_le_one (r (dyadicGrid T m i.castSucc) ω) : ℝ))
            (Set.projIcc 0 1 zero_le_one (r (dyadicGrid T m i.castSucc) ω) : ℝ) := by
        ext ω; dsimp only [p, u]
        rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hr_mem _ ω))]
      have hsm_pi : StronglyMeasurable (fun ω ↦ profitFn a₀ a₁ a₂ cᵥ
          (p (dyadicGrid T m i.castSucc) ω) (u (dyadicGrid T m i.castSucc) ω)
          (r (dyadicGrid T m i.castSucc) ω)) := by
        rw [hev]
        exact ((hproj.measurable).comp ((hr_sa _).mono (ℱ.le _)).measurable).stronglyMeasurable
      exact (hsm_pi.const_mul _).mul_const _
    have hS_lim (ω : Ω) : Tendsto (fun m ↦ S m ω) atTop
        (𝓝 (finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r T ω)) := by
      let Y : ℝ≥0 → Ω → ℝ := fun s ω' ↦ Real.exp (-α * (s : ℝ)) *
        profitFn a₀ a₁ a₂ cᵥ (p s ω') (u s ω') (r s ω')
      let A : ℝ≥0 → Ω → ℝ := fun s _ ↦ (s : ℝ)
      have hY_cont : ContinuousOn (fun s : ℝ≥0 ↦ Y s ω) (Icc 0 T) :=
        ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
          (hpi_cont.comp_continuous (hcont_r ω) fun s ↦ hr_mem s ω)).continuousOn
      have hAc : ContinuousOn (fun s : ℝ≥0 ↦ A s ω) (Icc 0 T) := NNReal.continuous_coe.continuousOn
      have hAm : MonotoneOn (fun s : ℝ≥0 ↦ A s ω) (Icc 0 T) := fun _ _ _ _ h ↦ h
      have hAbv : BoundedVariationOn (fun s : ℝ≥0 ↦ A s ω) (Icc 0 T) :=
        hAm.boundedVariationOn (C := (T : ℝ)) fun s hs ↦ by
          dsimp only [A]
          exact abs_le.mpr ⟨by linarith [s.coe_nonneg, T.coe_nonneg], NNReal.coe_le_coe.mpr hs.2⟩
      have hspi := tendsto_leftItoSum_stieltjesProcessIntegral (Y := Y) (A := A) (t := T)
        (ω := ω) hY_cont hAc hAbv (dyadicGrid_mono T) (dyadicGrid_zero T) (dyadicGrid_last T)
        (dyadicGrid_mesh T) (dyadicGrid_tendsto T)
      have heq := stieltjesProcessIntegral_eq_setIntegral_stieltjesFunction
        (FA := StieltjesFunction.id) (Y := Y) (A := A) (T := T) (ω := ω)
        hY_cont hAc hAm fun s hs ↦ by simp [A, Real.coe_toNNReal s hs.1]
      rw [← Real.volume_eq_stieltjes_id, ← intervalIntegral.integral_of_le T.coe_nonneg] at heq
      rw [heq] at hspi
      have hfhp_eq : finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r T ω =
          ∫ s in (0 : ℝ)..(T : ℝ), Y s.toNNReal ω := by
        rw [finiteHorizonProfit_def]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le T.coe_nonneg] at hs
        dsimp only [Y]; rw [Real.coe_toNNReal s hs.1]
      rw [hfhp_eq]
      exact hspi.congr fun m ↦ by simp only [leftItoSum_def, A]; rfl
    have hmeas : StronglyMeasurable (finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r T) :=
      stronglyMeasurable_of_tendsto atTop hS_sm (tendsto_pi_nhds.mpr hS_lim)
    refine (integrable_const (M_π / α)).mono' hmeas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [finiteHorizonProfit_def, Real.norm_eq_abs]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun s : ℝ ↦ Real.exp (-α * s) *
        profitFn a₀ a₁ a₂ cᵥ (p s.toNNReal ω) (u s.toNNReal ω) (r s.toNNReal ω))
      (g := fun s : ℝ ↦ Real.exp (-α * s) * M_π) T.coe_nonneg
      (.of_forall fun (s : ℝ) _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-α * s))]
        exact mul_le_mul_of_nonneg_left (hpi_bd s.toNNReal ω) (Real.exp_pos (-α * s)).le)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).intervalIntegrable (μ := volume) 0 (T : ℝ))
    rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, integral_exp_neg_mul hα.ne',
      mul_zero, Real.exp_zero] at hnorm
    have hle1 : (1 - Real.exp (-α * (T : ℝ))) / α * M_π ≤ M_π / α := by
      have h1 : (1 - Real.exp (-α * (T : ℝ))) ≤ 1 := by linarith [Real.exp_pos (-α * (T : ℝ))]
      have hM_π_nn : 0 ≤ M_π := (abs_nonneg _).trans (hpi_bd 0 ω)
      calc
        (1 - Real.exp (-α * (T : ℝ))) / α * M_π ≤ 1 / α * M_π := by gcongr
        _ = M_π / α := by ring
    exact hnorm.trans hle1
  have hsde' (ω : Ω) (t : ℝ≥0) :
      IntervalIntegrable (fun s : ℝ ↦ recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω))
        volume 0 (t : ℝ) ∧
      r t ω = r 0 ω + (∫ s in (0 : ℝ)..(t : ℝ),
        recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω)) +
        σ * (W t ω - W 0 ω) + L t ω - U t ω :=
    ⟨(hsde ω t).1, by rw [hr0 ω]; exact (hsde ω t).2⟩
  have hL_int (T : ℝ≥0) : Integrable (fun ω ↦ L T ω) P :=
    integrable_localTimeL (b := fun t ω ↦ recyclingDrift γ δ (u t ω) (r t ω)) (σ := σ)
      hF hB hr_sa hL_sa hr_mem
      (fun ω ↦ ⟨hcont_r ω, hcont_L ω, hcont_U ω⟩) hmono_L hmono_U hL0 hU0
      hsde' hcompl T (integrable_const (M_b * (T : ℝ)))
      (.of_forall fun ω ↦ by
        have hm := intervalIntegral.integral_mono_on T.coe_nonneg (hsde ω T).1.norm
          intervalIntegrable_const (fun (s : ℝ) _ ↦ hM_b_bd s.toNNReal ω)
        simpa [smul_eq_mul, mul_comm] using hm)
  have hIL_int (T : ℝ≥0) : Integrable
      (fun ω ↦ stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) L T ω) P :=
    integrable_stieltjesProcessIntegral_exp hL_sa hmono_L hcont_L hL0 T (hL_int T) α
  have hpen_int (T : ℝ≥0) : Integrable (finiteHorizonPenalty C_L α L T) P :=
    (hIL_int T).const_mul C_L
  have hJ_exists : ∃ J : ℝ, HasObjectiveValue P a₀ a₁ a₂ cᵥ α C_L u p r L J := by
    let f_test (x : ℝ) : ℝ := (1 / 2) * (1 - x) ^ 2
    have hf_cd : ContDiff ℝ 2 f_test :=
      contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2)
    have hf_d1 (x : ℝ) : HasDerivAt f_test (-(1 - x)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      exact ((h1.pow 2).const_mul (1 / 2)).congr_deriv (by ring)
    have hf_d2 (x : ℝ) : HasDerivAt (fun y ↦ deriv f_test y) 1 x := by
      have heq : (fun y : ℝ ↦ deriv f_test y) = fun y ↦ y - 1 := by
        ext y; rw [(hf_d1 y).deriv]; ring
      rw [heq]; simpa using (hasDerivAt_id x).sub_const (1 : ℝ)
    have hIL_bd (T : ℝ≥0) : ∫ ω,
        stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) L T ω ∂P ≤
        1 / 2 + ((1 / 2) * σ ^ 2 + M_b) / α := by
      have hH_bd : ∀ᵐ ω ∂P, ∫ s in (0 : ℝ)..(T : ℝ),
          |recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω)| ≤ M_b * (T : ℝ) :=
        .of_forall fun ω ↦ by
          have hm := intervalIntegral.integral_mono_on T.coe_nonneg (hsde ω T).1.norm
            intervalIntegrable_const (fun (s : ℝ) _ ↦ hM_b_bd s.toNNReal ω)
          simpa [smul_eq_mul, mul_comm] using hm
      have hito := ito_reflected_expectation_of_contDiff
        (b := fun t ω ↦ recyclingDrift γ δ (u t ω) (r t ω)) (σ := σ) hF hB hr_sa hL_sa hU_sa hr_mem
        (fun ω ↦ ⟨hcont_r ω, hcont_L ω, hcont_U ω⟩) hmono_L hmono_U hL0 hU0
        hsde' hcompl T (integrable_const (M_b * (T : ℝ))) hH_bd hf_cd α
      have hgen_int := integrable_ito_reflected_generator
        (b := fun t ω ↦ recyclingDrift γ δ (u t ω) (r t ω)) (σ := σ) hF hB hr_sa hL_sa hU_sa hr_mem
        (fun ω ↦ ⟨hcont_r ω, hcont_L ω, hcont_U ω⟩) hmono_L hmono_U hL0 hU0
        hsde' hcompl T (integrable_const (M_b * (T : ℝ))) hH_bd
        hf_cd.contDiffOn α
      have hgen_eq : ∀ ω, (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
          ((1 / 2) * σ ^ 2 * derivWithin (derivWithin f_test (Icc 0 1)) (Icc 0 1) (r s.toNNReal ω) +
            derivWithin f_test (Icc 0 1) (r s.toNNReal ω) *
              recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω) -
            α * f_test (r s.toNNReal ω))) =
          ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
            ((1 / 2) * σ ^ 2 * deriv (deriv f_test) (r s.toNNReal ω) +
              deriv f_test (r s.toNNReal ω) *
                recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω) -
              α * f_test (r s.toNNReal ω)) := fun ω ↦
        intervalIntegral.integral_congr fun s _ ↦ by
          have hdr := derivWithin_Icc_eq_deriv_of_contDiff hf_cd (hr_mem s.toNNReal ω)
          rw [hdr.1, hdr.2]
      have hgen_int' : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
          ((1 / 2) * σ ^ 2 * deriv (deriv f_test) (r s.toNNReal ω) +
            deriv f_test (r s.toNNReal ω) *
              recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω) -
            α * f_test (r s.toNNReal ω))) P := by
        simpa only [← funext hgen_eq] using hgen_int
      have hgen_le : ∫ ω, (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
          ((1 / 2) * σ ^ 2 * deriv (deriv f_test) (r s.toNNReal ω) +
            deriv f_test (r s.toNNReal ω) *
              recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω) -
            α * f_test (r s.toNNReal ω))) ∂P ≤ ((1 / 2) * σ ^ 2 + M_b) / α := by
        have hmaj : Integrable (fun _ : Ω ↦ ((1 / 2) * σ ^ 2 + M_b) / α) P := integrable_const _
        refine (integral_mono hgen_int' hmaj fun ω ↦ ?_).trans ?_
        · have hint_l : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-α * s) *
              ((1 / 2) * σ ^ 2 * deriv (deriv f_test) (r s.toNNReal ω) +
                deriv f_test (r s.toNNReal ω) *
                  recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω) -
                α * f_test (r s.toNNReal ω))) volume 0 (T : ℝ) := by
            have h1 : Continuous (fun s : ℝ ↦ deriv f_test (r s.toNNReal ω)) := by
              have heq1 : deriv f_test = fun y ↦ -(1 - y) := funext fun y ↦ (hf_d1 y).deriv
              rw [heq1]
              exact ((continuous_const.sub ((hcont_r ω).comp continuous_real_toNNReal)).neg)
            have h2 : Continuous (fun s : ℝ ↦ deriv (deriv f_test) (r s.toNNReal ω)) := by
              have heq2 : deriv (deriv f_test) = fun _ ↦ (1 : ℝ) :=
                funext fun y ↦ (hf_d2 y).deriv
              rw [heq2]; exact continuous_const
            have hc_b : Continuous (fun s : ℝ ↦
                recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω)) := by
              have hcr : Continuous (fun s : ℝ ↦ r s.toNNReal ω) :=
                (hcont_r ω).comp continuous_real_toNNReal
              have hcu : Continuous (fun s : ℝ ↦ u s.toNNReal ω) :=
                hu_cont.comp_continuous hcr fun s ↦ hr_mem s.toNNReal ω
              exact ((continuous_const.mul (hcu.rpow_const fun _ ↦
                Or.inr (div_pos one_pos (by linarith)).le)).mul (continuous_const.sub hcr)).sub
                  (continuous_const.mul hcr)
            have hc_f : Continuous (fun s : ℝ ↦ f_test (r s.toNNReal ω)) :=
              hf_cd.continuous.comp ((hcont_r ω).comp continuous_real_toNNReal)
            exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
              (((continuous_const.mul h2).add (h1.mul hc_b)).sub
                (continuous_const.mul hc_f))).intervalIntegrable 0 (T : ℝ)
          have hint_r : IntervalIntegrable (fun s : ℝ ↦
              Real.exp (-α * s) * ((1 / 2) * σ ^ 2 + M_b)) volume 0 (T : ℝ) :=
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
              continuous_const).intervalIntegrable 0 (T : ℝ)
          have hpt : ∀ s ∈ Icc (0 : ℝ) (T : ℝ),
              Real.exp (-α * s) * ((1 / 2) * σ ^ 2 * deriv (deriv f_test) (r s.toNNReal ω) +
                deriv f_test (r s.toNNReal ω) *
                  recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω) -
                α * f_test (r s.toNNReal ω)) ≤
              Real.exp (-α * s) * ((1 / 2) * σ ^ 2 + M_b) := fun s _ ↦ by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have hrm := hr_mem s.toNNReal ω
            have hd2 : deriv (deriv f_test) (r s.toNNReal ω) = 1 := (hf_d2 _).deriv
            have hd1 : |deriv f_test (r s.toNNReal ω)| ≤ 1 := by
              rw [(hf_d1 _).deriv, abs_neg, abs_of_nonneg (sub_nonneg.mpr hrm.2)]
              linarith [hrm.1]
            have hmul_b : deriv f_test (r s.toNNReal ω) *
                recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω) ≤ M_b := by
              calc
                _ ≤ |deriv f_test (r s.toNNReal ω) *
                      recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω)| := le_abs_self _
                _ = |deriv f_test (r s.toNNReal ω)| *
                      |recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω)| := abs_mul _ _
                _ ≤ 1 * M_b := mul_le_mul hd1 (hM_b_bd s.toNNReal ω) (abs_nonneg _) zero_le_one
                _ = M_b := one_mul _
            have hf_nn : 0 ≤ f_test (r s.toNNReal ω) := by dsimp [f_test]; positivity
            rw [hd2, mul_one]; nlinarith
          have hmono := intervalIntegral.integral_mono_on T.coe_nonneg hint_l hint_r hpt
          rw [intervalIntegral.integral_mul_const, integral_exp_neg_mul hα.ne',
            mul_zero, Real.exp_zero] at hmono
          have hsub : (1 - Real.exp (-α * (T : ℝ))) / α * ((1 / 2) * σ ^ 2 + M_b) ≤
              ((1 / 2) * σ ^ 2 + M_b) / α := by
            have h1 : 1 - Real.exp (-α * (T : ℝ)) ≤ 1 := by linarith [Real.exp_pos (-α * (T : ℝ))]
            have h2 : 0 ≤ (1 / 2) * σ ^ 2 + M_b := by
              have : 0 ≤ M_b := (abs_nonneg _).trans (hM_b_bd 0 ω)
              positivity
            calc
              (1 - Real.exp (-α * (T : ℝ))) / α * ((1 / 2) * σ ^ 2 + M_b)
                  ≤ 1 / α * ((1 / 2) * σ ^ 2 + M_b) := by gcongr
              _ = ((1 / 2) * σ ^ 2 + M_b) / α := by ring
          exact hmono.trans hsub
        · rw [integral_const, smul_eq_mul, Measure.real, hprob.measure_univ,
              ENNReal.toReal_one, one_mul]
      have hd0 : deriv f_test 0 = -1 := by rw [(hf_d1 0).deriv]; norm_num
      have hd1 : deriv f_test 1 = 0 := by rw [(hf_d1 1).deriv]; norm_num
      rw [hd0, hd1] at hito
      have hfT_nn : 0 ≤ ∫ ω, Real.exp (-α * (T : ℝ)) * f_test (r T ω) ∂P :=
        integral_nonneg fun ω ↦ mul_nonneg (Real.exp_pos _).le (by dsimp [f_test]; positivity)
      have hf0_le : ∫ ω, f_test (r 0 ω) ∂P ≤ 1 / 2 := by
        have hpt0 : ∀ ω, f_test (r 0 ω) = f_test r₀ := fun ω ↦ by rw [hr0 ω]
        simp_rw [hpt0, integral_const, smul_eq_mul, Measure.real, hprob.measure_univ,
          ENNReal.toReal_one, one_mul]
        dsimp [f_test]; nlinarith [hr₀.1, hr₀.2, sq_nonneg (1 - r₀)]
      linarith
    let J_P (T : ℝ≥0) : ℝ := ∫ ω, finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r T ω ∂P
    let J_I (T : ℝ≥0) : ℝ :=
      ∫ ω, stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) L T ω ∂P
    have hJP_cauchy : CauchySeq J_P := by
      rw [cauchySeq_iff_tendsto_dist_atTop_0]
      have hdist (T₁ T₂ : ℝ≥0) :
          dist (J_P T₁) (J_P T₂) ≤ (M_π / α) * Real.exp (-α * ((min T₁ T₂ : ℝ≥0) : ℝ)) := by
        suffices h : ∀ A B : ℝ≥0, A ≤ B →
            |J_P B - J_P A| ≤ (M_π / α) * Real.exp (-α * (A : ℝ)) by
          rcases le_total T₁ T₂ with h12 | h21
          · rw [min_eq_left h12, Real.dist_eq, abs_sub_comm]; exact h T₁ T₂ h12
          · rw [min_eq_right h21, Real.dist_eq]; exact h T₂ T₁ h21
        intro A B hAB
        rw [← integral_sub (hprof_int B) (hprof_int A), ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hpt (ω : Ω) : ‖finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r B ω -
            finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r A ω‖ ≤
            (M_π / α) * Real.exp (-α * (A : ℝ)) := by
          rw [finiteHorizonProfit_def, finiteHorizonProfit_def,
            intervalIntegral.integral_interval_sub_left (hpi_int ω B) (hpi_int ω A)]
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le
            (f := fun s : ℝ ↦ Real.exp (-α * s) *
              profitFn a₀ a₁ a₂ cᵥ (p s.toNNReal ω) (u s.toNNReal ω) (r s.toNNReal ω))
            (g := fun s : ℝ ↦ Real.exp (-α * s) * M_π) (NNReal.coe_le_coe.mpr hAB)
            (.of_forall fun (s : ℝ) _ ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-α * s))]
              exact mul_le_mul_of_nonneg_left (hpi_bd s.toNNReal ω) (Real.exp_pos (-α * s)).le)
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
              continuous_const).intervalIntegrable (μ := volume) (A : ℝ) (B : ℝ))
          rw [intervalIntegral.integral_mul_const, integral_exp_neg_mul hα.ne'] at hnorm
          have hle : (Real.exp (-α * (A : ℝ)) - Real.exp (-α * (B : ℝ))) / α * M_π ≤
              (M_π / α) * Real.exp (-α * (A : ℝ)) := by
            have h1 : Real.exp (-α * (A : ℝ)) - Real.exp (-α * (B : ℝ)) ≤
                Real.exp (-α * (A : ℝ)) := by linarith [Real.exp_pos (-α * (B : ℝ))]
            have hM_π_nn : 0 ≤ M_π := (abs_nonneg _).trans (hpi_bd 0 ω)
            calc
              (Real.exp (-α * (A : ℝ)) - Real.exp (-α * (B : ℝ))) / α * M_π
                  ≤ Real.exp (-α * (A : ℝ)) / α * M_π := by gcongr
              _ = (M_π / α) * Real.exp (-α * (A : ℝ)) := by ring
          exact hnorm.trans hle
        refine (integral_mono ((hprof_int B).sub (hprof_int A)).norm (integrable_const _) hpt).trans
          ?_
        rw [integral_const, smul_eq_mul, Measure.real, hprob.measure_univ,
          ENNReal.toReal_one, one_mul]
      have hmin : Tendsto (fun p : ℝ≥0 × ℝ≥0 ↦ min p.1 p.2) atTop atTop :=
        tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr
          ⟨(b, b), fun x hx ↦ le_min hx.1 hx.2⟩
      have hexp : Tendsto (fun t : ℝ≥0 ↦ (M_π / α) * Real.exp (-α * (t : ℝ))) atTop (𝓝 0) := by
        simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
          ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop hα)).congr fun t ↦ by
            simp).const_mul (M_π / α)
      exact squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ hdist p.1 p.2) (hexp.comp hmin)
    obtain ⟨L_P, hL_P⟩ := cauchySeq_tendsto_of_complete hJP_cauchy
    have hJI_mono : Monotone J_I := fun T₁ T₂ hT ↦ integral_mono (hIL_int T₁) (hIL_int T₂)
      fun ω ↦ stieltjesProcessIntegral_exp_mono (hL0 ω) (hmono_L ω) (hcont_L ω) hT
    have hJI_bdd : BddAbove (range J_I) :=
      ⟨1 / 2 + ((1 / 2) * σ ^ 2 + M_b) / α, by rintro _ ⟨T, rfl⟩; exact hIL_bd T⟩
    have hJI_lim : Tendsto J_I atTop (𝓝 (⨆ T, J_I T)) := tendsto_atTop_ciSup hJI_mono hJI_bdd
    refine ⟨L_P - C_L * (⨆ T, J_I T), ?_⟩
    rw [hasObjectiveValue_iff]
    refine (hL_P.sub (hJI_lim.const_mul C_L)).congr fun T ↦ ?_
    rw [integral_sub (hprof_int T) (hpen_int T)]
    dsimp only [J_P, J_I]
    simp_rw [finiteHorizonPenalty_def, integral_const_mul]; rfl
  refine ⟨Ω, mΩ, ℱ, P, W, u, p, r, L, U, ?_, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  exact ⟨hF, hB, hu_sa, hp_sa, hr_sa, hL_sa, hU_sa,
    fun t ω ↦ hu_nn _ (hr_mem t ω), fun t ω ↦ hp_pos _ (hr_mem t ω),
    fun p₀' hp₀' t ω ↦ by cases hp₀'; exact hp_le _ (hr_mem t ω),
    hr_mem, hr0, fun ω ↦ ⟨hcont_r ω, hcont_L ω, hcont_U ω, hmono_L ω, hmono_U ω, hL0 ω, hU0 ω⟩,
    hsde, hcompl, hpi_int, hprof_int, hpen_int, hJ_exists⟩

/-- Non-vacuity for arbitrary valid model parameters `(r₀, p₀, γ, δ, σ, a₀, a₁, a₂, cᵥ, α, C_L)`
via constant zero innovation `u ≡ 0` and price cap `p ≡ p₀`. -/
theorem exists_isAdmissibleControl_of_general_params
    {r₀ p₀ γ δ σ a₀ a₁ a₂ cᵥ α C_L : ℝ}
    (hr₀ : r₀ ∈ Icc 0 1) (hγ : 1 < γ) (ha₂ : 0 ≤ a₂) (hp₀ : 0 < p₀)
    (hδ : 0 ≤ δ) (hα : 0 < α) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : Measure Ω) (W u p r L U : ℝ≥0 → Ω → ℝ),
      IsAdmissibleControl ℱ P W r₀ (some p₀) γ δ σ a₀ a₁ a₂ cᵥ α C_L u p r L U := by
  obtain ⟨Ω, mΩ, ℱ, P, W, u, p, r, L, U, hadm, _⟩ :=
    exists_isAdmissibleControl_of_feedback_drift (r₀ := r₀) (p₀ := p₀) (γ := γ) (δ := δ)
      (σ := σ) (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (cᵥ := cᵥ) (α := α) (C_L := C_L) (K := δ)
      (μ := fun z ↦ -δ * z) (u_fb := fun _ ↦ 0) (p_fb := fun _ ↦ p₀)
      hr₀ hγ ha₂ hα hδ
      (continuous_const.mul continuous_id).continuousOn
      (fun z₁ _ z₂ _ ↦ by
        rw [show -δ * z₁ - -δ * z₂ = -(δ * (z₁ - z₂)) by ring, abs_neg, abs_mul,
          abs_of_nonneg hδ])
      continuousOn_const continuousOn_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ hp₀)
      (fun _ _ ↦ le_rfl) (fun z _ ↦ by
        rw [recyclingDrift_def, Real.zero_rpow (div_pos one_pos (by linarith)).ne']; ring)
  exact ⟨Ω, mΩ, ℱ, P, W, u, p, r, L, U, hadm⟩

end FeedbackControl

end Papers.arxiv_2604_01402
