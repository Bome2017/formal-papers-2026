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

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2604_01402.Control
public import Papers.arxiv_2604_01402.HJB

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2604_01402.FeedbackControl
import Papers.arxiv_2604_01402.ReflectedIto
import Papers.arxiv_2604_01402.ShootingODE.Profile
import Papers.arxiv_2604_01402.ShootingODE.System
import TauCeti.Probability.BrownianMotion.Filtered

/-!
# Verification Lemma and Optimal Joint Control Theorem

This module proves the verification upper bound (`Lemma \ref{veriflemma}`) and the optimality /
attainability theorem (`Theorem \ref{An optimal control}`) connecting `IsHJBSolution` to the
regulated infinite-horizon stochastic control problem `valueFn` for Bowen Xie and Yijin Gao,
*Joint Pricing and Innovation Control in Regulated Recycling-Rate Diffusion* (`arXiv:2604.01402v1`),
in the bounded-price regime `0 < a₁ ≤ 1`, `cᵥ ≤ p₀`, under standard Lean axioms.

## Main declarations

* `verification_lemma` (`veriflemma`): any `C²([0, 1])` solution `Q` to `IsHJBSolution` dominates
  every admissible control's objective value and hence satisfies `valueFn r₀ (some p₀) ≤ Q r₀`.
* `bddAbove_admissibleObjectives`: boundedness above of `admissibleObjectives` given
  `IsHJBSolution`.
* `optimal_control` (`An optimal control`): given `Q` solving `IsHJBSolution` (under `0 < C_L`),
  the feedback policy `u*(r) = ((1 - r) * Q'(r))^(γ/(γ-1))`, `p*(r) = p₀` generates an admissible
  reflected diffusion on canonical Wiener space attaining `J = Q(r₀) = valueFn r₀ (some p₀)`.

## Source correspondence

* `main.tex` (`arXiv:2604.01402v1`), Section 4:
  * Lemma 1 (`veriflemma`): `verification_lemma`.
  * Theorem 3 (`An optimal control`): `optimal_control`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace Papers.arxiv_2604_01402

section Verification

private lemma continuousOn_Q_derivs {Q : ℝ → ℝ} (hQ : ContDiffOn ℝ 2 Q (Icc 0 1)) :
    ContinuousOn Q (Icc 0 1) ∧
      ContinuousOn (derivWithin Q (Icc 0 1)) (Icc 0 1) ∧
      ContinuousOn (derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1)) (Icc 0 1) := by
  have hchar := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := 2)
    uniqueDiffOn_Icc_zero_one).mp hQ
  refine ⟨by simpa [iteratedDerivWithin_zero] using hchar.1 0 (by decide),
    by simpa [iteratedDerivWithin_one] using hchar.1 1 (by decide), ?_⟩
  have h2 := hchar.1 2 (by decide)
  exact h2.congr fun x _ ↦ by
    rw [iteratedDerivWithin_eq_iterate, Function.iterate_succ', Function.iterate_one,
      Function.comp_apply]

private lemma integrable_exp_Q_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {r : ℝ≥0 → Ω → ℝ}
    (hr_sa : StronglyAdapted ℱ r) (hr_mem : ∀ t ω, r t ω ∈ Icc (0 : ℝ) 1)
    {Q : ℝ → ℝ} (hQ_cont : ContinuousOn Q (Icc 0 1)) (α : ℝ) (T : ℝ≥0) :
    ∃ M_Q : ℝ, 0 ≤ M_Q ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |Q x| ≤ M_Q) ∧
      Integrable (fun ω ↦ Real.exp (-α * (T : ℝ)) * Q (r T ω)) P ∧
      |∫ ω, Real.exp (-α * (T : ℝ)) * Q (r T ω) ∂P| ≤ Real.exp (-α * (T : ℝ)) * M_Q := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ_cont
  let M_Q : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M_Q := le_max_right _ _
  have hQ_bd : ∀ x ∈ Icc (0 : ℝ) 1, |Q x| ≤ M_Q := fun x hx ↦
    (Real.norm_eq_abs (Q x) ▸ hM₀ x hx).trans (le_max_left _ _)
  have hproj : Continuous (fun y : ℝ ↦ Q (Set.projIcc 0 1 zero_le_one y : ℝ)) :=
    hQ_cont.comp_continuous (continuous_subtype_val.comp
      ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _))
      fun _ ↦ Subtype.coe_prop _
  have heq_r : (fun ω ↦ Q (r T ω)) = fun ω ↦ Q (Set.projIcc 0 1 zero_le_one (r T ω) : ℝ) := by
    ext ω; rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hr_mem T ω))]
  have hsm : StronglyMeasurable (fun ω ↦ Real.exp (-α * (T : ℝ)) * Q (r T ω)) := by
    rw [show (fun ω ↦ Real.exp (-α * (T : ℝ)) * Q (r T ω)) =
        fun ω ↦ Real.exp (-α * (T : ℝ)) * Q (Set.projIcc 0 1 zero_le_one (r T ω) : ℝ) by
      ext ω; exact congrArg (Real.exp (-α * (T : ℝ)) * ·) (congrFun heq_r ω)]
    exact (((hproj.measurable).comp ((hr_sa T).mono (ℱ.le T)).measurable).stronglyMeasurable
      ).const_mul _
  have hint : Integrable (fun ω ↦ Real.exp (-α * (T : ℝ)) * Q (r T ω)) P :=
    (integrable_const (Real.exp (-α * (T : ℝ)) * M_Q)).mono' hsm.aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hQ_bd (r T ω) (hr_mem T ω)) (Real.exp_pos _).le)
  have hnorm_int : |∫ ω, Real.exp (-α * (T : ℝ)) * Q (r T ω) ∂P| ≤
      Real.exp (-α * (T : ℝ)) * M_Q := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono hint.norm (integrable_const (Real.exp (-α * (T : ℝ)) * M_Q))
      fun ω ↦ ?_).trans ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hQ_bd (r T ω) (hr_mem T ω)) (Real.exp_pos _).le
    · rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  exact ⟨M_Q, hM_nn, hQ_bd, hint, hnorm_int⟩

private lemma admissible_objective_le_of_hjb {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {r₀ p₀ γ δ σ a₀ a₁ a₂ cᵥ α C_L : ℝ} {u p r L U : ℝ≥0 → Ω → ℝ} {Q : ℝ → ℝ}
    (hγ : 1 < γ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1) (ha₂ : 0 ≤ a₂)
    (hcᵥ : 0 ≤ cᵥ) (hα : 0 < α)
    (hQ : IsHJBSolution σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ Q)
    (hadm : IsAdmissibleControl ℱ P W r₀ (some p₀) γ δ σ a₀ a₁ a₂ cᵥ α C_L u p r L U)
    {J : ℝ} (hJ : HasObjectiveValue P a₀ a₁ a₂ cᵥ α C_L u p r L J) :
    J ≤ Q r₀ := by
  have hadm' := hadm
  obtain ⟨hF, hB, _, _, hr_sa, hL_sa, hU_sa, hu_nn, hp_pos, hp_le', hr_mem, hr0, hcont_all,
    hsde_r0, hcompl, hpi_int, hprof_int, hpen_int, _⟩ := hadm'
  have hp_le : ∀ t ω, p t ω ≤ p₀ := hp_le' p₀ rfl
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hQ_cd, hQ0, hQ1, hQ_lub⟩ := isHJBSolution_iff.mp hQ
  obtain ⟨hQ_cont, hQ'_cont, hQ''_cont⟩ := continuousOn_Q_derivs hQ_cd
  have hL_mono (ω : Ω) := (hcont_all ω).2.2.2.1
  have hU_mono (ω : Ω) := (hcont_all ω).2.2.2.2.1
  have hL0 (ω : Ω) := (hcont_all ω).2.2.2.2.2.1
  have hU0 (ω : Ω) := (hcont_all ω).2.2.2.2.2.2
  have hsde (ω : Ω) (t : ℝ≥0) :
      IntervalIntegrable (fun s : ℝ ↦ recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω))
        volume 0 (t : ℝ) ∧
      r t ω = r 0 ω + (∫ s in (0 : ℝ)..(t : ℝ),
        recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω)) +
        σ * (W t ω - W 0 ω) + L t ω - U t ω :=
    ⟨(hsde_r0 ω t).1, by rw [hr0 ω]; exact (hsde_r0 ω t).2⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ_cont
  let M_Q : ℝ := max M₀ 0
  have hQ_bd : ∀ x ∈ Icc (0 : ℝ) 1, |Q x| ≤ M_Q := fun x hx ↦
    (Real.norm_eq_abs (Q x) ▸ hM₀ x hx).trans (le_max_left _ _)
  have hT_bound (T : ℝ≥0) :
      (∫ ω, (finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r T ω -
        finiteHorizonPenalty C_L α L T ω) ∂P) ≤ Q r₀ + Real.exp (-α * (T : ℝ)) * M_Q := by
    obtain ⟨H₀, hH_int, hH_bd⟩ :=
      bound_integral_abs_recyclingDrift hγ ha₀ ha₁_le ha₂ hcᵥ hα.le hadm T
    have hito := ito_reflected_expectation
      (b := fun t ω ↦ recyclingDrift γ δ (u t ω) (r t ω)) (σ := σ)
      hF hB hr_sa hL_sa hU_sa hr_mem (fun ω ↦ ⟨(hcont_all ω).1, (hcont_all ω).2.1,
        (hcont_all ω).2.2.1⟩) hL_mono hU_mono hL0 hU0 hsde hcompl T hH_int (.of_forall hH_bd)
      hQ_cd α
    have hgen_int := integrable_ito_reflected_generator
      (b := fun t ω ↦ recyclingDrift γ δ (u t ω) (r t ω)) (σ := σ)
      hF hB hr_sa hL_sa hU_sa hr_mem (fun ω ↦ ⟨(hcont_all ω).1, (hcont_all ω).2.1,
        (hcont_all ω).2.2.1⟩) hL_mono hU_mono hL0 hU0 hsde hcompl T hH_int (.of_forall hH_bd)
      hQ_cd α
    have hgen_le_omega : ∀ ω,
        (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
          ((1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) (r s.toNNReal ω) +
            derivWithin Q (Icc 0 1) (r s.toNNReal ω) *
              recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω) -
            α * Q (r s.toNNReal ω))) ≤
        -finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r T ω := by
      intro ω
      rw [finiteHorizonProfit_def, ← intervalIntegral.integral_neg]
      have hcr : Continuous (fun s : ℝ ↦ r s.toNNReal ω) :=
        (hcont_all ω).1.comp continuous_real_toNNReal
      have hexp_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-α * s)) (Icc 0 (T : ℝ)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      have hint_a : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-α * s) *
          ((1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) (r s.toNNReal ω) -
            α * Q (r s.toNNReal ω))) volume 0 (T : ℝ) := by
        have hc1 : ContinuousOn (fun s : ℝ ↦
            derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) (r s.toNNReal ω)) (Icc 0 (T : ℝ)) :=
          hQ''_cont.comp hcr.continuousOn fun s _ ↦ hr_mem s.toNNReal ω
        have hc2 : ContinuousOn (fun s : ℝ ↦ Q (r s.toNNReal ω)) (Icc 0 (T : ℝ)) :=
          hQ_cont.comp hcr.continuousOn fun s _ ↦ hr_mem s.toNNReal ω
        have hc := hexp_cont.mul
          (((continuousOn_const (c := (1 / 2) * σ ^ 2)).mul hc1).sub
            ((continuousOn_const (c := α)).mul hc2))
        exact hc.intervalIntegrable_of_Icc T.coe_nonneg
      have hint_b : IntervalIntegrable (fun s : ℝ ↦
          (Real.exp (-α * s) * derivWithin Q (Icc 0 1) (r s.toNNReal ω)) *
            recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω)) volume 0 (T : ℝ) :=
        (hsde ω T).1.continuousOn_mul <| by
          rw [uIcc_of_le T.coe_nonneg]
          exact hexp_cont.mul (hQ'_cont.comp hcr.continuousOn fun s _ ↦ hr_mem s.toNNReal ω)
      have hint_l : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-α * s) *
          ((1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) (r s.toNNReal ω) +
            derivWithin Q (Icc 0 1) (r s.toNNReal ω) *
              recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω) -
            α * Q (r s.toNNReal ω))) volume 0 (T : ℝ) := by
        have heq : (fun s : ℝ ↦ Real.exp (-α * s) *
            ((1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) (r s.toNNReal ω) +
              derivWithin Q (Icc 0 1) (r s.toNNReal ω) *
                recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω) -
              α * Q (r s.toNNReal ω))) =
            fun s : ℝ ↦ Real.exp (-α * s) *
              ((1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) (r s.toNNReal ω) -
                α * Q (r s.toNNReal ω)) +
              (Real.exp (-α * s) * derivWithin Q (Icc 0 1) (r s.toNNReal ω)) *
                recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω) := by ext s; ring
        rw [heq]; exact hint_a.add hint_b
      refine intervalIntegral.integral_mono_on T.coe_nonneg hint_l (hpi_int ω T).neg fun s _ ↦ ?_
      have hlub := (hQ_lub (r s.toNNReal ω) (hr_mem s.toNNReal ω)).1
      have hmem : (1 / 2) * σ ^ 2 *
          derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) (r s.toNNReal ω) +
          derivWithin Q (Icc 0 1) (r s.toNNReal ω) *
            recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω) +
          profitFn a₀ a₁ a₂ cᵥ (p s.toNNReal ω) (u s.toNNReal ω) (r s.toNNReal ω) ≤
          α * Q (r s.toNNReal ω) :=
        hlub ⟨u s.toNNReal ω, p s.toNNReal ω, hu_nn s.toNNReal ω,
          ⟨hp_pos s.toNNReal ω, hp_le s.toNNReal ω⟩, rfl⟩
      have hexp_nn : 0 ≤ Real.exp (-α * s) := (Real.exp_pos _).le
      have hsub : (1 / 2) * σ ^ 2 *
          derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) (r s.toNNReal ω) +
          derivWithin Q (Icc 0 1) (r s.toNNReal ω) *
            recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω) -
          α * Q (r s.toNNReal ω) ≤
          -profitFn a₀ a₁ a₂ cᵥ (p s.toNNReal ω) (u s.toNNReal ω) (r s.toNNReal ω) := by linarith
      simpa [mul_neg] using mul_le_mul_of_nonneg_left hsub hexp_nn
    have hgen_le : (∫ ω, (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
          ((1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) (r s.toNNReal ω) +
            derivWithin Q (Icc 0 1) (r s.toNNReal ω) *
              recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω) -
            α * Q (r s.toNNReal ω))) ∂P) ≤
        -∫ ω, finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r T ω ∂P := by
      rw [← integral_neg]
      exact integral_mono hgen_int (hprof_int T).neg hgen_le_omega
    have hr0_int : ∫ ω, Q (r 0 ω) ∂P = Q r₀ := by
      have heq : (fun ω ↦ Q (r 0 ω)) = fun _ ↦ Q r₀ := funext fun ω ↦ by rw [hr0 ω]
      rw [heq, integral_const, smul_eq_mul, Measure.real, measure_univ,
        ENNReal.toReal_one, one_mul]
    have hpen_eq :
        C_L * ∫ ω, stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) L T ω ∂P =
        ∫ ω, finiteHorizonPenalty C_L α L T ω ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ω ↦ (finiteHorizonPenalty_def C_L α L T ω).symm)
    rw [hQ0, hQ1, zero_mul, sub_zero, hr0_int, hpen_eq] at hito
    have hsub_int : ∫ ω, (finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r T ω -
          finiteHorizonPenalty C_L α L T ω) ∂P =
        (∫ ω, finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r T ω ∂P) -
          ∫ ω, finiteHorizonPenalty C_L α L T ω ∂P :=
      integral_sub (hprof_int T) (hpen_int T)
    obtain ⟨M_Q', hMQ'_nn, _, hT_int, hT_norm⟩ :=
      integrable_exp_Q_bound (P := P) hr_sa hr_mem hQ_cont α T
    have hT_bd : -∫ ω, Real.exp (-α * (T : ℝ)) * Q (r T ω) ∂P ≤ Real.exp (-α * (T : ℝ)) * M_Q := by
      have hneg := (neg_abs_le (∫ ω, Real.exp (-α * (T : ℝ)) * Q (r T ω) ∂P))
      have hnorm : |∫ ω, Real.exp (-α * (T : ℝ)) * Q (r T ω) ∂P| ≤
          Real.exp (-α * (T : ℝ)) * M_Q := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (integral_mono hT_int.norm (integrable_const (Real.exp (-α * (T : ℝ)) * M_Q))
          fun ω ↦ ?_).trans ?_
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (hQ_bd (r T ω) (hr_mem T ω)) (Real.exp_pos _).le
        · rw [integral_const, smul_eq_mul, Measure.real, measure_univ,
            ENNReal.toReal_one, one_mul]
      linarith
    linarith
  have hexp_lim :
      Tendsto (fun T : ℝ≥0 ↦ Q r₀ + Real.exp (-α * (T : ℝ)) * M_Q) atTop (𝓝 (Q r₀)) := by
    have h1 : Tendsto (fun T : ℝ≥0 ↦ Real.exp (-α * (T : ℝ))) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop hα)).congr fun T ↦ by simp
    simpa using tendsto_const_nhds.add (h1.mul_const M_Q)
  exact le_of_tendsto_of_tendsto' hJ hexp_lim hT_bound

/-- **Verification Lemma** (`Lemma \ref{veriflemma}`): any `C²([0, 1])` solution `Q` to
`IsHJBSolution` provides a uniform upper bound `V₂(r₀) ≤ Q(r₀)` on the infinite-horizon value
function in the bounded-price regime `a₁ ≤ 1`. -/
theorem verification_lemma {r₀ σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ} {Q : ℝ → ℝ}
    (hr₀ : r₀ ∈ Icc 0 1) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hcᵥ : 0 ≤ cᵥ) (hp₀ : 0 < p₀) (hα : 0 < α)
    (hQ : IsHJBSolution σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ Q) :
    valueFn r₀ (some p₀) γ δ σ a₀ a₁ a₂ cᵥ α C_L ≤ Q r₀ := by
  obtain ⟨Ω₀, mΩ₀, ℱ₀, P₀, W₀, u₀, p₀', r₀', L₀, U₀, hadm₀⟩ :=
    exists_isAdmissibleControl_of_general_params (a₀ := a₀) (a₁ := a₁) (cᵥ := cᵥ) (C_L := C_L)
      (σ := σ) hr₀ hγ ha₂ hp₀ hδ hα
  have hne : (admissibleObjectives r₀ (some p₀) γ δ σ a₀ a₁ a₂ cᵥ α C_L).Nonempty :=
    ⟨_, objectiveValue_mem_admissibleObjectives hadm₀⟩
  exact valueFn_le_of_forall_admissible hne fun _ _ _ _ _ _ _ _ _ _ hadm J hJ ↦
    admissible_objective_le_of_hjb hγ ha₀ ha₁_le ha₂ hcᵥ hα hQ hadm hJ

/-- Any `IsHJBSolution` `Q` certifies `BddAbove` for `admissibleObjectives r₀ (some p₀)`. -/
theorem bddAbove_admissibleObjectives {r₀ σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ} {Q : ℝ → ℝ}
    (hγ : 1 < γ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1) (ha₂ : 0 ≤ a₂)
    (hcᵥ : 0 ≤ cᵥ) (hα : 0 < α)
    (hQ : IsHJBSolution σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ Q) :
    BddAbove (admissibleObjectives r₀ (some p₀) γ δ σ a₀ a₁ a₂ cᵥ α C_L) := by
  refine ⟨Q r₀, ?_⟩
  rintro J ⟨Ω, mΩ, ℱ, P, W, u, p, r, L, U, hadm, hJ⟩
  exact admissible_objective_le_of_hjb hγ ha₀ ha₁_le ha₂ hcᵥ hα hQ hadm hJ

private lemma optFeedback_drift_lip {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α) (hCL : 0 < C_L) :
    let k_star := optShootParam σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀
    let W := shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star
    let u_fb : ℝ → ℝ := fun z ↦ ((1 - z) * W z) ^ (γ / (γ - 1))
    let μ : ℝ → ℝ := fun z ↦ recyclingDrift γ δ (u_fb z) z
    ContinuousOn u_fb (Icc 0 1) ∧ ContinuousOn μ (Icc 0 1) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ z₁ ∈ Icc (0 : ℝ) 1, ∀ z₂ ∈ Icc (0 : ℝ) 1,
        |μ z₁ - μ z₂| ≤ K * |z₁ - z₂| := by
  intro k_star W u_fb μ
  let W' := shootWDeriv σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star
  have hW_cont : ContinuousOn W (Icc 0 1) := continuousOn_shootW hγ ha₁_le ha₂ k_star
  have hW'_cont : ContinuousOn W' (Icc 0 1) := continuousOn_shootWDeriv hγ ha₁_le ha₂ k_star
  have hW_nn : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ W z :=
    shootW_optShootParam_nonneg hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL
  have hW_pos : ∀ z ∈ Ioo (0 : ℝ) 1, 0 < W z := fun z hz ↦
    shootW_optShootParam_pos hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL z ⟨hz.1.le, hz.2⟩
  have hu_cont : ContinuousOn u_fb (Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_id).mul hW_cont).rpow_const fun _ _ ↦
      Or.inr (div_pos (by linarith) (sub_pos.mpr hγ)).le
  let φ : ℝ → ℝ := fun z ↦ (1 - z) ^ (γ / (γ - 1)) * (W z) ^ (1 / (γ - 1))
  have hμ_eq : ∀ z ∈ Icc (0 : ℝ) 1, μ z = γ * φ z - δ * z := by
    intro z hz
    dsimp only [μ, u_fb, φ]
    rw [recyclingDrift_def]
    have hA : 0 ≤ (1 - z) * W z := mul_nonneg (sub_nonneg.mpr hz.2) (hW_nn z hz)
    have hp1 : (((1 - z) * W z) ^ (γ / (γ - 1))) ^ (1 / γ) =
        ((1 - z) * W z) ^ (1 / (γ - 1)) := by
      rw [← Real.rpow_mul hA, show (γ / (γ - 1)) * (1 / γ) = 1 / (γ - 1) by
        field_simp [show γ ≠ 0 by linarith]]
    have hp2 : ((1 - z) * W z) ^ (1 / (γ - 1)) * (1 - z) =
        (1 - z) ^ (γ / (γ - 1)) * (W z) ^ (1 / (γ - 1)) := by
      rw [Real.mul_rpow (sub_nonneg.mpr hz.2) (hW_nn z hz)]
      rcases eq_or_lt_of_le (sub_nonneg.mpr hz.2) with h1z | h1z
      · rw [← h1z, mul_zero, Real.zero_rpow (div_pos (by linarith) (sub_pos.mpr hγ)).ne', zero_mul]
      · have hsum : (1 - z) ^ (1 / (γ - 1)) * (1 - z) = (1 - z) ^ (γ / (γ - 1)) := by
          nth_rw 2 [← Real.rpow_one (1 - z)]
          rw [← Real.rpow_add h1z, show 1 / (γ - 1) + 1 = γ / (γ - 1) by
            field_simp [(sub_pos.mpr hγ).ne']; ring]
        calc
          (1 - z) ^ (1 / (γ - 1)) * (W z) ^ (1 / (γ - 1)) * (1 - z)
              = ((1 - z) ^ (1 / (γ - 1)) * (1 - z)) * (W z) ^ (1 / (γ - 1)) := by ring
          _ = (1 - z) ^ (γ / (γ - 1)) * (W z) ^ (1 / (γ - 1)) := by rw [hsum]
    rw [hp1, mul_assoc, hp2]
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦
      Or.inr (div_pos (by linarith) (sub_pos.mpr hγ)).le).mul
      (hW_cont.rpow_const fun _ _ ↦ Or.inr (div_pos one_pos (sub_pos.mpr hγ)).le)
  have hμ_cont : ContinuousOn μ (Icc 0 1) :=
    ((continuousOn_const.mul hφ_cont).sub (continuousOn_const.mul continuousOn_id)).congr
      fun z hz ↦ hμ_eq z hz
  let φ' : ℝ → ℝ := fun z ↦
    -(γ / (γ - 1)) * (1 - z) ^ (1 / (γ - 1)) * (W z) ^ (1 / (γ - 1)) +
      (1 - z) ^ (γ / (γ - 1)) * ((1 / (γ - 1)) * (W z) ^ (1 / (γ - 1) - 1) * W' z)
  have hφ_deriv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' z) z := by
    intro z hz
    have h1z : 0 < 1 - z := sub_pos.mpr hz.2
    have hWz : 0 < W z := hW_pos z hz
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (γ / (γ - 1)))
        (-(γ / (γ - 1)) * (1 - z) ^ (1 / (γ - 1))) z := by
      have hc : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
      have hp := (Real.hasDerivAt_rpow_const (Or.inl h1z.ne') (p := γ / (γ - 1))).comp z hc
      refine hp.congr_deriv ?_
      rw [show γ / (γ - 1) - 1 = 1 / (γ - 1) by field_simp [(sub_pos.mpr hγ).ne']; ring]; ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ (W x) ^ (1 / (γ - 1)))
        ((1 / (γ - 1)) * (W z) ^ (1 / (γ - 1) - 1) * W' z) z := by
      have hWd := hasDerivAt_shootW (C_L := C_L) (k := k_star)
        hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hz
      exact (Real.hasDerivAt_rpow_const (Or.inl hWz.ne') (p := 1 / (γ - 1))).comp z hWd
    exact (hd1.mul hd2).congr_deriv (by dsimp only [φ'])
  obtain ⟨c, hc_pos, hc_bd⟩ :=
    exists_pos_mul_one_sub_le_shootW_opt hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hW_cont
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hW'_cont
  let M_W : ℝ := max M₀ 0
  let M_W' : ℝ := max M₁ 0
  have hMW_nn : 0 ≤ M_W := le_max_right _ _
  have hMW'_nn : 0 ≤ M_W' := le_max_right _ _
  let B₂ : ℝ := max (M_W ^ (1 / (γ - 1) - 1)) (c ^ (1 / (γ - 1) - 1))
  let B : ℝ := (γ / (γ - 1)) * M_W ^ (1 / (γ - 1)) + (1 / (γ - 1)) * B₂ * M_W'
  have hB_nn : 0 ≤ B := by
    have hB₂_nn : 0 ≤ B₂ := le_trans (Real.rpow_nonneg hc_pos.le _) (le_max_right _ _)
    positivity
  have hφ'_bd : ∀ z ∈ Ioo (0 : ℝ) 1, |φ' z| ≤ B := by
    intro z hz
    have hz_icc := Ioo_subset_Icc_self hz
    have hWz_pos : 0 < W z := hW_pos z hz
    have hWz_le : W z ≤ M_W :=
      (le_abs_self _).trans ((Real.norm_eq_abs (W z) ▸ hM₀ z hz_icc).trans (le_max_left _ _))
    have hW'z_le : |W' z| ≤ M_W' :=
      (Real.norm_eq_abs (W' z) ▸ hM₁ z hz_icc).trans (le_max_left _ _)
    have h1z_nn : 0 ≤ 1 - z := (sub_pos.mpr hz.2).le
    have h1z_le1 : 1 - z ≤ 1 := by linarith [hz.1]
    have ht1 : |-(γ / (γ - 1)) * (1 - z) ^ (1 / (γ - 1)) * (W z) ^ (1 / (γ - 1))| ≤
        (γ / (γ - 1)) * M_W ^ (1 / (γ - 1)) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos (by linarith) (sub_pos.mpr hγ)),
        abs_of_nonneg (Real.rpow_nonneg h1z_nn _), abs_of_nonneg (Real.rpow_nonneg hWz_pos.le _)]
      have h1r : (1 - z) ^ (1 / (γ - 1)) ≤ 1 :=
        Real.rpow_le_one h1z_nn h1z_le1 (div_pos one_pos (sub_pos.mpr hγ)).le
      have hWr : (W z) ^ (1 / (γ - 1)) ≤ M_W ^ (1 / (γ - 1)) :=
        Real.rpow_le_rpow hWz_pos.le hWz_le (div_pos one_pos (sub_pos.mpr hγ)).le
      calc
        (γ / (γ - 1)) * (1 - z) ^ (1 / (γ - 1)) * (W z) ^ (1 / (γ - 1))
            ≤ (γ / (γ - 1)) * 1 * M_W ^ (1 / (γ - 1)) := by gcongr
        _ = (γ / (γ - 1)) * M_W ^ (1 / (γ - 1)) := by rw [mul_one]
    have ht2 : |(1 - z) ^ (γ / (γ - 1)) * ((1 / (γ - 1)) * (W z) ^ (1 / (γ - 1) - 1) * W' z)| ≤
        (1 / (γ - 1)) * B₂ * M_W' := by
      have hcomb : (1 - z) ^ (γ / (γ - 1)) * (W z) ^ (1 / (γ - 1) - 1) ≤ B₂ := by
        rcases le_or_gt 0 (1 / (γ - 1) - 1) with hexp | hexp
        · have h1r : (1 - z) ^ (γ / (γ - 1)) ≤ 1 := Real.rpow_le_one h1z_nn h1z_le1 (by positivity)
          have hWr : (W z) ^ (1 / (γ - 1) - 1) ≤ M_W ^ (1 / (γ - 1) - 1) :=
            Real.rpow_le_rpow hWz_pos.le hWz_le hexp
          calc
            (1 - z) ^ (γ / (γ - 1)) * (W z) ^ (1 / (γ - 1) - 1)
                ≤ 1 * M_W ^ (1 / (γ - 1) - 1) := by gcongr
            _ = M_W ^ (1 / (γ - 1) - 1) := one_mul _
            _ ≤ B₂ := le_max_left _ _
        · have hcW : c * (1 - z) ≤ W z := hc_bd z hz_icc
          have hWr : (W z) ^ (1 / (γ - 1) - 1) ≤ (c * (1 - z)) ^ (1 / (γ - 1) - 1) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos hc_pos (sub_pos.mpr hz.2)) hcW hexp.le
          rw [Real.mul_rpow hc_pos.le h1z_nn] at hWr
          have h1r_sum : (1 - z) ^ (γ / (γ - 1)) * (1 - z) ^ (1 / (γ - 1) - 1) =
              (1 - z) ^ (2 / (γ - 1)) := by
            rw [← Real.rpow_add (sub_pos.mpr hz.2)]
            congr 1; field_simp [(sub_pos.mpr hγ).ne']; ring
          have h1r_le : (1 - z) ^ (2 / (γ - 1)) ≤ 1 :=
            Real.rpow_le_one h1z_nn h1z_le1 (div_pos zero_lt_two (sub_pos.mpr hγ)).le
          calc
            (1 - z) ^ (γ / (γ - 1)) * (W z) ^ (1 / (γ - 1) - 1)
                ≤ (1 - z) ^ (γ / (γ - 1)) *
                    (c ^ (1 / (γ - 1) - 1) * (1 - z) ^ (1 / (γ - 1) - 1)) :=
                  mul_le_mul_of_nonneg_left hWr (Real.rpow_nonneg h1z_nn _)
            _ = c ^ (1 / (γ - 1) - 1) *
                  ((1 - z) ^ (γ / (γ - 1)) * (1 - z) ^ (1 / (γ - 1) - 1)) := by ring
            _ = c ^ (1 / (γ - 1) - 1) * (1 - z) ^ (2 / (γ - 1)) := by rw [h1r_sum]
            _ ≤ c ^ (1 / (γ - 1) - 1) * 1 :=
                  mul_le_mul_of_nonneg_left h1r_le (Real.rpow_nonneg hc_pos.le _)
            _ = c ^ (1 / (γ - 1) - 1) := mul_one _
            _ ≤ B₂ := le_max_right _ _
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg h1z_nn _),
        abs_of_pos (div_pos one_pos (sub_pos.mpr hγ)),
        abs_of_nonneg (Real.rpow_nonneg hWz_pos.le _)]
      calc
        (1 - z) ^ (γ / (γ - 1)) * ((1 / (γ - 1)) * (W z) ^ (1 / (γ - 1) - 1) * |W' z|)
            = (1 / (γ - 1)) * ((1 - z) ^ (γ / (γ - 1)) *
                (W z) ^ (1 / (γ - 1) - 1)) * |W' z| := by
              ring
        _ ≤ (1 / (γ - 1)) * B₂ * M_W' := by gcongr
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  have hφ_lip : ∀ z₁ ∈ Icc (0 : ℝ) 1, ∀ z₂ ∈ Icc (0 : ℝ) 1, |φ z₁ - φ z₂| ≤ B * |z₁ - z₂| := by
    have hordered : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
        |φ b - φ a| ≤ B * (b - a) := by
      intro a ha b hb hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
          (hφ_cont.mono (Icc_subset_Icc ha.1 hb.2))
          (fun s hs ↦ hφ_deriv s ⟨ha.1.trans_lt hs.1, hs.2.trans_le hb.2⟩)
        have hξ_bd := hφ'_bd ξ ⟨ha.1.trans_lt hξ.1, hξ.2.trans_le hb.2⟩
        rw [hslope, abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at hξ_bd
        exact hξ_bd
    intro z₁ hz₁ z₂ hz₂
    rcases le_total z₁ z₂ with h12 | h21
    · rw [abs_sub_comm (φ z₁) (φ z₂), abs_sub_comm z₁ z₂, abs_of_nonneg (sub_nonneg.mpr h12)]
      exact hordered z₁ hz₁ z₂ hz₂ h12
    · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
      exact hordered z₂ hz₂ z₁ hz₁ h21
  refine ⟨hu_cont, hμ_cont, γ * B + δ, by positivity, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  rw [hμ_eq z₁ hz₁, hμ_eq z₂ hz₂, show (γ * φ z₁ - δ * z₁) - (γ * φ z₂ - δ * z₂) =
    γ * (φ z₁ - φ z₂) - δ * (z₁ - z₂) by ring]
  calc
    |γ * (φ z₁ - φ z₂) - δ * (z₁ - z₂)|
        ≤ |γ * (φ z₁ - φ z₂)| + |δ * (z₁ - z₂)| := abs_sub _ _
    _ = γ * |φ z₁ - φ z₂| + δ * |z₁ - z₂| := by
        rw [abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_nonneg hδ]
    _ ≤ γ * (B * |z₁ - z₂|) + δ * |z₁ - z₂| :=
        add_le_add (mul_le_mul_of_nonneg_left (hφ_lip z₁ hz₁ z₂ hz₂) (by linarith)) le_rfl
    _ = (γ * B + δ) * |z₁ - z₂| := by ring

/-- **Optimal Control Theorem** (`Theorem \ref{An optimal control}`): given any `IsHJBSolution` `Q`
in the bounded-price regime `0 < a₁ ≤ 1`, `cᵥ ≤ p₀`, `0 < C_L`, the feedback strategy
`u*(r) = ((1 - r) * Q'(r))^(γ/(γ-1))`, `p*(r) = p₀` produces an admissible controlled reflected
diffusion on canonical Wiener space attaining `Q(r₀) = valueFn r₀ (some p₀)`. -/
theorem optimal_control {r₀ σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ : ℝ} {Q : ℝ → ℝ}
    (hr₀ : r₀ ∈ Icc 0 1) (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₁_le : a₁ ≤ 1) (ha₂ : 0 < a₂)
    (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α) (hCL : 0 < C_L)
    (hQ : IsHJBSolution σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ Q) :
    let u_fb : ℝ → ℝ := fun r ↦ ((1 - r) * derivWithin Q (Icc 0 1) r) ^ (γ / (γ - 1))
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (P : Measure Ω) (W u p r L U : ℝ≥0 → Ω → ℝ),
      IsAdmissibleControl ℱ P W r₀ (some p₀) γ δ σ a₀ a₁ a₂ cᵥ α C_L u p r L U ∧
        (∀ t ω, u t ω = u_fb (r t ω) ∧ p t ω = p₀) ∧
        HasObjectiveValue P a₀ a₁ a₂ cᵥ α C_L u p r L (Q r₀) ∧
        objectiveValue P a₀ a₁ a₂ cᵥ α C_L u p r L =
          valueFn r₀ (some p₀) γ δ σ a₀ a₁ a₂ cᵥ α C_L ∧
        valueFn r₀ (some p₀) γ δ σ a₀ a₁ a₂ cᵥ α C_L = Q r₀ := by
  intro u_fb
  let k_star := optShootParam σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀
  let W_s := shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star
  let u_s : ℝ → ℝ := fun z ↦ ((1 - z) * W_s z) ^ (γ / (γ - 1))
  let p_s : ℝ → ℝ := fun _ ↦ p₀
  let μ : ℝ → ℝ := fun z ↦ recyclingDrift γ δ (u_s z) z
  have hQ_eq := isHJBSolution_eq_shootY hσ hγ hδ ha₀ ha₁ ha₁_le ha₂ hcᵥ hp₀ hα hCL.le hQ
  obtain ⟨hu_cont, hμ_cont, K, hK_nn, hμ_lip⟩ :=
    optFeedback_drift_lip hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL
  have hp₀_pos : 0 < p₀ := hcᵥ.trans_le hp₀
  have hu_nn : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ u_s z := fun z hz ↦
    Real.rpow_nonneg (mul_nonneg (sub_nonneg.mpr hz.2)
      (shootW_optShootParam_nonneg hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL z hz)) _
  obtain ⟨Ω, mΩ, ℱ, P, W, u, p, r, L, U, hadm, hfb_pt⟩ :=
    exists_isAdmissibleControl_of_feedback_drift (r₀ := r₀) (p₀ := p₀) (γ := γ) (δ := δ)
      (σ := σ) (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) (cᵥ := cᵥ) (α := α) (C_L := C_L) (K := K)
      (μ := μ) (u_fb := u_s) (p_fb := p_s) hr₀ hγ ha₂.le hα hK_nn hμ_cont hμ_lip hu_cont
      continuousOn_const hu_nn (fun _ _ ↦ hp₀_pos) (fun _ _ ↦ le_rfl) (fun _ _ ↦ rfl)
  have hfb_Q : ∀ t ω, u t ω = u_fb (r t ω) ∧ p t ω = p₀ := by
    intro t ω
    obtain ⟨hu_eq, hp_eq⟩ := hfb_pt t ω
    have hrm := hadm.2.2.2.2.2.2.2.2.2.2.1 t ω
    refine ⟨?_, hp_eq⟩
    rw [hu_eq]
    dsimp only [u_s, u_fb]
    rw [(hQ_eq (r t ω) hrm).2]
  have hadm' := hadm
  obtain ⟨hF, hB, _, _, hr_sa, hL_sa, hU_sa, _, _, _, hr_mem, hr0, hcont_all,
    hsde_r0, hcompl, _, hprof_int, hpen_int, _⟩ := hadm'
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hQ_cd, hQ0, hQ1, hQ_lub⟩ := isHJBSolution_iff.mp hQ
  obtain ⟨hQ_cont, _, _⟩ := continuousOn_Q_derivs hQ_cd
  have hL_mono (ω : Ω) := (hcont_all ω).2.2.2.1
  have hU_mono (ω : Ω) := (hcont_all ω).2.2.2.2.1
  have hL0 (ω : Ω) := (hcont_all ω).2.2.2.2.2.1
  have hU0 (ω : Ω) := (hcont_all ω).2.2.2.2.2.2
  have hsde (ω : Ω) (t : ℝ≥0) :
      IntervalIntegrable (fun s : ℝ ↦ recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω))
        volume 0 (t : ℝ) ∧
      r t ω = r 0 ω + (∫ s in (0 : ℝ)..(t : ℝ),
        recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω)) +
        σ * (W t ω - W 0 ω) + L t ω - U t ω :=
    ⟨(hsde_r0 ω t).1, by rw [hr0 ω]; exact (hsde_r0 ω t).2⟩
  have hgen_pt : ∀ (z : ℝ), z ∈ Icc (0 : ℝ) 1 →
      (1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) z +
        derivWithin Q (Icc 0 1) z * recyclingDrift γ δ (u_fb z) z - α * Q z =
      -profitFn a₀ a₁ a₂ cᵥ p₀ (u_fb z) z := by
    intro z hz
    have hq1_nn : 0 ≤ derivWithin Q (Icc 0 1) z := by
      rw [(hQ_eq z hz).2]
      exact shootW_optShootParam_nonneg hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL z hz
    have hham := isLUB_hjb_hamiltonian (σ := σ) (δ := δ) (a₂ := a₂)
      (q₂ := derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) z)
      hγ ha₀ ha₁ ha₁_le hcᵥ hp₀ hz hq1_nn
    have hval_eq := (hQ_lub z hz).unique hham.2.2.2
    linarith [hham.2.2.1]
  have hfinite_eq (T : ℝ≥0) :
      (∫ ω, (finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r T ω -
        finiteHorizonPenalty C_L α L T ω) ∂P) =
      Q r₀ - ∫ ω, Real.exp (-α * (T : ℝ)) * Q (r T ω) ∂P := by
    obtain ⟨H₀, hH_int, hH_bd⟩ :=
      bound_integral_abs_recyclingDrift hγ ha₀ ha₁_le ha₂.le hcᵥ.le hα.le hadm T
    have hito := ito_reflected_expectation
      (b := fun t ω ↦ recyclingDrift γ δ (u t ω) (r t ω)) (σ := σ)
      hF hB hr_sa hL_sa hU_sa hr_mem (fun ω ↦ ⟨(hcont_all ω).1, (hcont_all ω).2.1,
        (hcont_all ω).2.2.1⟩) hL_mono hU_mono hL0 hU0 hsde hcompl T hH_int (.of_forall hH_bd)
      hQ_cd α
    have hgen_eq : (∫ ω, (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (-α * s) *
          ((1 / 2) * σ ^ 2 * derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) (r s.toNNReal ω) +
            derivWithin Q (Icc 0 1) (r s.toNNReal ω) *
              recyclingDrift γ δ (u s.toNNReal ω) (r s.toNNReal ω) -
            α * Q (r s.toNNReal ω))) ∂P) =
        -∫ ω, finiteHorizonProfit a₀ a₁ a₂ cᵥ α u p r T ω ∂P := by
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [finiteHorizonProfit_def, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hu_s := (hfb_Q s.toNNReal ω).1
      have hp_s := (hfb_Q s.toNNReal ω).2
      have hrm := hr_mem s.toNNReal ω
      rw [hu_s, hp_s, ← mul_neg, ← hgen_pt (r s.toNNReal ω) hrm]
    have hr0_int : ∫ ω, Q (r 0 ω) ∂P = Q r₀ := by
      have heq : (fun ω ↦ Q (r 0 ω)) = fun _ ↦ Q r₀ := funext fun ω ↦ by rw [hr0 ω]
      rw [heq, integral_const, smul_eq_mul, Measure.real, measure_univ,
        ENNReal.toReal_one, one_mul]
    have hpen_eq :
        C_L * ∫ ω, stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) L T ω ∂P =
        ∫ ω, finiteHorizonPenalty C_L α L T ω ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ω ↦ (finiteHorizonPenalty_def C_L α L T ω).symm)
    rw [hQ0, hQ1, zero_mul, sub_zero, hr0_int, hgen_eq, hpen_eq] at hito
    rw [integral_sub (hprof_int T) (hpen_int T)]
    linarith
  have hObj : HasObjectiveValue P a₀ a₁ a₂ cᵥ α C_L u p r L (Q r₀) := by
    rw [hasObjectiveValue_iff]
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ_cont
    let M_Q : ℝ := max M₀ 0
    have hQ_bd : ∀ x ∈ Icc (0 : ℝ) 1, |Q x| ≤ M_Q := fun x hx ↦
      (Real.norm_eq_abs (Q x) ▸ hM₀ x hx).trans (le_max_left _ _)
    have htail :
        Tendsto (fun T : ℝ≥0 ↦ ∫ ω, Real.exp (-α * (T : ℝ)) * Q (r T ω) ∂P) atTop (𝓝 0) := by
      have hdist : ∀ T : ℝ≥0,
          |∫ ω, Real.exp (-α * (T : ℝ)) * Q (r T ω) ∂P| ≤ Real.exp (-α * (T : ℝ)) * M_Q := by
        intro T
        obtain ⟨M_Q', _, _, hT_int, _⟩ :=
          integrable_exp_Q_bound (P := P) hr_sa hr_mem hQ_cont α T
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (integral_mono hT_int.norm (integrable_const (Real.exp (-α * (T : ℝ)) * M_Q))
          fun ω ↦ ?_).trans ?_
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (hQ_bd (r T ω) (hr_mem T ω)) (Real.exp_pos _).le
        · rw [integral_const, smul_eq_mul, Measure.real, measure_univ,
            ENNReal.toReal_one, one_mul]
      have hexp : Tendsto (fun T : ℝ≥0 ↦ Real.exp (-α * (T : ℝ)) * M_Q) atTop (𝓝 0) := by
        have h1 : Tendsto (fun T : ℝ≥0 ↦ Real.exp (-α * (T : ℝ))) atTop (𝓝 0) :=
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp
            ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop hα)).congr fun T ↦ by simp
        simpa using h1.mul_const M_Q
      exact squeeze_zero_norm (fun T ↦ by simpa [Real.norm_eq_abs] using hdist T) hexp
    have hlim : Tendsto (fun T : ℝ≥0 ↦ Q r₀ - ∫ ω, Real.exp (-α * (T : ℝ)) * Q (r T ω) ∂P)
        atTop (𝓝 (Q r₀)) := by
      simpa using (tendsto_const_nhds (x := Q r₀)).sub htail
    exact hlim.congr fun T ↦ (hfinite_eq T).symm
  have hbdd : BddAbove (admissibleObjectives r₀ (some p₀) γ δ σ a₀ a₁ a₂ cᵥ α C_L) :=
    bddAbove_admissibleObjectives hγ ha₀ ha₁_le ha₂.le hcᵥ.le hα hQ
  have hV_le : valueFn r₀ (some p₀) γ δ σ a₀ a₁ a₂ cᵥ α C_L ≤ Q r₀ :=
    verification_lemma hr₀ hγ hδ ha₀ ha₁_le ha₂.le hcᵥ.le hp₀_pos hα hQ
  have hobj_eq : objectiveValue P a₀ a₁ a₂ cᵥ α C_L u p r L = Q r₀ := objectiveValue_eq hObj
  have hle_V : Q r₀ ≤ valueFn r₀ (some p₀) γ δ σ a₀ a₁ a₂ cᵥ α C_L := by
    rw [← hobj_eq]
    exact le_valueFn_of_isAdmissibleControl hadm hbdd
  have hval_eq : valueFn r₀ (some p₀) γ δ σ a₀ a₁ a₂ cᵥ α C_L = Q r₀ := le_antisymm hV_le hle_V
  exact ⟨Ω, mΩ, ℱ, P, W, u, p, r, L, U, hadm, hfb_Q, hObj, hobj_eq.trans hval_eq.symm, hval_eq⟩

end Verification

end Papers.arxiv_2604_01402
