module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luxuan Li, Chunfeng Cui, Xiao Wang, "MoSSP:
   A Momentum-Based Single-Loop Stochastic Penalty Method for Nonconvex Constrained
   DC-Regularized Optimization", arXiv:2605.29635 (v1), https://arxiv.org/abs/2605.29635.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29635.StormComplexity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Lemma C.12, STORM Schedules, and Repaired Eq. (61) (`arXiv:2605.29635v1`)

Formalizes Lemma C.12 (Eqs. (59)–(60)), the **MoSSP-R** parameter schedules, the repaired
convergence rate Eq. (61), and a counterexample to the literal uncentered Eq. (61) when
`F* < -1` from Appendix C.5 of Luxuan Li, Chunfeng Cui, and Xiao Wang, *"MoSSP: A
Momentum-Based Single-Loop Stochastic Penalty Method for Nonconvex Constrained DC-Regularized
Optimization"* (`arXiv:2605.29635v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_29635.ae_mosspRResidual_inKKTInclusionAt`,
  `Papers.arxiv_2605_29635.storm_criticality_measure_const_le`,
  `Papers.arxiv_2605_29635.storm_infeasible_stationarity_const_le`,
  `Papers.arxiv_2605_29635.storm_feasibility_const_le`: Lemma C.12 constant-parameter bounds.
- `Papers.arxiv_2605_29635.stormRho`, `Papers.arxiv_2605_29635.stormMu`,
  `Papers.arxiv_2605_29635.stormAlpha`,
  `Papers.arxiv_2605_29635.hasMonotoneStepBounds_stormSchedule`,
  `Papers.arxiv_2605_29635.hasStormCoupling_stormSchedule`,
  `Papers.arxiv_2605_29635.exists_admissible_stormConstants`: STORM schedules and admissibility.
- `Papers.arxiv_2605_29635.storm_rate_estimate_repaired`,
  `Papers.arxiv_2605_29635.exists_storm_eq61_negative_F_star_counterexample`: repaired Eq. (61)
  and counterexample for negative `F*`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_29635

open Filter MeasureTheory ProbabilityTheory Set Topology VariationalAnalysis
open scoped RealInnerProductSpace NNReal ENNReal Gradient Pointwise

/-! ### 1. Lemma C.12: Constant-Parameter Expectation Bounds for MoSSP-R -/

section LemmaC12

variable {n m b₀ : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {ν : Measure Ξ} {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
  {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal}
  {g : PrimalSpace n → ℝ} {L_f L_c C G σ : ℝ}

omit [MeasurableSpace Ξ] in
/-- Almost-everywhere KKT inclusion for `mosspRResidual` at every step `k`. -/
theorem ae_mosspRResidual_inKKTInclusionAt
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    {ρ μ α : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) (β : ℝ) (w₀ : JointSpace n)
    (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    ∀ᵐ ω ∂P, InKKTInclusionAt f c h g
      (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω).fst
      (proxOp (μ k) (realToEReal g) (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).snd)
      (mosspRResidual f tf c h g ρ μ α β w₀ ξ₀ ξ k ω)
      (ρ k • c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω).fst) :=
  Filter.Eventually.of_forall (mosspRResidual_inKKTInclusionAt hAss.proper_h hAss.lsc_h
    hAss.convex_h hAss.convex_g hAss.diff_f hAss.diff_c hμ β w₀ ξ₀ ξ k)

private lemma integrable_mosspR_unfolded [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    {ρ₀ β : ℝ} {ρ μ α : ℕ → ℝ} (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β)
    (w₀ : JointSpace n) (hw₀ : h w₀.fst ≠ ⊤) (k : ℕ) :
    Integrable (fun ω ↦ ‖stormPenaltyEst tf c h g ρ μ α β w₀ ξ₀ ξ k ω -
      ∇ (quadPenalty f c (ρ k)) (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst‖ ^ 2) P ∧
    Integrable (fun ω ↦ ‖mosspUnifiedResidual f c g (ρ k) (μ k)
      (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).snd
      (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (k + 1) ω).fst
      (stormPenaltyEst tf c h g ρ μ α β w₀ ξ₀ ξ k ω)‖ ^ 2) P :=
  have hInt := integrable_mosspR_step_quantities (P := P) (α := α) hAss hOracle hIID hb w₀ hw₀
  ⟨(hInt.2.2.1 k).congr (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [mosspRError_def]),
   (hInt.2.2.2.1 k).congr
     (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [mosspRResidual_def])⟩

/-- Convert an expected adjoint-feasibility bound on the randomized **MoSSP-R** iterate into a
constraint-violation bound under uniform `δ > 0` nonsingularity `IsNonsingularAlongIterates`. -/
theorem randomizedOutput_c_sq_le_of_adjoint [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    {ρ₀ β δ B_adj : ℝ} {ρ μ α : ℕ → ℝ} (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β)
    (w₀ : JointSpace n) (hw₀ : h w₀.fst ≠ ⊤) {K : ℕ} (hK : 0 < K)
    (hns : IsNonsingularAlongIterates P c
      (fun k ω ↦ (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst) δ)
    (hadj : ∫ p, ‖constraintAdjoint c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst
      (c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst)‖ ^ 2
      ∂(randomizedOutputMeasure P K) ≤ B_adj) :
    ∫ p, ‖c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst‖ ^ 2
        ∂(randomizedOutputMeasure P K) ≤ B_adj / δ ^ 2 := by
  obtain ⟨hδ_pos, hns_ae⟩ := (isNonsingularAlongIterates_def P c _ δ).mp hns
  have hInt := integrable_mosspR_step_quantities (P := P) (α := α) hAss hOracle hIID hb w₀ hw₀
  have hcsq_le : δ ^ 2 * ∫ p, ‖c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst‖ ^ 2
      ∂(randomizedOutputMeasure P K) ≤
      ∫ p, ‖constraintAdjoint c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst
        (c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst)‖ ^ 2
        ∂(randomizedOutputMeasure P K) := by
    rw [integral_randomizedOutputMeasure hK (fun k _ ↦ hInt.2.2.2.2.2.1 k),
      integral_randomizedOutputMeasure hK (fun k _ ↦ hInt.2.2.2.2.2.2 k), mul_left_comm,
      Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
    rw [← integral_const_mul]
    refine integral_mono_ae ((hInt.2.2.2.2.2.1 k).const_mul _) (hInt.2.2.2.2.2.2 k) ?_
    filter_upwards [hns_ae (k + 1)] with ω hω
    simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hδ_pos.le (norm_nonneg _)) hω 2
  have hδ_ne : δ ≠ 0 := hδ_pos.ne'
  exact ((mul_le_mul_of_nonneg_left (hcsq_le.trans hadj)
    (inv_nonneg.mpr (sq_nonneg δ))).trans_eq' (by field_simp)).trans_eq (by ring)

/-- **Lemma C.12, Eq. (59)**: constant-parameter bound on the criticality residuals for
**MoSSP-R** under `HasMonotoneStepBounds` and `HasStormCoupling`. -/
theorem storm_criticality_measure_const_le [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    (hMSS : IsMeanSquaredSmoothOracle ν tf L_f)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    {ρ₀ β ρConst μConst αConst : ℝ} {ρ μ α : ℕ → ℝ}
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β) (hs : HasStormCoupling μ α L_f)
    (hρ_const : ∀ k, ρ k = ρConst) (hμ_const : ∀ k, μ k = μConst)
    (hα_const : ∀ k, α k = αConst) (w₀ : JointSpace n) (hw₀ : h w₀.fst ≠ ⊤)
    {K : ℕ} (hK : 0 < K) :
    let M₀ : ℝ := 1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μConst / β) ^ 2
    max (∫ p, ‖mosspRResidual f tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1‖ ^ 2
          ∂(randomizedOutputMeasure P K))
        (∫ p, ‖(mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst -
          proxOp μConst (realToEReal g)
            (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1).snd‖ ^ 2
          ∂(randomizedOutputMeasure P K)) ≤
      ((96 + 768 * M₀) * μConst * L_f ^ 2 / αConst + 24 * M₀ / μConst) / K *
          (potentialVal f c h g ρConst μConst w₀ - potentialLowerBound f h g G μConst) +
        (48 * M₀ + 6) * (∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ 0 ω‖ ^ 2 ∂P) /
          (αConst * K) +
        (96 * M₀ + 12) * αConst * σ ^ 2 := by
  intro M₀
  have hμ_pos : 0 < μConst := hμ_const 0 ▸ hb.pos_mu 0
  have hα_pos : 0 < αConst := hα_const 0 ▸ hs.pos_alpha 0
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hInt := integrable_mosspR_step_quantities (P := P) (α := α) hAss hOracle hIID hb w₀ hw₀
  have hmax := max_expected_norm_residual_sq_le_const_mu hAss hb hμ_const hK
    (wSeq := mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ) (GSeq := stormPenaltyEst tf c h g ρ μ α β w₀ ξ₀ ξ)
    (fun ω ↦ by rw [mosspRIter_zero]; exact hw₀)
    (fun k _ ω ↦ mosspRIter_succ tf c h g ρ μ α β w₀ ξ₀ ξ k ω) (fun k _ ↦ hInt.1 k)
    (fun k _ ↦ (integrable_mosspR_unfolded hAss hOracle hIID hb w₀ hw₀ k).1)
    (fun k _ ↦ (integrable_mosspR_unfolded hAss hOracle hIID hb w₀ hw₀ k).2)
    (fun k _ ↦ hInt.2.2.2.2.1 k)
  have hρ_sum : ∑ k ∈ Finset.range K, (ρ (k + 1) - ρ k) / 2 * C ^ 2 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hρ_const (k + 1), hρ_const k, sub_self, zero_div, zero_mul]
  have hpot0 : ∫ ω, potentialVal f c h g (ρ 0) μConst
      (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ 0 ω) ∂P = potentialVal f c h g ρConst μConst w₀ := by
    simp [mosspRIter_zero, hρ_const 0]
  simp_rw [← mosspRError_def] at hmax
  rw [hρ_sum, mul_zero, add_zero, hpot0,
    show (fun p : Ω × Fin K ↦ ‖mosspUnifiedResidual f c g (ρ p.2.val) (μ p.2.val)
        (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1).snd
        (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst
        (stormPenaltyEst tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1)‖ ^ 2) =
      fun p ↦ ‖mosspRResidual f tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1‖ ^ 2 from
        funext fun p ↦ by rw [mosspRResidual_def],
    show (fun p : Ω × Fin K ↦ ‖(mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst -
        proxOp (μ p.2.val) (realToEReal g)
          (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1).snd‖ ^ 2) =
      fun p ↦ ‖(mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst -
        proxOp μConst (realToEReal g) (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1).snd‖ ^ 2
      from funext fun p ↦ by rw [hμ_const p.2.val]] at hmax
  have hmul := mul_le_mul_of_nonneg_left (avg_expected_norm_mosspRError_sq_le_const (P := P)
    hAss hOracle hMSS hIID hb hs hρ_const hμ_const hα_const hK w₀ hw₀)
    (by dsimp [M₀]; positivity : 0 ≤ 24 * M₀ + 3)
  let A := potentialVal f c h g ρConst μConst w₀ - potentialLowerBound f h g G μConst
  let B := ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ 0 ω‖ ^ 2 ∂P
  have hrhs : 24 * M₀ / (μConst * K) * A + (24 * M₀ + 3) * (32 * μConst * L_f ^ 2 * A /
      (αConst * K) + 2 * B / (αConst * K) + 4 * αConst * σ ^ 2) =
      ((96 + 768 * M₀) * μConst * L_f ^ 2 / αConst + 24 * M₀ / μConst) / K * A +
        (48 * M₀ + 6) * B / (αConst * K) + (96 * M₀ + 12) * αConst * σ ^ 2 := by
    field_simp; ring
  have havg_eq : (24 * M₀ + 3) / K * ∑ k ∈ Finset.range K,
      ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P =
      (24 * M₀ + 3) * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P) := by ring
  dsimp only [M₀] at hmax hmul hrhs havg_eq ⊢; linarith

/-- **Lemma C.12, Eq. (60)**: constant-parameter bound on the infeasible stationarity residual
`𝔼[‖∇c(x^{R+1}) c(x^{R+1})‖²]` for **MoSSP-R**. -/
theorem storm_infeasible_stationarity_const_le [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    (hMSS : IsMeanSquaredSmoothOracle ν tf L_f)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    {ρ₀ β ρConst μConst αConst : ℝ} {ρ μ α : ℕ → ℝ}
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β) (hs : HasStormCoupling μ α L_f)
    (hρ_const : ∀ k, ρ k = ρConst) (hμ_const : ∀ k, μ k = μConst)
    (hα_const : ∀ k, α k = αConst) (w₀ : JointSpace n) (hw₀ : h w₀.fst ≠ ⊤)
    {K : ℕ} (hK : 0 < K) :
    ∫ p, ‖constraintAdjoint c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst
        (c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst)‖ ^ 2
        ∂(randomizedOutputMeasure P K) ≤
      2 / (ρConst ^ 2 * K) *
          ((144 + 768 * β⁻¹ ^ 2) * μConst * L_f ^ 2 / αConst +
            24 * (1 / 16 + β⁻¹ ^ 2) / μConst) *
          (potentialVal f c h g ρConst μConst w₀ - potentialLowerBound f h g G μConst) +
        (12 + 96 * (1 / 16 + β⁻¹ ^ 2)) *
          (∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ 0 ω‖ ^ 2 ∂P) /
          (αConst * ρConst ^ 2 * K) +
        (24 + 192 * (1 / 16 + β⁻¹ ^ 2)) * αConst * σ ^ 2 / ρConst ^ 2 +
        18 * G ^ 2 / ρConst ^ 2 := by
  have hρ_pos : 0 < ρConst := hρ_const 0 ▸ (hb.pos_rho0.trans_le (hb.rho0_le 0))
  have hμ_pos : 0 < μConst := hμ_const 0 ▸ hb.pos_mu 0
  have hα_pos : 0 < αConst := hα_const 0 ▸ hs.pos_alpha 0
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hInt := integrable_mosspR_step_quantities (P := P) (α := α) hAss hOracle hIID hb w₀ hw₀
  have hadj := expected_norm_constraintAdjoint_self_sq_le_const_mu hAss hb hμ_const hK
    (wSeq := mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ) (GSeq := stormPenaltyEst tf c h g ρ μ α β w₀ ξ₀ ξ)
    (fun ω ↦ by rw [mosspRIter_zero]; exact hw₀)
    (fun k _ ω ↦ mosspRIter_succ tf c h g ρ μ α β w₀ ξ₀ ξ k ω) (fun k _ ↦ hInt.1 k)
    (fun k _ ↦ (integrable_mosspR_unfolded hAss hOracle hIID hb w₀ hw₀ k).1)
    (fun k _ ↦ (integrable_mosspR_unfolded hAss hOracle hIID hb w₀ hw₀ k).2)
    (fun k _ ↦ hInt.2.2.2.2.2.2 k)
  have hρ_sum : ∑ k ∈ Finset.range K, (ρ (k + 1) - ρ k) / 2 * C ^ 2 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hρ_const (k + 1), hρ_const k, sub_self, zero_div, zero_mul]
  have hpot0 : ∫ ω, potentialVal f c h g (ρ 0) μConst
      (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ 0 ω) ∂P = potentialVal f c h g ρConst μConst w₀ := by
    simp [mosspRIter_zero, hρ_const 0]
  let M₁ : ℝ := 1 / 16 + β⁻¹ ^ 2
  simp_rw [← mosspRError_def] at hadj
  rw [show minPenalty ρ K = ρConst from by
      rw [show ρ = fun _ ↦ ρConst from funext hρ_const, minPenalty_const ρConst hK],
    hρ_sum, add_zero, hpot0] at hadj
  have hmul := mul_le_mul_of_nonneg_left (avg_expected_norm_mosspRError_sq_le_const (P := P)
    hAss hOracle hMSS hIID hb hs hρ_const hμ_const hα_const hK w₀ hw₀)
    (by dsimp [M₁]; positivity : 0 ≤ (6 + 48 * M₁) / ρConst ^ 2)
  let A := potentialVal f c h g ρConst μConst w₀ - potentialLowerBound f h g G μConst
  let B := ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ 0 ω‖ ^ 2 ∂P
  have havg_eq : (6 + 48 * M₁) / (ρConst ^ 2 * K) * ∑ k ∈ Finset.range K,
      ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P =
      (6 + 48 * M₁) / ρConst ^ 2 * ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ k ω‖ ^ 2 ∂P) := by ring
  have hrhs : 48 * M₁ / (ρConst ^ 2 * μConst * K) * A + 18 * G ^ 2 / ρConst ^ 2 +
      (6 + 48 * M₁) / ρConst ^ 2 * (32 * μConst * L_f ^ 2 * A / (αConst * K) +
        2 * B / (αConst * K) + 4 * αConst * σ ^ 2) =
      2 / (ρConst ^ 2 * K) * ((144 + 768 * β⁻¹ ^ 2) * μConst * L_f ^ 2 / αConst +
        24 * M₁ / μConst) * A + (12 + 96 * M₁) * B / (αConst * ρConst ^ 2 * K) +
        (24 + 192 * M₁) * αConst * σ ^ 2 / ρConst ^ 2 + 18 * G ^ 2 / ρConst ^ 2 := by
    dsimp [M₁]; field_simp; ring
  dsimp only [M₁] at hadj hmul havg_eq hrhs ⊢; linarith

/-- **Lemma C.12** (feasibility bound under `IsNonsingularAlongIterates`): constant-parameter
expected squared constraint violation `𝔼[‖c(x^{R+1})‖²]` for **MoSSP-R**. -/
theorem storm_feasibility_const_le [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    (hMSS : IsMeanSquaredSmoothOracle ν tf L_f)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    {ρ₀ β δ ρConst μConst αConst : ℝ} {ρ μ α : ℕ → ℝ}
    (hb : HasMonotoneStepBounds ρ μ ρ₀ L_f G C L_c β) (hs : HasStormCoupling μ α L_f)
    (hρ_const : ∀ k, ρ k = ρConst) (hμ_const : ∀ k, μ k = μConst)
    (hα_const : ∀ k, α k = αConst) (w₀ : JointSpace n) (hw₀ : h w₀.fst ≠ ⊤)
    {K : ℕ} (hK : 0 < K)
    (hns : IsNonsingularAlongIterates P c
      (fun k ω ↦ (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ k ω).fst) δ) :
    ∫ p, ‖c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst‖ ^ 2
        ∂(randomizedOutputMeasure P K) ≤
      (2 / (ρConst ^ 2 * K) *
          ((144 + 768 * β⁻¹ ^ 2) * μConst * L_f ^ 2 / αConst +
            24 * (1 / 16 + β⁻¹ ^ 2) / μConst) *
          (potentialVal f c h g ρConst μConst w₀ - potentialLowerBound f h g G μConst) +
        (12 + 96 * (1 / 16 + β⁻¹ ^ 2)) *
          (∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ 0 ω‖ ^ 2 ∂P) /
          (αConst * ρConst ^ 2 * K) +
        (24 + 192 * (1 / 16 + β⁻¹ ^ 2)) * αConst * σ ^ 2 / ρConst ^ 2 +
        18 * G ^ 2 / ρConst ^ 2) / δ ^ 2 :=
  randomizedOutput_c_sq_le_of_adjoint hAss hOracle hIID hb w₀ hw₀ hK hns
    (storm_infeasible_stationarity_const_le hAss hOracle hMSS hIID hb hs hρ_const hμ_const
      hα_const w₀ hw₀ hK)

end LemmaC12

/-! ### 2. STORM Schedules, Admissibility & Repaired Eq. (61) -/

section SchedulesAndEq61

/-- Constant-in-`k` penalty parameter `ρ = ρ₀ K^l` for **MoSSP-R** (`complexity_analysis.tex:891`).
-/
def stormRho (ρ₀ l : ℝ) (K : ℕ) : ℝ := ρ₀ * (K : ℝ) ^ l

lemma stormRho_def (ρ₀ l : ℝ) (K : ℕ) : stormRho ρ₀ l K = ρ₀ * (K : ℝ) ^ l := by rfl

/-- Constant-in-`k` smoothing parameter `μ = μ₀ / (K^l max{L_f, L̃})` for **MoSSP-R**
(`complexity_analysis.tex:892`). -/
def stormMu (ρ₀ L_f G C L_c μ₀ l : ℝ) (K : ℕ) : ℝ :=
  μ₀ / ((K : ℝ) ^ l * max L_f (tildeL ρ₀ L_f G C L_c))

lemma stormMu_def (ρ₀ L_f G C L_c μ₀ l : ℝ) (K : ℕ) :
    stormMu ρ₀ L_f G C L_c μ₀ l K = μ₀ / ((K : ℝ) ^ l * max L_f (tildeL ρ₀ L_f G C L_c)) := by
  rfl

/-- Constant-in-`k` recursive-momentum weight `α = 16 α₀ μ₀² / K^τ` for **MoSSP-R**
(`complexity_analysis.tex:893`). -/
def stormAlpha (α₀ μ₀ τ : ℝ) (K : ℕ) : ℝ := 16 * α₀ * μ₀ ^ 2 / (K : ℝ) ^ τ

lemma stormAlpha_def (α₀ μ₀ τ : ℝ) (K : ℕ) :
    stormAlpha α₀ μ₀ τ K = 16 * α₀ * μ₀ ^ 2 / (K : ℝ) ^ τ := by rfl

private lemma tildeL_pos_of_ass {ρ₀ L_f G C L_c : ℝ} {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) (hρ₀ : 0 < ρ₀) :
    0 < tildeL ρ₀ L_f G C L_c := by
  rw [tildeL_def]
  linarith [mul_nonneg (inv_nonneg.mpr hρ₀.le) hAss.nonneg_Lf, sq_pos_of_pos hAss.pos_G,
    mul_nonneg hAss.pos_C.le hAss.nonneg_Lc]

/-- Positivity of `max L_f (tildeL ρ₀ L_f G C L_c)` under `HasBoundedSmoothComponents` and
`ρ₀ > 0`. -/
lemma lbar_pos_of_ass {ρ₀ L_f G C L_c : ℝ} {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) (hρ₀ : 0 < ρ₀) :
    0 < max L_f (tildeL ρ₀ L_f G C L_c) :=
  lt_of_lt_of_le (tildeL_pos_of_ass hAss hρ₀) (le_max_right _ _)

/-- The STORM parameter schedule (`stormRho`, `stormMu`, `β`) satisfies `HasMonotoneStepBounds`.
-/
theorem hasMonotoneStepBounds_stormSchedule {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G ρ₀ μ₀ β l : ℝ} {K : ℕ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hK : 0 < K) (hl_nn : 0 ≤ l) (hρ₀ : 0 < ρ₀) (hμ₀_pos : 0 < μ₀)
    (hμ₀_ρ₀ : 4 * ρ₀ * μ₀ ≤ 1) (hβ_pos : 0 < β) (hβ_le : β ≤ 1) :
    HasMonotoneStepBounds (fun _ ↦ stormRho ρ₀ l K)
      (fun _ ↦ stormMu ρ₀ L_f G C L_c μ₀ l K) ρ₀ L_f G C L_c β := by
  have hKl_ge : 1 ≤ (K : ℝ) ^ l := Real.one_le_rpow (Nat.one_le_cast.mpr hK) hl_nn
  have hKl_pos : 0 < (K : ℝ) ^ l := lt_of_lt_of_le zero_lt_one hKl_ge
  have hLbar_pos := lbar_pos_of_ass hAss hρ₀
  have htl_pos := tildeL_pos_of_ass hAss hρ₀
  refine
    { pos_rho0 := hρ₀
      rho0_le := fun _ ↦ by rw [stormRho_def]; exact le_mul_of_one_le_right hρ₀.le hKl_ge
      mono_rho := fun _ ↦ le_rfl
      pos_mu := fun _ ↦ by rw [stormMu_def]; positivity
      anti_mu := fun _ ↦ le_rfl
      mu_mul_smooth_le := fun _ ↦ ?_
      pos_beta := hβ_pos, beta_le_one := hβ_le }
  rw [stormMu_def, penaltySmoothConst_def, stormRho_def]
  set Lbar := max L_f (tildeL ρ₀ L_f G C L_c)
  have hLbar_ne : Lbar ≠ 0 := hLbar_pos.ne'
  have hKl_ne : (K : ℝ) ^ l ≠ 0 := hKl_pos.ne'
  rw [show μ₀ / ((K : ℝ) ^ l * Lbar) * (ρ₀ * (K : ℝ) ^ l * tildeL ρ₀ L_f G C L_c) =
      (ρ₀ * μ₀) * (tildeL ρ₀ L_f G C L_c / Lbar) by field_simp]
  exact (mul_le_mul (show ρ₀ * μ₀ ≤ 1 / 4 by linarith)
    ((div_le_one hLbar_pos).mpr (le_max_right _ _))
    (div_nonneg htl_pos.le hLbar_pos.le) (by norm_num)).trans_eq (mul_one _)

/-- The STORM parameter schedule (`stormMu`, `stormAlpha`) satisfies `HasStormCoupling`. -/
theorem hasStormCoupling_stormSchedule {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G ρ₀ μ₀ α₀ l τ : ℝ} {K : ℕ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hK : 0 < K) (hτ_nn : 0 ≤ τ) (hτ_le : τ ≤ 2 * l) (hρ₀ : 0 < ρ₀)
    (hμ₀_pos : 0 < μ₀) (hα₀_pos : 0 < α₀)
    (hα₀_lb : 2 * L_f ^ 2 / (max L_f (tildeL ρ₀ L_f G C L_c)) ^ 2 ≤ α₀)
    (hα₀_ub : 16 * α₀ * μ₀ ^ 2 ≤ 1) :
    HasStormCoupling (fun _ ↦ stormMu ρ₀ L_f G C L_c μ₀ l K)
      (fun _ ↦ stormAlpha α₀ μ₀ τ K) L_f := by
  have hK_ge : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKt_ge : 1 ≤ (K : ℝ) ^ τ := Real.one_le_rpow hK_ge hτ_nn
  have hKt_pos : 0 < (K : ℝ) ^ τ := lt_of_lt_of_le zero_lt_one hKt_ge
  have hKl_pos : 0 < (K : ℝ) ^ l := Real.rpow_pos_of_pos hK_pos l
  have hLbar_pos := lbar_pos_of_ass hAss hρ₀
  refine
    { pos_alpha := fun _ ↦ by rw [stormAlpha_def]; positivity
      alpha_le_one := fun _ ↦ by rw [stormAlpha_def, div_le_one hKt_pos]; exact hα₀_ub.trans hKt_ge
      sq_mu_le_alpha := fun _ ↦ ?_ }
  rw [stormMu_def, stormAlpha_def]
  set Lbar := max L_f (tildeL ρ₀ L_f G C L_c)
  have hK2l_eq : ((K : ℝ) ^ l) ^ 2 = (K : ℝ) ^ (2 * l) := by
    rw [sq, ← Real.rpow_add hK_pos, two_mul]
  have h32 : 32 * μ₀ ^ 2 * L_f ^ 2 / Lbar ^ 2 ≤ 16 * α₀ * μ₀ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hα₀_lb (by positivity : 0 ≤ 16 * μ₀ ^ 2)
    linarith [show 16 * μ₀ ^ 2 * (2 * L_f ^ 2 / Lbar ^ 2) =
      32 * μ₀ ^ 2 * L_f ^ 2 / Lbar ^ 2 by ring]
  have hdiv : 32 * μ₀ ^ 2 * L_f ^ 2 / Lbar ^ 2 / (K : ℝ) ^ (2 * l) ≤
      16 * α₀ * μ₀ ^ 2 / (K : ℝ) ^ τ :=
    div_le_div₀ (by positivity) h32 hKt_pos (Real.rpow_le_rpow_of_exponent_le hK_ge hτ_le)
  have hKl_ne : (K : ℝ) ^ l ≠ 0 := hKl_pos.ne'
  have hLbar_ne : Lbar ≠ 0 := hLbar_pos.ne'
  rwa [show 32 * (μ₀ / ((K : ℝ) ^ l * Lbar)) ^ 2 * L_f ^ 2 =
      32 * μ₀ ^ 2 * L_f ^ 2 / Lbar ^ 2 / (K : ℝ) ^ (2 * l) by rw [← hK2l_eq]; field_simp]

/-- Existence of admissible constants `(μ₀, α₀)` for any `HasBoundedSmoothComponents` and
`ρ₀ > 0`, including the `L_f = 0` boundary case. -/
theorem exists_admissible_stormConstants {n m : ℕ}
    {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ} {L_f L_c C G ρ₀ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) (hρ₀ : 0 < ρ₀) :
    ∃ μ₀ α₀ : ℝ, 0 < μ₀ ∧ 4 * ρ₀ * μ₀ ≤ 1 ∧
      4 * Real.sqrt 2 * L_f * μ₀ ≤ max L_f (tildeL ρ₀ L_f G C L_c) ∧
      0 < α₀ ∧ 2 * L_f ^ 2 / (max L_f (tildeL ρ₀ L_f G C L_c)) ^ 2 ≤ α₀ ∧
      16 * α₀ * μ₀ ^ 2 ≤ 1 := by
  set Lbar := max L_f (tildeL ρ₀ L_f G C L_c)
  have hLbar_pos := lbar_pos_of_ass hAss hρ₀
  have hLf_nn : 0 ≤ L_f := hAss.nonneg_Lf
  let μ₀ : ℝ := min ((4 * ρ₀)⁻¹) (Lbar / (8 * (L_f + 1)))
  let α₀ : ℝ := (16 * μ₀ ^ 2)⁻¹
  have hμ₀_pos : 0 < μ₀ := lt_min (by positivity) (by positivity)
  have hμ₀_ρ₀ : 4 * ρ₀ * μ₀ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
      (mul_inv_cancel₀ (by positivity))
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' zero_lt_two]; norm_num
  have hμ₀_Lf : 4 * Real.sqrt 2 * L_f * μ₀ ≤ Lbar := by
    have h1 : 4 * Real.sqrt 2 * L_f * μ₀ ≤ (8 * (L_f + 1)) * μ₀ :=
      mul_le_mul_of_nonneg_right (by nlinarith) hμ₀_pos.le
    have h2 : (8 * (L_f + 1)) * μ₀ ≤ Lbar :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    exact h1.trans h2
  have hα₀_ub : 16 * α₀ * μ₀ ^ 2 ≤ 1 := by
    dsimp [α₀]; rw [mul_right_comm, mul_inv_cancel₀ (by positivity)]
  have hα₀_lb : 2 * L_f ^ 2 / Lbar ^ 2 ≤ α₀ := by
    have hsq : (4 * Real.sqrt 2 * L_f * μ₀) ^ 2 ≤ Lbar ^ 2 :=
      pow_le_pow_left₀ (by positivity) hμ₀_Lf 2
    have hid : (4 * Real.sqrt 2 * L_f * μ₀) ^ 2 = 32 * L_f ^ 2 * μ₀ ^ 2 := by
      calc (4 * Real.sqrt 2 * L_f * μ₀) ^ 2 = 16 * (Real.sqrt 2) ^ 2 * L_f ^ 2 * μ₀ ^ 2 := by ring
        _ = 32 * L_f ^ 2 * μ₀ ^ 2 := by rw [Real.sq_sqrt zero_le_two]; ring
    have h16_ne : 16 * μ₀ ^ 2 ≠ 0 := by positivity
    dsimp [α₀]; rw [div_le_iff₀ (sq_pos_of_pos hLbar_pos)]
    calc 2 * L_f ^ 2 = (32 * L_f ^ 2 * μ₀ ^ 2) * (16 * μ₀ ^ 2)⁻¹ := by field_simp; ring
      _ ≤ Lbar ^ 2 * (16 * μ₀ ^ 2)⁻¹ := by gcongr; linarith
      _ = (16 * μ₀ ^ 2)⁻¹ * Lbar ^ 2 := mul_comm _ _
  exact ⟨μ₀, α₀, hμ₀_pos, hμ₀_ρ₀, hμ₀_Lf, by dsimp [α₀]; positivity, hα₀_lb, hα₀_ub⟩

/-- Explicit `K`-independent constant `C₁` in the **MoSSP-R** criticality rate bound (Eq. (61)).
-/
def stormC1 (L_f L_c C G σ ρ₀ μ₀ α₀ β : ℝ) : ℝ :=
  let Lbar := max L_f (tildeL ρ₀ L_f G C L_c)
  let M₀Bar := 1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μ₀ / (Lbar * β)) ^ 2
  ((96 + 768 * M₀Bar) * L_f ^ 2 / (16 * α₀ * μ₀ * Lbar) + 24 * M₀Bar * Lbar / μ₀) +
    (48 * M₀Bar + 6) / (16 * α₀ * μ₀ ^ 2) + (96 * M₀Bar + 12) * (16 * α₀ * μ₀ ^ 2) * σ ^ 2

lemma stormC1_def (L_f L_c C G σ ρ₀ μ₀ α₀ β : ℝ) :
    stormC1 L_f L_c C G σ ρ₀ μ₀ α₀ β =
      let Lbar := max L_f (tildeL ρ₀ L_f G C L_c)
      let M₀Bar := 1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μ₀ / (Lbar * β)) ^ 2
      ((96 + 768 * M₀Bar) * L_f ^ 2 / (16 * α₀ * μ₀ * Lbar) + 24 * M₀Bar * Lbar / μ₀) +
        (48 * M₀Bar + 6) / (16 * α₀ * μ₀ ^ 2) + (96 * M₀Bar + 12) * (16 * α₀ * μ₀ ^ 2) * σ ^ 2 := by
  rfl

/-- Explicit `K`-independent constant `C₂` in the **MoSSP-R** infeasible-stationarity rate bound
(Eq. (61)). -/
def stormC2 (L_f L_c C G σ ρ₀ μ₀ α₀ β : ℝ) : ℝ :=
  let Lbar := max L_f (tildeL ρ₀ L_f G C L_c)
  let M₁ := 1 / 16 + β⁻¹ ^ 2
  (2 * (144 + 768 * β⁻¹ ^ 2) * L_f ^ 2 / (16 * ρ₀ ^ 2 * α₀ * μ₀ * Lbar) +
      48 * M₁ * Lbar / (ρ₀ ^ 2 * μ₀)) +
    (12 + 96 * M₁) / (16 * α₀ * μ₀ ^ 2 * ρ₀ ^ 2) +
    ((24 + 192 * M₁) * (16 * α₀ * μ₀ ^ 2 * σ ^ 2 / ρ₀ ^ 2) + 18 * G ^ 2 / ρ₀ ^ 2)

lemma stormC2_def (L_f L_c C G σ ρ₀ μ₀ α₀ β : ℝ) :
    stormC2 L_f L_c C G σ ρ₀ μ₀ α₀ β =
      let Lbar := max L_f (tildeL ρ₀ L_f G C L_c)
      let M₁ := 1 / 16 + β⁻¹ ^ 2
      (2 * (144 + 768 * β⁻¹ ^ 2) * L_f ^ 2 / (16 * ρ₀ ^ 2 * α₀ * μ₀ * Lbar) +
          48 * M₁ * Lbar / (ρ₀ ^ 2 * μ₀)) +
        (12 + 96 * M₁) / (16 * α₀ * μ₀ ^ 2 * ρ₀ ^ 2) +
        ((24 + 192 * M₁) * (16 * α₀ * μ₀ ^ 2 * σ ^ 2 / ρ₀ ^ 2) + 18 * G ^ 2 / ρ₀ ^ 2) := by
  rfl

/-- Positivity of `stormC1`. -/
lemma stormC1_pos {n m : ℕ} {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ} {L_f L_c C G σ ρ₀ μ₀ α₀ β : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) (hσ : 0 < σ)
    (hρ₀ : 0 < ρ₀) (hμ₀ : 0 < μ₀) (hα₀ : 0 < α₀) (hβ : 0 < β) :
    0 < stormC1 L_f L_c C G σ ρ₀ μ₀ α₀ β := by
  have := lbar_pos_of_ass hAss hρ₀; have := hAss.nonneg_Lf; rw [stormC1_def]; positivity

/-- Positivity of `stormC2`. -/
lemma stormC2_pos {n m : ℕ} {f : PrimalSpace n → ℝ} {c : PrimalSpace n → ConstraintSpace m}
    {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ} {L_f L_c C G σ ρ₀ μ₀ α₀ β : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G) (hσ : 0 < σ)
    (hρ₀ : 0 < ρ₀) (hμ₀ : 0 < μ₀) (hα₀ : 0 < α₀) (hβ : 0 < β) :
    0 < stormC2 L_f L_c C G σ ρ₀ μ₀ α₀ β := by
  have := lbar_pos_of_ass hAss hρ₀; have := hAss.pos_G; have := hAss.nonneg_Lf
  rw [stormC2_def]; positivity

/-- Combined criticality-residual LHS `max(𝔼‖u^{R+1}‖², 𝔼‖x^{R+1} - prox_{μ g}(z^R)‖²)` for
**MoSSP-R** under `randomizedOutputMeasure P K`. -/
def stormCritLHS {n m b₀ : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : PrimalSpace n → ℝ) (tf : PrimalSpace n → Ξ → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ)
    (K : ℕ) : ℝ :=
  max (∫ p, ‖mosspRResidual f tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1‖ ^ 2
        ∂(randomizedOutputMeasure P K))
      (∫ p, ‖(mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst -
        proxOp (μ 0) (realToEReal g)
          (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1).snd‖ ^ 2
        ∂(randomizedOutputMeasure P K))

lemma stormCritLHS_def {n m b₀ : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : PrimalSpace n → ℝ) (tf : PrimalSpace n → Ξ → ℝ)
    (c : PrimalSpace n → ConstraintSpace m) (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ)
    (K : ℕ) :
    stormCritLHS P f tf c h g ρ μ α β w₀ ξ₀ ξ K =
      max (∫ p, ‖mosspRResidual f tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1‖ ^ 2
            ∂(randomizedOutputMeasure P K))
          (∫ p, ‖(mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst -
            proxOp (μ 0) (realToEReal g)
              (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1).snd‖ ^ 2
            ∂(randomizedOutputMeasure P K)) := by
  rfl

/-- Infeasible-stationarity LHS `𝔼‖∇c(x^{R+1}) c(x^{R+1})‖²` for **MoSSP-R** under
`randomizedOutputMeasure P K`. -/
def stormAdjLHS {n m b₀ : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ)
    (K : ℕ) : ℝ :=
  ∫ p, ‖constraintAdjoint c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst
      (c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst)‖ ^ 2
      ∂(randomizedOutputMeasure P K)

lemma stormAdjLHS_def {n m b₀ : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (tf : PrimalSpace n → Ξ → ℝ) (c : PrimalSpace n → ConstraintSpace m)
    (h : PrimalSpace n → EReal) (g : PrimalSpace n → ℝ)
    (ρ μ α : ℕ → ℝ) (β : ℝ) (w₀ : JointSpace n) (ξ₀ : Fin b₀ → Ω → Ξ) (ξ : ℕ → Ω → Ξ)
    (K : ℕ) :
    stormAdjLHS P tf c h g ρ μ α β w₀ ξ₀ ξ K =
      ∫ p, ‖constraintAdjoint c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst
          (c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst)‖ ^ 2
          ∂(randomizedOutputMeasure P K) := by
  rfl

private lemma three_term_max_le {c₁ c₂ c₃ C₁ C₂ C₃ A B e₁ e₂ e₃ : ℝ} {K : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hc₁ : c₁ ≤ C₁ * (K : ℝ) ^ e₁) (hc₂ : c₂ ≤ C₂ * (K : ℝ) ^ e₂) (hc₃ : c₃ ≤ C₃ * (K : ℝ) ^ e₃) :
    c₁ * A + c₂ * B + c₃ ≤ (C₁ + C₂ + C₃) *
      max ((K : ℝ) ^ e₁ * (A + 1)) (max ((K : ℝ) ^ e₂ * B) ((K : ℝ) ^ e₃)) := by
  set M := max ((K : ℝ) ^ e₁ * (A + 1)) (max ((K : ℝ) ^ e₂ * B) ((K : ℝ) ^ e₃))
  have t1 : c₁ * A ≤ C₁ * M :=
    ((mul_le_mul hc₁ (by linarith) hA (by positivity)).trans_eq (mul_assoc _ _ _)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hC₁)
  have t2 : c₂ * B ≤ C₂ * M :=
    ((mul_le_mul_of_nonneg_right hc₂ hB).trans_eq (mul_assoc _ _ _)).trans
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hC₂)
  have t3 : c₃ ≤ C₃ * M := hc₃.trans (mul_le_mul_of_nonneg_left
    ((le_max_right _ _).trans (le_max_right _ _)) hC₃)
  linarith

private lemma storm_crit_bound_algebra {L_f Lbar σ μ₀ α₀ β l τ A B : ℝ} {K : ℕ}
    (hK : 0 < K) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 2 * l) (hμ₀ : 0 < μ₀)
    (hα₀ : 0 < α₀) (hβ : 0 < β) (hLbar : 0 < Lbar) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let μConst := μ₀ / ((K : ℝ) ^ l * Lbar)
    let αConst := 16 * α₀ * μ₀ ^ 2 / (K : ℝ) ^ τ
    let M₀ := 1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μConst / β) ^ 2
    let M₀Bar := 1 / 16 + β⁻¹ ^ 2 + 1 / 3 * (μ₀ / (Lbar * β)) ^ 2
    ((96 + 768 * M₀) * μConst * L_f ^ 2 / αConst + 24 * M₀ / μConst) / K * A +
        (48 * M₀ + 6) * B / (αConst * K) + (96 * M₀ + 12) * αConst * σ ^ 2 ≤
      (((96 + 768 * M₀Bar) * L_f ^ 2 / (16 * α₀ * μ₀ * Lbar) + 24 * M₀Bar * Lbar / μ₀) +
          (48 * M₀Bar + 6) / (16 * α₀ * μ₀ ^ 2) +
          (96 * M₀Bar + 12) * (16 * α₀ * μ₀ ^ 2) * σ ^ 2) *
        max ((K : ℝ) ^ (l - 1) * (A + 1)) (max ((K : ℝ) ^ (τ - 1) * B) ((K : ℝ) ^ (-τ))) := by
  intro μConst αConst M₀ M₀Bar
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK_ge : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hKl_pos : 0 < (K : ℝ) ^ l := Real.rpow_pos_of_pos hK_pos l
  have hKt_pos : 0 < (K : ℝ) ^ τ := Real.rpow_pos_of_pos hK_pos τ
  have hM₀_le : M₀ ≤ M₀Bar := by
    have hμ_le : μConst ≤ μ₀ / Lbar := div_le_div_of_nonneg_left hμ₀.le hLbar
      (le_mul_of_one_le_left hLbar.le (Real.one_le_rpow hK_ge (by linarith)))
    have hsq : (μConst / β) ^ 2 ≤ (μ₀ / (Lbar * β)) ^ 2 := by rw [← div_div]; gcongr
    dsimp [M₀, M₀Bar]; linarith
  have hK_tl : (K : ℝ) ^ τ / ((K : ℝ) ^ l * K) = (K : ℝ) ^ (τ - l - 1) := by
    conv_lhs => rw [show (K : ℝ) ^ l * (K : ℝ) = (K : ℝ) ^ (l + 1) by
      conv_lhs => rhs; rw [← Real.rpow_one (K : ℝ)]
      rw [← Real.rpow_add hK_pos]]
    rw [← Real.rpow_sub hK_pos]; congr 1; ring
  have hK_l1 : (K : ℝ) ^ l / K = (K : ℝ) ^ (l - 1) := by
    conv_lhs => rhs; rw [← Real.rpow_one (K : ℝ)]
    rw [← Real.rpow_sub hK_pos]
  have hK_t1 : (K : ℝ) ^ τ / K = (K : ℝ) ^ (τ - 1) := by
    conv_lhs => rhs; rw [← Real.rpow_one (K : ℝ)]
    rw [← Real.rpow_sub hK_pos]
  have hcoeff : ((96 + 768 * M₀) * μConst * L_f ^ 2 / αConst + 24 * M₀ / μConst) / K ≤
      ((96 + 768 * M₀Bar) * L_f ^ 2 / (16 * α₀ * μ₀ * Lbar) + 24 * M₀Bar * Lbar / μ₀) *
        (K : ℝ) ^ (l - 1) := by
    have heq : ((96 + 768 * M₀) * μConst * L_f ^ 2 / αConst + 24 * M₀ / μConst) / K =
        (96 + 768 * M₀) * L_f ^ 2 / (16 * α₀ * μ₀ * Lbar) * (K : ℝ) ^ (τ - l - 1) +
          24 * M₀ * Lbar / μ₀ * (K : ℝ) ^ (l - 1) := by
      rw [← hK_tl, ← hK_l1]; dsimp [μConst, αConst]; field_simp
    have hmono : (K : ℝ) ^ (τ - l - 1) ≤ (K : ℝ) ^ (l - 1) :=
      Real.rpow_le_rpow_of_exponent_le hK_ge (by linarith)
    rw [heq]; dsimp [M₀, M₀Bar] at hM₀_le ⊢
    nlinarith [show (96 + 768 * M₀) * L_f ^ 2 / (16 * α₀ * μ₀ * Lbar) * (K : ℝ) ^ (τ - l - 1) ≤
        (96 + 768 * M₀Bar) * L_f ^ 2 / (16 * α₀ * μ₀ * Lbar) * (K : ℝ) ^ (l - 1) by gcongr,
      show 24 * M₀ * Lbar / μ₀ * (K : ℝ) ^ (l - 1) ≤
        24 * M₀Bar * Lbar / μ₀ * (K : ℝ) ^ (l - 1) by gcongr]
  have hc2 : (48 * M₀ + 6) / (αConst * K) ≤ (48 * M₀Bar + 6) / (16 * α₀ * μ₀ ^ 2) *
      (K : ℝ) ^ (τ - 1) := by
    rw [show (48 * M₀ + 6) / (αConst * K) = (48 * M₀ + 6) / (16 * α₀ * μ₀ ^ 2) *
      (K : ℝ) ^ (τ - 1) from by rw [← hK_t1]; dsimp [αConst]; field_simp]
    dsimp [M₀, M₀Bar] at hM₀_le ⊢; gcongr
  have hc3 : (96 * M₀ + 12) * αConst * σ ^ 2 ≤
      (96 * M₀Bar + 12) * (16 * α₀ * μ₀ ^ 2) * σ ^ 2 * (K : ℝ) ^ (-τ) := by
    rw [show (96 * M₀ + 12) * αConst * σ ^ 2 = (96 * M₀ + 12) * (16 * α₀ * μ₀ ^ 2) * σ ^ 2 *
      (K : ℝ) ^ (-τ) from by dsimp [αConst]; rw [Real.rpow_neg hK_pos.le τ]; ring]
    dsimp [M₀, M₀Bar] at hM₀_le ⊢; gcongr
  simpa only [div_mul_eq_mul_div] using three_term_max_le hA hB
    (by dsimp [M₀Bar]; positivity) (by dsimp [M₀Bar]; positivity) (by dsimp [M₀Bar]; positivity)
    hcoeff hc2 hc3

private lemma storm_inf_bound_algebra {L_f Lbar G σ ρ₀ μ₀ α₀ β l τ A B : ℝ} {K : ℕ}
    (hK : 0 < K) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 2 * l) (hρ₀ : 0 < ρ₀) (hμ₀ : 0 < μ₀)
    (hα₀ : 0 < α₀) (hβ : 0 < β) (hLbar : 0 < Lbar) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let ρConst := ρ₀ * (K : ℝ) ^ l
    let μConst := μ₀ / ((K : ℝ) ^ l * Lbar)
    let αConst := 16 * α₀ * μ₀ ^ 2 / (K : ℝ) ^ τ
    let M₁ := 1 / 16 + β⁻¹ ^ 2
    2 / (ρConst ^ 2 * K) * ((144 + 768 * β⁻¹ ^ 2) * μConst * L_f ^ 2 / αConst +
          24 * M₁ / μConst) * A +
        (12 + 96 * M₁) * B / (αConst * ρConst ^ 2 * K) +
        (24 + 192 * M₁) * αConst * σ ^ 2 / ρConst ^ 2 + 18 * G ^ 2 / ρConst ^ 2 ≤
      ((2 * (144 + 768 * β⁻¹ ^ 2) * L_f ^ 2 / (16 * ρ₀ ^ 2 * α₀ * μ₀ * Lbar) +
          48 * M₁ * Lbar / (ρ₀ ^ 2 * μ₀)) + (12 + 96 * M₁) / (16 * α₀ * μ₀ ^ 2 * ρ₀ ^ 2) +
          ((24 + 192 * M₁) * (16 * α₀ * μ₀ ^ 2 * σ ^ 2 / ρ₀ ^ 2) + 18 * G ^ 2 / ρ₀ ^ 2)) *
        max ((K : ℝ) ^ (-l - 1) * (A + 1))
          (max ((K : ℝ) ^ (-2 * l + τ - 1) * B) ((K : ℝ) ^ (-τ))) := by
  intro ρConst μConst αConst M₁
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK_ge : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hKl_pos : 0 < (K : ℝ) ^ l := Real.rpow_pos_of_pos hK_pos l
  have hKt_pos : 0 < (K : ℝ) ^ τ := Real.rpow_pos_of_pos hK_pos τ
  have hK2l : ((K : ℝ) ^ l) ^ 2 = (K : ℝ) ^ (2 * l) := by
    rw [sq, ← Real.rpow_add hK_pos, two_mul]
  have hK2l1 : ((K : ℝ) ^ l) ^ 2 * (K : ℝ) = (K : ℝ) ^ (2 * l + 1) := by
    rw [hK2l]; conv_lhs => rhs; rw [← Real.rpow_one (K : ℝ)]
    rw [← Real.rpow_add hK_pos]
  have hKl1 : (K : ℝ) ^ l / (((K : ℝ) ^ l) ^ 2 * K) = (K : ℝ) ^ (-l - 1) := by
    rw [hK2l1, ← Real.rpow_sub hK_pos]; congr 1; ring
  have hK3l : (K : ℝ) ^ τ / ((((K : ℝ) ^ l) ^ 2 * K) * (K : ℝ) ^ l) =
      (K : ℝ) ^ (-3 * l + τ - 1) := by
    rw [hK2l1, ← Real.rpow_add hK_pos, ← Real.rpow_sub hK_pos]; congr 1; ring
  have hK2lt : (K : ℝ) ^ τ / (((K : ℝ) ^ l) ^ 2 * K) = (K : ℝ) ^ (-2 * l + τ - 1) := by
    rw [hK2l1, ← Real.rpow_sub hK_pos]; congr 1; ring
  have hcoeff : 2 / (ρConst ^ 2 * K) *
      ((144 + 768 * β⁻¹ ^ 2) * μConst * L_f ^ 2 / αConst + 24 * M₁ / μConst) ≤
      (2 * (144 + 768 * β⁻¹ ^ 2) * L_f ^ 2 / (16 * ρ₀ ^ 2 * α₀ * μ₀ * Lbar) +
        48 * M₁ * Lbar / (ρ₀ ^ 2 * μ₀)) * (K : ℝ) ^ (-l - 1) := by
    have heq : 2 / (ρConst ^ 2 * K) *
        ((144 + 768 * β⁻¹ ^ 2) * μConst * L_f ^ 2 / αConst + 24 * M₁ / μConst) =
        2 * (144 + 768 * β⁻¹ ^ 2) * L_f ^ 2 / (16 * ρ₀ ^ 2 * α₀ * μ₀ * Lbar) *
          (K : ℝ) ^ (-3 * l + τ - 1) + 48 * M₁ * Lbar / (ρ₀ ^ 2 * μ₀) * (K : ℝ) ^ (-l - 1) := by
      rw [← hK3l, ← hKl1]; dsimp [ρConst, μConst, αConst]; field_simp; ring
    have hmono : (K : ℝ) ^ (-3 * l + τ - 1) ≤ (K : ℝ) ^ (-l - 1) :=
      Real.rpow_le_rpow_of_exponent_le hK_ge (by linarith)
    rw [heq]; dsimp [M₁]
    nlinarith [show 2 * (144 + 768 * β⁻¹ ^ 2) * L_f ^ 2 / (16 * ρ₀ ^ 2 * α₀ * μ₀ * Lbar) *
        (K : ℝ) ^ (-3 * l + τ - 1) ≤
        2 * (144 + 768 * β⁻¹ ^ 2) * L_f ^ 2 / (16 * ρ₀ ^ 2 * α₀ * μ₀ * Lbar) *
        (K : ℝ) ^ (-l - 1) by gcongr]
  have hc2 : (12 + 96 * M₁) / (αConst * ρConst ^ 2 * K) =
      (12 + 96 * M₁) / (16 * α₀ * μ₀ ^ 2 * ρ₀ ^ 2) * (K : ℝ) ^ (-2 * l + τ - 1) := by
    rw [← hK2lt]; dsimp [αConst, ρConst]; field_simp
  have hc3 : (24 + 192 * M₁) * αConst * σ ^ 2 / ρConst ^ 2 + 18 * G ^ 2 / ρConst ^ 2 ≤
      ((24 + 192 * M₁) * (16 * α₀ * μ₀ ^ 2 * σ ^ 2 / ρ₀ ^ 2) + 18 * G ^ 2 / ρ₀ ^ 2) *
        (K : ℝ) ^ (-τ) := by
    have h1 : (((K : ℝ) ^ l) ^ 2 * (K : ℝ) ^ τ)⁻¹ ≤ (K : ℝ) ^ (-τ) := by
      rw [hK2l, ← Real.rpow_add hK_pos, ← Real.rpow_neg hK_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hK_ge (by linarith)
    have h2 : (((K : ℝ) ^ l) ^ 2)⁻¹ ≤ (K : ℝ) ^ (-τ) := by
      rw [hK2l, ← Real.rpow_neg hK_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hK_ge (by linarith)
    rw [show (24 + 192 * M₁) * αConst * σ ^ 2 / ρConst ^ 2 =
        ((24 + 192 * M₁) * (16 * α₀ * μ₀ ^ 2 * σ ^ 2 / ρ₀ ^ 2)) *
          (((K : ℝ) ^ l) ^ 2 * (K : ℝ) ^ τ)⁻¹ from by dsimp [αConst, ρConst]; field_simp,
      show 18 * G ^ 2 / ρConst ^ 2 = (18 * G ^ 2 / ρ₀ ^ 2) * (((K : ℝ) ^ l) ^ 2)⁻¹ from by
        dsimp [ρConst]; field_simp]
    dsimp [M₁]
    nlinarith [mul_le_mul_of_nonneg_left h1
        (by positivity : 0 ≤ (24 + 192 * (1 / 16 + β⁻¹ ^ 2)) * (16 * α₀ * μ₀ ^ 2 * σ ^ 2 / ρ₀ ^ 2)),
      mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 18 * G ^ 2 / ρ₀ ^ 2)]
  simpa only [div_mul_eq_mul_div, ← add_assoc] using three_term_max_le hA hB
    (by dsimp [M₁]; positivity) (by dsimp [M₁]; positivity) (by dsimp [M₁]; positivity)
    hcoeff hc2.le hc3

/-- Explicit-constant form of the repaired **MoSSP-R** convergence rate bound (Eq. (61)). -/
theorem storm_rate_explicit {n m b₀ : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (P : Measure Ω) [IsProbabilityMeasure P]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G σ ρ₀ μ₀ α₀ β l τ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    (hMSS : IsMeanSquaredSmoothOracle ν tf L_f)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 2 * l) (hρ₀ : 0 < ρ₀) (hμ₀_pos : 0 < μ₀)
    (hμ₀_ρ₀ : 4 * ρ₀ * μ₀ ≤ 1) (hα₀_pos : 0 < α₀)
    (hα₀_lb : 2 * L_f ^ 2 / (max L_f (tildeL ρ₀ L_f G C L_c)) ^ 2 ≤ α₀)
    (hα₀_ub : 16 * α₀ * μ₀ ^ 2 ≤ 1) (hβ_pos : 0 < β) (hβ_le : β ≤ 1)
    {K : ℕ} (hK : 0 < K) (w₀ : JointSpace n) (hw₀ : h w₀.fst ≠ ⊤) :
    let ρ : ℕ → ℝ := fun _ ↦ stormRho ρ₀ l K
    let μ : ℕ → ℝ := fun _ ↦ stormMu ρ₀ L_f G C L_c μ₀ l K
    let α : ℕ → ℝ := fun _ ↦ stormAlpha α₀ μ₀ τ K
    let A := potentialVal f c h g (ρ 0) (μ 0) w₀ - potentialLowerBound f h g G (μ 0)
    let B := ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ 0 ω‖ ^ 2 ∂P
    stormCritLHS P f tf c h g ρ μ α β w₀ ξ₀ ξ K ≤ stormC1 L_f L_c C G σ ρ₀ μ₀ α₀ β *
        max ((K : ℝ) ^ (l - 1) * (A + 1)) (max ((K : ℝ) ^ (τ - 1) * B) ((K : ℝ) ^ (-τ))) ∧
    stormAdjLHS P tf c h g ρ μ α β w₀ ξ₀ ξ K ≤ stormC2 L_f L_c C G σ ρ₀ μ₀ α₀ β *
        max ((K : ℝ) ^ (-l - 1) * (A + 1))
          (max ((K : ℝ) ^ (-2 * l + τ - 1) * B) ((K : ℝ) ^ (-τ))) := by
  have hl_nn : 0 ≤ l := by linarith
  have hb := hasMonotoneStepBounds_stormSchedule hAss hK hl_nn hρ₀ hμ₀_pos hμ₀_ρ₀ hβ_pos hβ_le
  have hs := hasStormCoupling_stormSchedule hAss hK hτ_pos.le hτ_le hρ₀ hμ₀_pos hα₀_pos hα₀_lb
    hα₀_ub
  have hcrit := storm_criticality_measure_const_le (P := P) hAss hOracle hMSS hIID hb hs
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) w₀ hw₀ hK
  have hinf := storm_infeasible_stationarity_const_le (P := P) hAss hOracle hMSS hIID hb hs
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) w₀ hw₀ hK
  have hρ_pos : 0 < stormRho ρ₀ l K := by
    rw [stormRho_def]; have : (0 : ℝ) < K := Nat.cast_pos.mpr hK; positivity
  have hA_nn : 0 ≤ potentialVal f c h g (stormRho ρ₀ l K) (stormMu ρ₀ L_f G C L_c μ₀ l K) w₀ -
      potentialLowerBound f h g G (stormMu ρ₀ L_f G C L_c μ₀ l K) :=
    sub_nonneg.mpr (potentialVal_ge_potentialLowerBound hAss hρ_pos.le (hb.pos_mu 0) le_rfl hw₀)
  have hB_nn : 0 ≤ ∫ ω, ‖mosspRError f tf c h g (fun _ ↦ stormRho ρ₀ l K)
      (fun _ ↦ stormMu ρ₀ L_f G C L_c μ₀ l K) (fun _ ↦ stormAlpha α₀ μ₀ τ K) β w₀ ξ₀ ξ 0 ω‖ ^ 2
      ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  dsimp only
  rw [stormCritLHS_def, stormAdjLHS_def]
  simp only [stormRho_def, stormMu_def, stormAlpha_def] at hcrit hinf hA_nn hB_nn ⊢
  have hc_alg := storm_crit_bound_algebra (L_f := L_f) (σ := σ) hK hτ_pos hτ_le hμ₀_pos hα₀_pos
    hβ_pos (lbar_pos_of_ass hAss hρ₀) hA_nn hB_nn
  have hi_alg := storm_inf_bound_algebra (L_f := L_f) (G := G) (σ := σ) hK hτ_pos hτ_le hρ₀
    hμ₀_pos hα₀_pos hβ_pos (lbar_pos_of_ass hAss hρ₀) hA_nn hB_nn
  exact ⟨hcrit.trans (by rw [stormC1_def]; exact hc_alg),
    hinf.trans (by rw [stormC2_def]; exact hi_alg)⟩

/-- **Repaired Eq. (61)** (`complexity_analysis.tex:901-907`): convergence rate estimate for
**MoSSP-R** with `(potentialVal ... w₀ - potentialLowerBound ... + 1)` replacing the literal
uncentered `(potentialVal ... w₀ + 1)`. -/
theorem storm_rate_estimate_repaired {n m b₀ : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {f : PrimalSpace n → ℝ} {tf : PrimalSpace n → Ξ → ℝ}
    {c : PrimalSpace n → ConstraintSpace m} {h : PrimalSpace n → EReal} {g : PrimalSpace n → ℝ}
    {L_f L_c C G σ ρ₀ μ₀ α₀ β l τ : ℝ}
    (hAss : HasBoundedSmoothComponents f c h g L_f L_c C G)
    (hOracle : IsUnbiasedBoundedVarOracle ν tf f σ)
    (hMSS : IsMeanSquaredSmoothOracle ν tf L_f)
    {ξ₀ : Fin b₀ → Ω → Ξ} {ξ : ℕ → Ω → Ξ} (hIID : IsIIDStormSampleSeq P ν ξ₀ ξ)
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 2 * l)
    (hρ₀ : 0 < ρ₀) (hμ₀_pos : 0 < μ₀) (hμ₀_ρ₀ : 4 * ρ₀ * μ₀ ≤ 1)
    (hα₀_pos : 0 < α₀)
    (hα₀_lb : 2 * L_f ^ 2 / (max L_f (tildeL ρ₀ L_f G C L_c)) ^ 2 ≤ α₀)
    (hα₀_ub : 16 * α₀ * μ₀ ^ 2 ≤ 1) (hβ_pos : 0 < β) (hβ_le : β ≤ 1) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (K : ℕ), 0 < K → ∀ (w₀ : JointSpace n), h w₀.fst ≠ ⊤ →
      let ρ : ℕ → ℝ := fun _ ↦ stormRho ρ₀ l K
      let μ : ℕ → ℝ := fun _ ↦ stormMu ρ₀ L_f G C L_c μ₀ l K
      let α : ℕ → ℝ := fun _ ↦ stormAlpha α₀ μ₀ τ K
      let A := potentialVal f c h g (ρ 0) (μ 0) w₀ - potentialLowerBound f h g G (μ 0)
      let B := ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ 0 ω‖ ^ 2 ∂P
      max (∫ p, ‖mosspRResidual f tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1‖ ^ 2
            ∂(randomizedOutputMeasure P K))
          (∫ p, ‖(mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst -
            proxOp (μ 0) (realToEReal g)
              (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1).snd‖ ^ 2
            ∂(randomizedOutputMeasure P K)) ≤
        C₁ * max ((K : ℝ) ^ (l - 1) * (A + 1)) (max ((K : ℝ) ^ (τ - 1) * B) ((K : ℝ) ^ (-τ))) ∧
      ∫ p, ‖constraintAdjoint c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst
          (c (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst)‖ ^ 2
          ∂(randomizedOutputMeasure P K) ≤
        C₂ * max ((K : ℝ) ^ (-l - 1) * (A + 1))
          (max ((K : ℝ) ^ (-2 * l + τ - 1) * B) ((K : ℝ) ^ (-τ))) :=
  ⟨stormC1 L_f L_c C G σ ρ₀ μ₀ α₀ β,
    stormC1_pos hAss hOracle.pos_sigma hρ₀ hμ₀_pos hα₀_pos hβ_pos,
    stormC2 L_f L_c C G σ ρ₀ μ₀ α₀ β,
    stormC2_pos hAss hOracle.pos_sigma hρ₀ hμ₀_pos hα₀_pos hβ_pos,
    fun K hK w₀ hw₀ ↦ by
      simpa only [stormCritLHS_def, stormAdjLHS_def] using storm_rate_explicit P hAss hOracle hMSS
        hIID hτ_pos hτ_le hρ₀ hμ₀_pos hμ₀_ρ₀ hα₀_pos hα₀_lb hα₀_ub hβ_pos hβ_le (K := K) hK w₀
        hw₀⟩

private def ceF (x : PrimalSpace 1) : ℝ := Real.sqrt ((x 0) ^ 2 + 1) - 101
private def ceD (t : ℝ) : ℝ := t / Real.sqrt (t ^ 2 + 1)
private def ceE0 : PrimalSpace 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private lemma ceF_grad_props :
    Differentiable ℝ ceF ∧ (∀ x : PrimalSpace 1, ∇ ceF x = ceD (x 0) • ceE0) ∧
      (∀ x y : PrimalSpace 1, ‖∇ ceF x - ∇ ceF y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ x : PrimalSpace 1, ‖∇ ceF x‖ ≤ 1) := by
  have he0 : ‖ceE0‖ = 1 := by simp [ceE0]
  have hnorm_mul : ∀ r : ℝ, ‖r • ceE0‖ = |r| := fun r ↦ by
    rw [norm_smul, he0, mul_one, Real.norm_eq_abs]
  have hproj : ∀ x : PrimalSpace 1, HasFDerivAt (fun y : PrimalSpace 1 ↦ y 0) (innerSL ℝ ceE0) x :=
    fun x ↦ by
      rw [show (fun y : PrimalSpace 1 ↦ y 0) = innerSL ℝ ceE0 from
        funext fun y ↦ by simp [ceE0, innerSL_apply_apply, EuclideanSpace.inner_single_left]]
      exact (innerSL ℝ ceE0).hasFDerivAt
  have hgradAt : ∀ x : PrimalSpace 1, HasGradientAt ceF (ceD (x 0) • ceE0) x := fun x ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * x 0) (x 0) := by
      simpa using (hasDerivAt_pow 2 (x 0)).add_const 1
    have hsq : 0 < Real.sqrt ((x 0) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hφ : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 + 1) - 101) (ceD (x 0)) (x 0) := by
      refine ((h1.sqrt (by positivity)).sub_const 101).congr_deriv ?_; dsimp [ceD]; field_simp
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hφ.comp_hasFDerivAt x (hproj x)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [ceE0, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hgrad : ∀ x : PrimalSpace 1, ∇ ceF x = ceD (x 0) • ceE0 := fun x ↦ (hgradAt x).gradient
  have hderiv : ∀ t : ℝ, HasDerivAt ceD (1 / ((t ^ 2 + 1) * Real.sqrt (t ^ 2 + 1))) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const 1
    have h2 := (h1.sqrt (by positivity)).congr_deriv
      (show 2 * t / (2 * Real.sqrt (t ^ 2 + 1)) = t / Real.sqrt (t ^ 2 + 1) by field_simp)
    refine ((hasDerivAt_id t).div h2 (Real.sqrt_pos.mpr (by positivity)).ne').congr_deriv ?_
    have hsq2 : Real.sqrt (t ^ 2 + 1) ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (by positivity)
    simp only [id_eq]; field_simp; rw [hsq2]; ring
  have hdlip : ∀ a b : ℝ, |ceD a - ceD b| ≤ 1 * |a - b| := fun a b ↦ by
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (hderiv t).differentiableAt)
      (fun t _ ↦ by
        rw [(hderiv t).deriv, Real.norm_of_nonneg (by positivity), one_div,
          inv_le_one₀ (by positivity)]
        have : 1 ≤ Real.sqrt (t ^ 2 + 1) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg t])
        nlinarith [sq_nonneg t])
      (Set.mem_univ b) (Set.mem_univ a)
  refine ⟨fun x ↦ (hgradAt x).differentiableAt, hgrad, fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [hgrad x, hgrad y, ← sub_smul, hnorm_mul]
    have hx : ∀ z : PrimalSpace 1, z = (z 0) • ceE0 := fun z ↦ by ext i; fin_cases i; simp [ceE0]
    have hxy : ‖x - y‖ = |x 0 - y 0| := by conv_lhs => rw [hx x, hx y, ← sub_smul, hnorm_mul]
    exact hxy ▸ hdlip (x 0) (y 0)
  · rw [hgrad x, hnorm_mul]; dsimp [ceD]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
      div_le_one (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)

/-- **Negative-`F*` counterexample for literal Eq. (61)** (`complexity_analysis.tex:901-907`):
when `f(x) = √(x₀² + 1) - 101`, `l = 2/5`, `τ = 4/5`, and `w⁰ = (e₀, e₀)`, all hypotheses of
Eq. (61) hold with `𝓛_{ρ, μ}(w⁰) + 1 < 0`, so the literal uncentered bound evaluates to
`O(K^{-4/5})` while the left-hand criticality measure is at least `(3/5) K^{-3/5}`. -/
theorem exists_storm_eq61_negative_F_star_counterexample :
    ∃ (f : PrimalSpace 1 → ℝ) (c : PrimalSpace 1 → ConstraintSpace 1)
      (h : PrimalSpace 1 → EReal) (g : PrimalSpace 1 → ℝ) (tf : PrimalSpace 1 → Unit → ℝ)
      (L_f L_c C G σ ρ₀ μ₀ α₀ β l τ : ℝ) (b₀ : ℕ) (w₀ : JointSpace 1)
      (ξ₀ : Fin b₀ → Unit → Unit) (ξ : ℕ → Unit → Unit),
      HasBoundedSmoothComponents f c h g L_f L_c C G ∧
      IsUnbiasedBoundedVarOracle (Measure.dirac ()) tf f σ ∧
      IsMeanSquaredSmoothOracle (Measure.dirac ()) tf L_f ∧
      IsIIDStormSampleSeq (Measure.dirac ()) (Measure.dirac ()) ξ₀ ξ ∧
      0 < τ ∧ τ ≤ 2 * l ∧ 2 * l < 1 ∧ 0 < ρ₀ ∧ 0 < μ₀ ∧ 4 * ρ₀ * μ₀ ≤ 1 ∧
      4 * Real.sqrt 2 * L_f * μ₀ ≤ max L_f (tildeL ρ₀ L_f G C L_c) ∧
      0 < α₀ ∧ 2 * L_f ^ 2 / (max L_f (tildeL ρ₀ L_f G C L_c)) ^ 2 ≤ α₀ ∧
      16 * α₀ * μ₀ ^ 2 < 1 ∧ 0 < β ∧ β ≤ 1 ∧ 0 < b₀ ∧ w₀.fst = w₀.snd ∧ h w₀.fst ≠ ⊤ ∧
      ∀ C_O > 0, ∃ K₀ ≥ 1, ∀ K ≥ K₀,
        let ρ : ℕ → ℝ := fun _ ↦ stormRho ρ₀ l K
        let μ : ℕ → ℝ := fun _ ↦ stormMu ρ₀ L_f G C L_c μ₀ l K
        let α : ℕ → ℝ := fun _ ↦ stormAlpha α₀ μ₀ τ K
        C_O * max ((K : ℝ) ^ (l - 1) * (potentialVal f c h g (ρ 0) (μ 0) w₀ + 1))
          (max ((K : ℝ) ^ (τ - 1) *
              ∫ ω, ‖mosspRError f tf c h g ρ μ α β w₀ ξ₀ ξ 0 ω‖ ^ 2 ∂(Measure.dirac ()))
            ((K : ℝ) ^ (-τ))) <
          max (∫ p, ‖mosspRResidual f tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1‖ ^ 2
                ∂(randomizedOutputMeasure (Measure.dirac ()) K))
              (∫ p, ‖(mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ (p.2.val + 1) p.1).fst -
                proxOp (μ 0) (realToEReal g)
                  (mosspRIter tf c h g ρ μ α β w₀ ξ₀ ξ p.2.val p.1).snd‖ ^ 2
                ∂(randomizedOutputMeasure (Measure.dirac ()) K)) := by
  let c : PrimalSpace 1 → ConstraintSpace 1 := fun _ ↦ 0
  let h : PrimalSpace 1 → EReal := fun _ ↦ 0; let g : PrimalSpace 1 → ℝ := fun _ ↦ 0
  let tf : PrimalSpace 1 → Unit → ℝ := fun x _ ↦ ceF x
  let ξ₀ : Fin 1 → Unit → Unit := fun _ _ ↦ (); let ξ : ℕ → Unit → Unit := fun _ _ ↦ ()
  let w₀ : JointSpace 1 := mkJoint ceE0 ceE0
  obtain ⟨hf_diff, hf_grad, hf_lip, hf_bd⟩ := ceF_grad_props
  have hg_eq : realToEReal g = h := funext fun x ↦ realToEReal_apply g x
  have hzero_prop : TauCeti.IsProper h := TauCeti.isProper_coe (fun _ ↦ 0)
  have hzero_lsc : LowerSemicontinuous h := continuous_const.lowerSemicontinuous
  have hzero_conv : Convex ℝ (VariationalAnalysis.epigraph h) := by
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb _
    rw [VariationalAnalysis.mem_epigraph_iff] at hx₁ hx₂ ⊢
    change (0 : EReal) ≤ (r₁ : EReal) at hx₁; change (0 : EReal) ≤ (r₂ : EReal) at hx₂
    change (0 : EReal) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢; nlinarith
  have hzero_sub : ∀ x v : PrimalSpace 1, v ∈ generalSubdiff h x → v = 0 := fun x v hv ↦ by
    rw [generalSubdiff_eq_subdifferential_of_convex hzero_conv x,
      TauCeti.mem_subdifferential_iff] at hv
    have hv_le := hv.2.2 (x + v)
    simp only [h, add_sub_cancel_left, innerₗ_apply_apply, zero_add] at hv_le
    change ((⟪v, v⟫ : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) at hv_le
    rw [EReal.coe_le_coe_iff, real_inner_self_eq_norm_sq] at hv_le
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg v]) (norm_nonneg v))
  have hc_adj : ∀ x : PrimalSpace 1, constraintAdjoint c x = 0 := fun x ↦ by
    rw [constraintAdjoint_def, fderiv_const_apply (0 : ConstraintSpace 1), map_zero]
  have hprimal_bdd : sInf (Set.range (primalObj ceF h g)) ≠ ⊥ := by
    have hge : (-100 : EReal) ≤ sInf (Set.range (primalObj ceF h g)) := by
      refine le_sInf ?_; rintro _ ⟨x, rfl⟩
      simp only [primalObj_apply, h, g, sub_zero, add_zero]
      exact EReal.coe_le_coe_iff.mpr (by
        have : 1 ≤ Real.sqrt ((x 0) ^ 2 + 1) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg (x 0)])
        dsimp [ceF]; linarith)
    intro hbot; rw [hbot] at hge; exact absurd hge (by decide)
  have hAss : HasBoundedSmoothComponents ceF c h g 1 0 1 1 :=
    { proper_h := hzero_prop, lsc_h := hzero_lsc, convex_h := hzero_conv
      convex_g := convexOn_const 0 convex_univ
      feasible_nonempty := ⟨0, mem_feasibleSet_iff.mpr rfl⟩
      primal_bddBelow := hprimal_bdd, nonneg_Lf := zero_le_one, nonneg_Lc := le_rfl
      pos_C := zero_lt_one, pos_G := zero_lt_one, diff_f := hf_diff, lip_grad_f := hf_lip
      diff_c := differentiable_const 0, lip_adj_c := fun x y ↦ by simp [hc_adj x, hc_adj y]
      bound_grad_f := hf_bd
      bound_subdiff_h := fun x vh hvh ↦ by rw [hzero_sub x vh hvh]; norm_num
      bound_subdiff_g := fun x vg hvg ↦ by rw [hg_eq] at hvg; rw [hzero_sub x vg hvg]; norm_num
      bound_adj_c := fun x ↦ by simp [hc_adj x]
      bound_c := fun x ↦ by have hc0 : c x = 0 := rfl; rw [hc0, norm_zero]; exact zero_le_one }
  have hgrad_cont : Continuous (∇ ceF) := by
    have hceD : Continuous ceD := continuous_id.div
      (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
      fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [show ∇ ceF = fun x ↦ ceD (x 0) • ceE0 from funext hf_grad]
    exact (hceD.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)).smul continuous_const
  have hOracle : IsUnbiasedBoundedVarOracle (Measure.dirac ()) tf ceF 1 :=
    { pos_sigma := zero_lt_one, measurable_grad := hgrad_cont.measurable.comp measurable_fst
      memLp_grad := fun x ↦ memLp_const (∇ ceF x)
      unbiased := fun x ↦ by simp [tf], var_le := fun x ↦ by simp [tf] }
  have hMSS : IsMeanSquaredSmoothOracle (Measure.dirac ()) tf 1 :=
    { nonneg_Lf := zero_le_one, ae_diff := Filter.Eventually.of_forall fun _ ↦ hf_diff
      integrable_diff_sq := fun _ _ ↦ Integrable.of_finite
      mean_sq_lip := fun x y ↦ by
        simp only [tf, integral_dirac, one_pow, one_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hf_lip x y).trans_eq (one_mul _)) 2 }
  have hIID : IsIIDStormSampleSeq (Measure.dirac ()) (Measure.dirac ()) ξ₀ ξ :=
    { indep := by
        rw [ProbabilityTheory.iIndepFun_iff]; intro s sets _
        by_cases hmem : ∀ i ∈ s, () ∈ sets i
        · have hset : ∀ i ∈ s, sets i = Set.univ := fun i hi ↦
            Set.eq_univ_iff_forall.mpr fun _ ↦ hmem i hi
          have hbi : (⋂ i ∈ s, sets i) = Set.univ := Set.eq_univ_iff_forall.mpr fun _ ↦
            Set.mem_iInter₂.mpr fun i hi ↦ by rw [hset i hi]; trivial
          rw [hbi, Finset.prod_congr rfl fun i hi ↦ by rw [hset i hi, measure_univ],
            measure_univ, Finset.prod_const_one]
        · push Not at hmem; obtain ⟨i₀, hi₀, hi₀_n⟩ := hmem
          have hset0 : sets i₀ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ↦ hi₀_n
          rw [Set.eq_empty_of_subset_empty ((Set.iInter₂_subset i₀ hi₀).trans hset0.subset),
            measure_empty, Finset.prod_eq_zero hi₀ (by rw [hset0, measure_empty])]
      measurable_init := fun _ ↦ measurable_const, measurable_step := fun _ ↦ measurable_const
      map_init := fun _ ↦ by simp, map_step := fun _ ↦ by simp }
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
  have hsqrt2_le : 4 * Real.sqrt 2 * 1 * (1 / 4) ≤ max 1 (tildeL 1 1 1 1 0) := by
    rw [tildeL_def, max_eq_right (by norm_num)]; linarith
  have hα₀_lb : 2 * (1 : ℝ) ^ 2 / (max 1 (tildeL 1 1 1 1 0)) ^ 2 ≤ 1 / 2 := by
    rw [tildeL_def]; norm_num
  refine ⟨ceF, c, h, g, tf, 1, 0, 1, 1, 1, 1, 1 / 4, 1 / 2, 1, 2 / 5, 4 / 5, 1, w₀, ξ₀, ξ,
    hAss, hOracle, hMSS, hIID, by norm_num, by norm_num, by norm_num, zero_lt_one, by norm_num,
    by norm_num, hsqrt2_le, by norm_num, hα₀_lb, by norm_num, zero_lt_one, le_rfl,
    zero_lt_one, by simp [w₀], by simp [h], fun C_O hCO ↦ ?_⟩
  have hprox0 : ∀ r > 0, ∀ z : PrimalSpace 1, proxOp r h z = z := fun r hr z ↦ by
    rw [proxOp_def, TauCeti.proximalMap_eq_self_iff_forall_le hzero_prop hzero_conv hzero_lsc
      (Real.toNNReal_pos.mpr hr) z]
    exact fun _ ↦ le_rfl
  refine ⟨max 11 (Nat.ceil ((5 * C_O / 3) ^ 5) + 1), le_trans (by decide) (le_max_left _ _),
    fun K hK_ge ↦ ?_⟩
  have hK11 : 11 ≤ K := (le_max_left _ _).trans hK_ge
  have hK_pos : 0 < K := by omega
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hK_ge1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK_pos
  dsimp only
  set ρConst := stormRho 1 (2 / 5) K; set μConst := stormMu 1 1 1 1 0 (1 / 4) (2 / 5) K
  set αConst := stormAlpha (1 / 2) (1 / 4) (4 / 5) K
  set ρ : ℕ → ℝ := fun _ ↦ ρConst; set μ : ℕ → ℝ := fun _ ↦ μConst
  set α : ℕ → ℝ := fun _ ↦ αConst
  have hμ_pos : 0 < μConst := by dsimp [μConst]; rw [stormMu_def, tildeL_def]; positivity
  have hμ_val : μConst = (8 * (K : ℝ) ^ (2 / 5 : ℝ))⁻¹ := by
    dsimp [μConst]; rw [stormMu_def, tildeL_def]; norm_num; ring
  have htraj : ∀ k : ℕ, (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ k ()).fst =
        (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ k ()).snd ∧
      stormMomentum tf c h g ρ μ α 1 w₀ ξ₀ ξ k () =
        ∇ ceF (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ k ()).fst ∧
      (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ (k + 1) ()).fst =
        (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ k ()).fst -
          μConst • ∇ ceF (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ k ()).fst := fun k ↦ by
    induction k with
    | zero =>
        have hd0 : stormMomentum tf c h g ρ μ α 1 w₀ ξ₀ ξ 0 () = ∇ ceF w₀.fst := by
          rw [stormMomentum_zero]; simp [tf]
        have hD0 : stormPenaltyEst tf c h g ρ μ α 1 w₀ ξ₀ ξ 0 () = ∇ ceF w₀.fst := by
          rw [stormPenaltyEst_def, hd0, hc_adj]; simp [c]
        have hx1 : (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ 1 ()).fst =
            w₀.fst - μConst • ∇ ceF w₀.fst := by
          rw [mosspRIter_succ, mosspJointStep_fst, mosspStepX_apply, hprox0 μConst hμ_pos, hD0]
          simp [w₀, μ]
        exact ⟨by simp [w₀], by rw [mosspRIter_zero]; exact hd0, by rwa [mosspRIter_zero]⟩
    | succ k ih =>
        have hz_k1 : (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ (k + 1) ()).snd =
            (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ (k + 1) ()).fst := by
          rw [mosspRIter_succ, mosspJointStep_snd, mosspJointStep_fst, mosspStepZ_apply, hg_eq,
            hprox0 μConst hμ_pos]; simp
        have hd_k1 : stormMomentum tf c h g ρ μ α 1 w₀ ξ₀ ξ (k + 1) () =
            ∇ ceF (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ (k + 1) ()).fst := by
          rw [stormMomentum_succ, ih.2.1]; simp [tf]
        have hD_k1 : stormPenaltyEst tf c h g ρ μ α 1 w₀ ξ₀ ξ (k + 1) () =
            ∇ ceF (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ (k + 1) ()).fst := by
          rw [stormPenaltyEst_def, hd_k1, hc_adj]; simp [c]
        have hx_k2 : (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ (k + 2) ()).fst =
            (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ (k + 1) ()).fst -
              μConst • ∇ ceF (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ (k + 1) ()).fst := by
          rw [mosspRIter_succ, mosspJointStep_fst, mosspStepX_apply, hprox0 μConst hμ_pos, hD_k1,
            hz_k1]
        exact ⟨hz_k1.symm, hd_k1, hx_k2⟩
  have hQ_grad : ∀ r x, ∇ (quadPenalty ceF c r) x = ∇ ceF x := fun r x ↦ by
    rw [gradient_quadPenalty hf_diff (differentiable_const 0) r x, hc_adj]; simp
  have he0 : ‖mosspRError ceF tf c h g ρ μ α 1 w₀ ξ₀ ξ 0 ()‖ ^ 2 = 0 := by
    rw [mosspRError_def, stormPenaltyEst_def, (htraj 0).2.1, hQ_grad, hc_adj]; simp [c]
  have hpot0 : potentialVal ceF c h g (ρ 0) (μ 0) w₀ = Real.sqrt 2 - 101 := by
    have hm0 : moreauEnv (μ 0) (realToEReal g) w₀.snd = 0 := by
      rw [hg_eq]
      have heq := moreauEnv_eq_toReal_add_div_of_convex
        hzero_prop hzero_lsc hzero_conv hμ_pos w₀.snd
      rw [hprox0 (μ 0) hμ_pos] at heq; simpa [h] using heq
    rw [potentialVal_def, quadPenalty_apply, hm0]
    simp [w₀, c, h, show ceF ceE0 = Real.sqrt 2 - 101 by dsimp [ceF, ceE0]; simp; norm_num]
  have hrhs_eq : max ((K : ℝ) ^ (2 / 5 - 1 : ℝ) * (potentialVal ceF c h g (ρ 0) (μ 0) w₀ + 1))
      (max ((K : ℝ) ^ (4 / 5 - 1 : ℝ) *
          ∫ ω, ‖mosspRError ceF tf c h g ρ μ α 1 w₀ ξ₀ ξ 0 ω‖ ^ 2 ∂(Measure.dirac ()))
        ((K : ℝ) ^ (-(4 / 5 : ℝ)))) = (K : ℝ) ^ (-(4 / 5 : ℝ)) := by
    rw [integral_dirac, he0, mul_zero, hpot0]
    have h1_le0 : (K : ℝ) ^ (2 / 5 - 1 : ℝ) * (Real.sqrt 2 - 101 + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hK_real_pos.le _) (by linarith)
    have h3_pos : 0 < (K : ℝ) ^ (-(4 / 5 : ℝ)) := Real.rpow_pos_of_pos hK_real_pos _
    rw [max_eq_right h3_pos.le, max_eq_right (h1_le0.trans h3_pos.le)]
  rw [hrhs_eq]
  have hx_ge : ∀ k : ℕ, 1 - (k : ℝ) * μConst ≤ (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ k ()).fst 0 :=
    fun k ↦ by
      induction k with
      | zero => simp [w₀, ceE0]
      | succ k ih =>
          have hbd0 : |(∇ ceF (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ k ()).fst) 0| ≤ 1 := by
            have h1 := hf_bd (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ k ()).fst
            rw [hf_grad, norm_smul, Real.norm_eq_abs, show ‖ceE0‖ = 1 by simp [ceE0], mul_one] at h1
            rwa [hf_grad, PiLp.smul_apply, smul_eq_mul, show ceE0 0 = 1 by simp [ceE0], mul_one]
          rw [(htraj k).2.2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          have : (k + 1 : ℕ) * μConst = (k : ℝ) * μConst + μConst := by push_cast; ring
          nlinarith [(abs_le.mp hbd0).2]
  set m_K : ℕ := Nat.floor (4 * (K : ℝ) ^ (2 / 5 : ℝ))
  have hm_le_K : m_K ≤ K := by
    refine Nat.floor_le_of_le ?_
    have hK3 : (4 : ℝ) ^ (5 : ℕ) ≤ (K : ℝ) ^ (3 : ℕ) := by
      have : (11 : ℝ) ≤ K := by exact_mod_cast hK11
      have : (11 : ℝ) ^ 3 ≤ (K : ℝ) ^ 3 := by gcongr
      linarith
    have hrp := Real.rpow_le_rpow (by positivity) hK3 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [show ((4 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = 4 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num,
      show ((K : ℝ) ^ (3 : ℕ)) ^ (1 / 5 : ℝ) = (K : ℝ) ^ (3 / 5 : ℝ) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hK_real_pos.le]; norm_num] at hrp
    calc 4 * (K : ℝ) ^ (2 / 5 : ℝ) ≤ (K : ℝ) ^ (3 / 5 : ℝ) * (K : ℝ) ^ (2 / 5 : ℝ) := by gcongr
      _ = (K : ℝ) := by rw [← Real.rpow_add hK_real_pos]; norm_num
  have hu_lb : ∀ k < m_K, (1 / 5 : ℝ) ≤ ‖mosspRResidual ceF tf c h g ρ μ α 1 w₀ ξ₀ ξ k ()‖ ^ 2 :=
    fun k hk ↦ by
      have hk_le : (k + 1 : ℝ) ≤ 4 * (K : ℝ) ^ (2 / 5 : ℝ) :=
        ((by exact_mod_cast hk : (k + 1 : ℝ) ≤ m_K)).trans (Nat.floor_le (by positivity))
      have hx1 : (1 / 2 : ℝ) ≤ (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ (k + 1) ()).fst 0 := by
        have hstep := hx_ge (k + 1)
        have hpos : 0 < (K : ℝ) ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hK_real_pos _
        have hmul : (k + 1 : ℕ) * μConst ≤ 1 / 2 := by
          push_cast; rw [hμ_val]
          calc ((k : ℝ) + 1) * (8 * (K : ℝ) ^ (2 / 5 : ℝ))⁻¹
              ≤ (4 * (K : ℝ) ^ (2 / 5 : ℝ)) * (8 * (K : ℝ) ^ (2 / 5 : ℝ))⁻¹ := by gcongr
            _ = 1 / 2 := by field_simp; norm_num
        linarith
      have hu_eq : mosspRResidual ceF tf c h g ρ μ α 1 w₀ ξ₀ ξ k () =
          ∇ ceF (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ (k + 1) ()).fst := by
        rw [mosspRResidual_def, mosspUnifiedResidual_def, hQ_grad, hg_eq, hprox0 μConst hμ_pos,
          ← (htraj k).1, (htraj k).2.2, stormPenaltyEst_def, (htraj k).2.1, hc_adj]
        simp only [c, map_zero, smul_zero, add_zero, μ]
        rw [sub_sub_self, smul_smul, inv_mul_cancel₀ hμ_pos.ne', one_smul]; abel
      rw [hu_eq, hf_grad, norm_smul, Real.norm_eq_abs, show ‖ceE0‖ = 1 by simp [ceE0], mul_one]
      set t := (mosspRIter tf c h g ρ μ α 1 w₀ ξ₀ ξ (k + 1) ()).fst 0
      have ht_sq : (1 / 4 : ℝ) ≤ t ^ 2 := by nlinarith
      have hval : |ceD t| ^ 2 = t ^ 2 / (t ^ 2 + 1) := by
        dsimp [ceD]
        rw [abs_div, div_pow, sq_abs, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
          Real.sq_sqrt (by positivity)]
      rw [hval, le_div_iff₀ (by positivity)]; nlinarith
  have hsum_lb : (3 / 5 : ℝ) * (K : ℝ) ^ (-(3 / 5 : ℝ)) ≤
      ∫ p, ‖mosspRResidual ceF tf c h g ρ μ α 1 w₀ ξ₀ ξ p.2.val p.1‖ ^ 2
        ∂(randomizedOutputMeasure (Measure.dirac ()) K) := by
    rw [integral_randomizedOutputMeasure
      (F := fun k ω ↦ ‖mosspRResidual ceF tf c h g ρ μ α 1 w₀ ξ₀ ξ k ω‖ ^ 2)
      hK_pos (fun _ _ ↦ Integrable.of_finite)]
    simp only [integral_dirac]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_le_K)
      (f := fun k ↦ ‖mosspRResidual ceF tf c h g ρ μ α 1 w₀ ξ₀ ξ k ()‖ ^ 2)
      fun _ _ _ ↦ sq_nonneg _
    have hm_sum : (m_K : ℝ) * (1 / 5) ≤
        ∑ k ∈ Finset.range m_K, ‖mosspRResidual ceF tf c h g ρ μ α 1 w₀ ξ₀ ξ k ()‖ ^ 2 :=
      (show (m_K : ℝ) * (1 / 5) = ∑ _k ∈ Finset.range m_K, (1 / 5 : ℝ) by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]).trans_le
        (Finset.sum_le_sum fun k hk ↦ hu_lb k (Finset.mem_range.mp hk))
    have hm_ge : 3 * (K : ℝ) ^ (2 / 5 : ℝ) ≤ (m_K : ℝ) := by
      have : 1 ≤ (K : ℝ) ^ (2 / 5 : ℝ) := Real.one_le_rpow hK_ge1 (by norm_num)
      linarith [Nat.lt_floor_add_one (4 * (K : ℝ) ^ (2 / 5 : ℝ))]
    have hprod : (K : ℝ)⁻¹ * (3 * (K : ℝ) ^ (2 / 5 : ℝ) * (1 / 5)) =
        (3 / 5 : ℝ) * (K : ℝ) ^ (-(3 / 5 : ℝ)) := by
      have he : (K : ℝ) ^ (2 / 5 : ℝ) * (K : ℝ)⁻¹ = (K : ℝ) ^ (-(3 / 5 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hK_real_pos]; norm_num
      linarith [he]
    calc (3 / 5 : ℝ) * (K : ℝ) ^ (-(3 / 5 : ℝ))
        = (K : ℝ)⁻¹ * (3 * (K : ℝ) ^ (2 / 5 : ℝ) * (1 / 5)) := hprod.symm
      _ ≤ (K : ℝ)⁻¹ * ((m_K : ℝ) * (1 / 5)) := by gcongr
      _ ≤ _ := by gcongr; exact hm_sum.trans hsub
  have hK_pow_gt : C_O * (K : ℝ) ^ (-(4 / 5 : ℝ)) < (3 / 5 : ℝ) * (K : ℝ) ^ (-(3 / 5 : ℝ)) := by
    have hK_gt : (5 * C_O / 3) ^ (5 : ℕ) < (K : ℝ) := by
      have h1 : (5 * C_O / 3) ^ 5 ≤ (Nat.ceil ((5 * C_O / 3) ^ 5) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((5 * C_O / 3) ^ 5) : ℝ) + 1 ≤ K := by
        exact_mod_cast (le_max_right _ _).trans hK_ge
      linarith
    have hK15 : 5 * C_O / 3 < (K : ℝ) ^ (1 / 5 : ℝ) := by
      have hlt := Real.rpow_lt_rpow (by positivity) hK_gt (by norm_num : (0 : ℝ) < 1 / 5)
      rwa [show ((5 * C_O / 3) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = 5 * C_O / 3 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num] at hlt
    have hmul := mul_lt_mul_of_pos_right hK15 (Real.rpow_pos_of_pos hK_real_pos (-(4 / 5 : ℝ)))
    rw [← Real.rpow_add hK_real_pos] at hmul; norm_num at hmul; linarith
  exact (hK_pow_gt.trans_le hsum_lb).trans_le (le_max_left _ _)

end SchedulesAndEq61

end Papers.arxiv_2605_29635

end
