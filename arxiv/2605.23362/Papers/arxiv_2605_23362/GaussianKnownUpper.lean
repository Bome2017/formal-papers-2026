module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghyun Lee, Sanghwa Kim, Yassir Jedra,
   Alexandre Proutière, Se-Young Yun, "Instance-Optimal Estimation with Multiple LLM Judges on a
   Budget", arXiv:2605.23362 (v1), https://arxiv.org/abs/2605.23362v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GaussianMixture.Basic
public import Papers.arxiv_2605_23362.TwoPhase

import PaperLib.Probability.RandomMatrix.MatrixQuadraticLaw
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.SubGaussian

/-!
# Gaussian Tail Bound, Known-Variance High-Probability & $L^p$ Upper Bounds

Known-variance Gaussian score results from `906Gaussian.tex` (Appendix F.1 and Theorem F.7),
reusing the fixed-schedule trajectory law from `KnownUpper.lean` and `PiLp` / algebraic helpers
from `TwoPhase.lean`:

1. **Gaussian tail bound (`\label{lem:gaussian}`, Lemma F.1)**:
   `measureReal_abs_ge_le_of_hasLaw_gaussianReal` and `gaussian_tail_bound`.
2. **Coordinate-error Gaussian law & Proposition F.2**:
   `hasLaw_ivwe_coord_error`, `ivwe_gaussian_budgetEfficient`, and
   `ivwe_gaussian_optimalAlloc_budgetEfficient`.
3. **Theorem F.7**: `gaussianMomentConst`,
   `gaussianMomentConst_eq_gamma`, `ivwe_gaussian_lp_moment_eq`,
   `ivwe_gaussian_optimalAlloc_lp_moment_le`, `ivwe_gaussian_floorOptimalAlloc_lp_moment_le`, and
   the finite-budget non-integer allocation counterexample
   `ivwe_gaussian_noninteger_counterexample`.

## Source correspondence

- `906Gaussian.tex`: `gaussian_tail_bound`,
  `measureReal_abs_ge_le_of_hasLaw_gaussianReal`.
- `906Gaussian.tex`: `ivwe_gaussian_budgetEfficient`,
  `ivwe_gaussian_optimalAlloc_budgetEfficient`.
- `906Gaussian.tex`: `gaussianMomentConst`,
  `gaussianMomentConst_eq_gamma`, `ivwe_gaussian_lp_moment_eq`,
  `ivwe_gaussian_optimalAlloc_lp_moment_le`, `ivwe_gaussian_floorOptimalAlloc_lp_moment_le`.

## Formalization notes

- Theorem F.7 treats oracle pull counts `B ω*_{k,j} / c_j`
  as integers; counterexample at `K = 2, J = 1, p = 2, B = 3` in
  `ivwe_gaussian_noninteger_counterexample`.
-/

public section

namespace Papers.arxiv_2605_23362

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Standard Gaussian tail bound (`\label{lem:gaussian}`, Lemma F.1) -/

/-- Random-variable form of Lemma F.1: if `Z ~ 𝒩(0, σ^2)` with `0 < σ`,
then `P.real {ω | t ≤ |Z ω|} ≤ 2 * exp(-t^2 / (2 * σ^2))` for all `0 ≤ t`. -/
theorem measureReal_abs_ge_le_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {σ t : ℝ} (hZ : HasLaw Z (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hσ : 0 < σ) (ht : 0 ≤ t) :
    P.real {ω | t ≤ |Z ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  have _ := hσ
  have hsubG := hZ.hasSubgaussianMGF
  have hpos : P.real {ω | t ≤ Z ω} ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
    hsubG.measure_ge_le ht
  have hneg : P.real {ω | t ≤ -Z ω} ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
    hsubG.neg.measure_ge_le ht
  exact (TauCeti.measureReal_le_abs_le_add).trans (by linarith)

/-- Standard two-sided Gaussian tail inequality (`\label{lem:gaussian}`, Lemma F.1): for `0 < σ` and
`0 ≤ t`, `(gaussianReal 0 ⟨σ^2, _⟩).real {z | t ≤ |z|} ≤ 2 * exp(-t^2 / (2 * σ^2))`. -/
theorem gaussian_tail_bound {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real {z : ℝ | t ≤ |z|} ≤
      2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)) :=
  measureReal_abs_ge_le_of_hasLaw_gaussianReal ⟨measurable_id.aemeasurable, Measure.map_id⟩ hσ ht

/-! ### 2. Exact coordinate Gaussian law under fixed-schedule IVWE -/

private def actionMean {K J : ℕ} (s : Fin K → ℝ) : QueryAct K J → ℝ
  | .query k _ => s k
  | .abstain => 0

private noncomputable def actionVar {K J : ℕ} (σ : Fin K → Fin J → ℝ) : QueryAct K J → ℝ≥0
  | .query k j => NNReal.mk ((σ k j) ^ 2) (sq_nonneg _)
  | .abstain => 0

private lemma sum_filter_const {K J T : ℕ} {a : ℕ → QueryAct K J} {N : Fin K → Fin J → ℕ}
    {k : Fin K}
    (hcard : ∀ j : Fin J, (Finset.univ.filter fun i : Fin T ↦ a i.1 = QueryAct.query k j).card =
      N k j) (f : Fin J → ℝ) :
    (∑ i : Fin T, ∑ j : Fin J, if a i.1 = QueryAct.query k j then f j else 0) =
      ∑ j : Fin J, (N k j : ℝ) * f j := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [← hcard j, Finset.sum_ite, nsmul_eq_mul]

/-- Exact Gaussian law of the coordinate error `histIvweEstimator σ h k - s k` under fixed
schedule `N` and `gaussianScoreEnv s σ`. -/
theorem hasLaw_ivwe_coord_error {K J T : ℕ} (N : Fin K → Fin J → ℕ)
    (s : Fin K → ℝ) {σ : Fin K → Fin J → ℝ} (hσ : ∀ k j, 0 < σ k j) (k : Fin K)
    (hT : ∑ k' : Fin K, ∑ j : Fin J, N k' j ≤ T) (hpos : ∃ j : Fin J, 0 < N k j) :
    let Ik : ℝ := ∑ j : Fin J, (N k j : ℝ) / (σ k j) ^ 2
    HasLaw (fun h : Hist K J T ↦ histIvweEstimator σ h k - s k)
      (gaussianReal 0 (NNReal.mk Ik⁻¹ (inv_nonneg.mpr
        (Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))))
      (trajMeasure (ivweAlgorithm N σ T) (gaussianScoreEnv s σ)) := by
  intro Ik
  obtain ⟨j₀, hj₀⟩ := hpos
  have hIk_pos : 0 < Ik := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hj₀) (sq_pos_of_pos (hσ k j₀)))
    (Finset.single_le_sum (f := fun j ↦ (N k j : ℝ) / (σ k j) ^ 2)
      (fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Finset.mem_univ j₀))
  let a : ℕ → QueryAct K J := scheduledAction N
  let P₀ : Measure (Fin T → ℝ) :=
    Measure.pi fun i : Fin T ↦ obsKernel (gaussianScoreEnv s σ) (a i.1)
  have hind : iIndepFun (fun (i : Fin T) (x : Fin T → ℝ) ↦ x i) P₀ :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw_x : ∀ i : Fin T, HasLaw (fun x : Fin T → ℝ ↦ x i)
      (gaussianReal (actionMean s (a i.1)) (actionVar σ (a i.1))) P₀ := fun i ↦ by
    have hev : HasLaw (fun x : Fin T → ℝ ↦ x i) (obsKernel (gaussianScoreEnv s σ) (a i.1)) P₀ :=
      (MeasureTheory.measurePreserving_eval
        (fun j : Fin T ↦ obsKernel (gaussianScoreEnv s σ) (a j.1)) i).hasLaw
    cases ha : a i.1 with
    | query k' j' =>
        rw [ha, obsKernel_query, gaussianScoreEnv_apply] at hev
        simpa [ha, actionMean, actionVar, NNReal.mk] using hev
    | abstain =>
        rw [ha, obsKernel_abstain] at hev
        simpa [ha, actionMean, actionVar, gaussianReal_zero_var] using hev
  let w : Fin T → ℝ := fun i ↦ match a i.1 with
    | .query k' j' => if k' = k then Ik⁻¹ / (σ k j') ^ 2 else 0
    | .abstain => 0
  have hcomb :=
    PaperLib.ProbabilityTheory.iIndepFun.hasLaw_sum_const_mul_gaussianReal hind w hlaw_x
  have hcard : ∀ j : Fin J,
      (Finset.univ.filter fun i : Fin T ↦ a i.1 = QueryAct.query k j).card = N k j :=
    card_filter_scheduledAction_eq_query hT k
  have hsum_w : (fun x : Fin T → ℝ ↦ histIvweEstimator σ (fun i ↦ (a i.1, x i)) k - s k) =
      fun x : Fin T → ℝ ↦ ∑ i : Fin T, w i * x i - s k := by
    ext x; set h : Hist K J T := fun i ↦ (a i.1, x i)
    have hpc : ∀ j : Fin J, pullCount h k j = N k j := fun j ↦ by
      rw [pullCount_def]; exact hcard j
    have hmul_j : ∀ j : Fin J, (pullCount h k j : ℝ) * histPairMean h k j =
        ∑ i : Fin T, if a i.1 = QueryAct.query k j then x i else 0 := fun j ↦ by
      rw [hpc j, histPairMean_def, hpc j]
      by_cases hNj : N k j = 0
      · have hemp : ∀ i : Fin T, a i.1 ≠ QueryAct.query k j := fun i hi ↦ by
          have hpos_card :
              0 < (Finset.univ.filter fun t : Fin T ↦ a t.1 = QueryAct.query k j).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
          rw [hcard j, hNj] at hpos_card; omega
        simp [hNj, hemp]
      · simp only [hNj, ↓reduceIte, histPairSum_def]
        rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hNj)]
    change histIvweEstimator σ h k - s k = _
    rw [histIvweEstimator_apply, ivweCombine_def]; simp_rw [hmul_j, hpc]
    rw [show (∑ j : Fin J, (N k j : ℝ) / (σ k j) ^ 2)⁻¹ = Ik⁻¹ from rfl, Finset.mul_sum]
    simp_rw [Finset.sum_div, Finset.mul_sum]; rw [Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [w]; cases ha : a i.1 with
    | abstain => simp
    | query k' j' =>
        by_cases hk' : k' = k
        · subst hk'; rw [Finset.sum_eq_single j' (fun _ _ hj ↦ by simp [hj.symm])
            (fun h ↦ absurd (Finset.mem_univ _) h)]; simp; ring
        · simp [hk']
  have hmean : ∑ i : Fin T, w i * actionMean s (a i.1) = s k := by
    have hterm : ∀ i : Fin T, w i * actionMean s (a i.1) =
        ∑ j : Fin J, if a i.1 = QueryAct.query k j then Ik⁻¹ * s k / (σ k j) ^ 2 else 0 :=
      fun i ↦ by dsimp [w]; cases ha : a i.1 with
        | abstain => simp [actionMean]
        | query k' j' =>
            by_cases hk' : k' = k
            · subst hk'; rw [Finset.sum_eq_single j' (fun _ _ hj ↦ by simp [hj.symm])
                (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [actionMean]; ring
            · simp [hk']
    simp_rw [hterm, sum_filter_const hcard]
    rw [show ∑ j : Fin J, (N k j : ℝ) * (Ik⁻¹ * s k / (σ k j) ^ 2) = Ik⁻¹ * s k * Ik from by
      change _ = Ik⁻¹ * s k * ∑ j : Fin J, (N k j : ℝ) / (σ k j) ^ 2
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring]
    field_simp [hIk_pos.ne']
  have hvar : (∑ i : Fin T, NNReal.mk ((w i) ^ 2) (sq_nonneg _) * actionVar σ (a i.1)) =
      NNReal.mk Ik⁻¹ (inv_nonneg.mpr hIk_pos.le) := by
    apply NNReal.coe_injective; simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk]
    have hterm : ∀ i : Fin T, (w i) ^ 2 * (actionVar σ (a i.1) : ℝ) =
        ∑ j : Fin J, if a i.1 = QueryAct.query k j then Ik⁻¹ ^ 2 / (σ k j) ^ 2 else 0 :=
      fun i ↦ by
        dsimp [w]; cases ha : a i.1 with
        | abstain => simp [actionVar]
        | query k' j' =>
            by_cases hk' : k' = k
            · subst hk'; rw [Finset.sum_eq_single j' (fun _ _ hj ↦ by simp [hj.symm])
                (fun h ↦ absurd (Finset.mem_univ _) h)]
              simp only [↓reduceIte, actionVar, NNReal.coe_mk]
              field_simp [pow_ne_zero 2 (hσ k' j').ne']
            · simp [hk']
    simp_rw [hterm, sum_filter_const hcard]
    rw [show ∑ j : Fin J, (N k j : ℝ) * (Ik⁻¹ ^ 2 / (σ k j) ^ 2) = Ik⁻¹ ^ 2 * Ik from by
      change _ = Ik⁻¹ ^ 2 * ∑ j : Fin J, (N k j : ℝ) / (σ k j) ^ 2
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring]
    field_simp [hIk_pos.ne']
  have hsub := gaussianReal_sub_const hcomb (s k)
  rw [hmean, sub_self, hvar] at hsub
  have hmeas_err : Measurable fun h : Hist K J T ↦ histIvweEstimator σ h k - s k :=
    ((measurable_pi_apply k).comp (measurable_histIvweEstimator σ)).sub measurable_const
  have hemb : Measurable fun (x : Fin T → ℝ) (i : Fin T) ↦ (a i.1, x i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.prodMk (measurable_pi_apply i)
  refine ⟨hmeas_err.aemeasurable, ?_⟩
  rw [trajMeasure_ivweAlgorithm, Measure.map_map hmeas_err hemb]
  change Measure.map (fun x : Fin T → ℝ ↦ histIvweEstimator σ (fun i ↦ (a i.1, x i)) k - s k) P₀ =
    _
  rw [hsum_w]
  exact hsub.map_eq

/-! ### 3. Known-variance Gaussian upper bounds -/

private lemma pos_of_horacle {K J : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞}
    {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} {N : Fin K → Fin J → ℕ} {B : ℝ}
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j)
    (horacle : ∀ k j, c j * (N k j : ℝ) / B = oracleAlloc p σ c k j) :
    ∀ k : Fin K, ∃ j : Fin J, 0 < N k j := fun k ↦ by
  have hden : 0 < ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p) :=
    Finset.sum_pos (fun k' _ ↦ Real.rpow_pos_of_pos (minCostVar_pos hσ hc k') _)
      Finset.univ_nonempty
  refine ⟨optimalJudge σ c k, ?_⟩; by_contra h0
  have hval := horacle k (optimalJudge σ c k)
  simp only [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, mul_zero, zero_div, oracleAlloc_apply,
    ↓reduceIte] at hval
  linarith [div_pos (Real.rpow_pos_of_pos (minCostVar_pos hσ hc k) (allocExp p)) hden]

/-- **Proposition F.2 (`\label{prop:upper-bound-gaussian}`, fixed allocation)**: under Gaussian
scores, for any integer pull allocation `N` within budget `B` that assigns at least one pull per
query over horizon `T ≥ ∑_{k,j} N_{k,j}`, **IVWE** is `(B, δ, ℓ_p)`-budget efficient with error rate
`√(2 * 𝒜_p(ω; σ, c) * log(2K / δ) / B)` where `ω_{k,j} = c_j N_{k,j} / B`. -/
theorem ivwe_gaussian_budgetEfficient {K J T : ℕ} [NeZero K] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : Fin K → ℝ) {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} {N : Fin K → Fin J → ℕ}
    {B δ : ℝ} (hB : 0 < B) (hδ : δ ∈ Ioo 0 1) (hσ : ∀ k j, 0 < σ k j)
    (hc : ∀ j, 0 < c j) (hcost : ∑ j : Fin J, c j * ∑ k : Fin K, (N k j : ℝ) ≤ B)
    (hpos : ∀ k : Fin K, ∃ j : Fin J, 0 < N k j)
    (hT : ∑ k : Fin K, ∑ j : Fin J, N k j ≤ T) :
    IsGaussianBudgetEfficient (ivweAlgorithm N σ T) s σ c p B δ
      (√(2 * allocObjective p σ c (budgetWeights c B N) * Real.log (2 * K / δ) / B)) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hlog_pos : 0 < Real.log (2 * (K : ℝ) / δ) := log_mul_pos_of_Ioo (by norm_num) hδ
  let μ := trajMeasure (ivweAlgorithm N σ T) (gaussianScoreEnv s σ)
  let ω := budgetWeights c B N
  let ε := √(2 * allocObjective p σ c ω * Real.log (2 * (K : ℝ) / δ) / B)
  have hpair : Measurable fun h : Hist K J T ↦ (h, histIvweEstimator σ h) :=
    measurable_id.prodMk (measurable_histIvweEstimator σ)
  rw [isGaussianBudgetEfficient_iff, isEnvBudgetEfficient_iff]
  refine ⟨?_, ?_⟩
  · let Ik : Fin K → ℝ := fun k ↦ ∑ j : Fin J, (N k j : ℝ) / (σ k j) ^ 2
    have hIk_eq : ∀ k : Fin K, Ik k = B * queryInfo σ c ω k := fun k ↦ by
      dsimp [Ik, ω]; rw [queryInfo_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [budgetWeights_apply]; field_simp [hB.ne', (hc j).ne']
    have hIk_pos : ∀ k : Fin K, 0 < Ik k := fun k ↦ by
      obtain ⟨j₀, hj₀⟩ := hpos k
      exact lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hj₀) (sq_pos_of_pos (hσ k j₀)))
        (Finset.single_le_sum (f := fun j ↦ (N k j : ℝ) / (σ k j) ^ 2)
          (fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Finset.mem_univ j₀))
    let τ : Fin K → ℝ := fun k ↦ √(2 * Real.log (2 * (K : ℝ) / δ)) * (Ik k) ^ (-(1 / 2 : ℝ))
    have hnorm_le : ∀ h : Hist K J T, (∀ k, |histIvweEstimator σ h k - s k| ≤ τ k) →
        ‖WithLp.toLp p (histIvweEstimator σ h - s)‖ ≤ ε := fun h hh ↦ by
      have h1 := piLp_norm_mono (p := p) hh
      have hτ_rw : τ = fun k ↦
          (√(2 * Real.log (2 * (K : ℝ) / δ)) / √B) * (queryInfo σ c ω k) ^ (-(1 / 2 : ℝ)) := by
        ext k
        have hqi_pos : 0 < queryInfo σ c ω k := pos_of_mul_pos_right (hIk_eq k ▸ hIk_pos k) hB.le
        dsimp [τ]; rw [hIk_eq k, Real.mul_rpow hB.le hqi_pos.le, Real.rpow_neg hB.le,
          ← Real.sqrt_eq_rpow]; ring
      rw [hτ_rw, piLp_norm_const_mul (by positivity)] at h1
      refine h1.trans_eq ?_; dsimp [ε]; rw [allocObjective_def]
      calc (√(2 * Real.log (2 * (K : ℝ) / δ)) / √B) *
            ‖WithLp.toLp p fun k ↦ queryInfo σ c ω k ^ (-(1 / 2 : ℝ))‖
          = √(2 * Real.log (2 * (K : ℝ) / δ) / B) *
              √(‖WithLp.toLp p fun k ↦ queryInfo σ c ω k ^ (-(1 / 2 : ℝ))‖ ^ 2) := by
              rw [Real.sqrt_div (by positivity), Real.sqrt_sq (norm_nonneg _)]
        _ = √(2 * ‖WithLp.toLp p fun k ↦ queryInfo σ c ω k ^ (-(1 / 2 : ℝ))‖ ^ 2 *
              Real.log (2 * (K : ℝ) / δ) / B) := by
              rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    let E : Set (Hist K J T) := {h | ‖WithLp.toLp p (histIvweEstimator σ h - s)‖ ≤ ε}
    have hE_meas : MeasurableSet E :=
      measurableSet_le ((measurable_piLp_norm p).comp
        ((measurable_histIvweEstimator σ).sub measurable_const)) measurable_const
    have hrun_eq : (runMeasure (ivweAlgorithm N σ T) (gaussianScoreEnv s σ)).real
        {q | ‖WithLp.toLp p (q.2 - s)‖ ≤ ε} = μ.real E := by
      have hS : MeasurableSet {q : Hist K J T × (Fin K → ℝ) | ‖WithLp.toLp p (q.2 - s)‖ ≤ ε} :=
        measurableSet_le ((measurable_piLp_norm p).comp (measurable_snd.sub measurable_const))
          measurable_const
      rw [runMeasure_def, ivweAlgorithm_estimator,
        Measure.compProd_deterministic (measurable_histIvweEstimator σ),
        map_measureReal_apply hpair hS]; rfl
    rw [hrun_eq]
    have hcompl_sub : Eᶜ ⊆ ⋃ k : Fin K, {h : Hist K J T | τ k ≤ |histIvweEstimator σ h k - s k|} :=
      fun h hh ↦ by
        simp only [E, mem_compl_iff, mem_ofPred_eq, not_le] at hh
        by_contra hall; simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hall
        exact hh.not_ge (hnorm_le h fun k ↦ (hall k).le)
    have htail_k : ∀ k : Fin K,
        μ.real {h : Hist K J T | τ k ≤ |histIvweEstimator σ h k - s k|} ≤ δ / K := fun k ↦ by
      have hlaw := hasLaw_ivwe_coord_error N s hσ k hT (hpos k)
      dsimp only at hlaw
      let σk : ℝ := (Ik k) ^ (-(1 / 2 : ℝ))
      have hσk_pos : 0 < σk := Real.rpow_pos_of_pos (hIk_pos k) _
      have hσk_sq : σk ^ 2 = (Ik k)⁻¹ := by
        dsimp [σk]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hIk_pos k).le]
        norm_num; rw [Real.rpow_neg_one]
      have hvar_eq : (⟨σk ^ 2, sq_nonneg σk⟩ : ℝ≥0) =
          ⟨(Ik k)⁻¹, inv_nonneg.mpr (hIk_pos k).le⟩ := NNReal.coe_injective hσk_sq
      have hlaw' : HasLaw (fun h : Hist K J T ↦ histIvweEstimator σ h k - s k)
          (gaussianReal 0 ⟨σk ^ 2, sq_nonneg σk⟩) μ := by
        rw [hvar_eq]; exact hlaw
      refine (measureReal_abs_ge_le_of_hasLaw_gaussianReal hlaw' hσk_pos
        (by dsimp [τ]; positivity)).trans_eq ?_
      have hexp : -(τ k) ^ 2 / (2 * σk ^ 2) = -Real.log (2 * (K : ℝ) / δ) := by
        change -(√(2 * Real.log (2 * (K : ℝ) / δ)) * σk) ^ 2 / (2 * σk ^ 2) = _
        rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hσk_pos.ne']
      rw [hexp, Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ.1)]
      field_simp [hK_pos.ne', hδ.1.ne']
    have hcompl_le : μ.real Eᶜ ≤ δ :=
      (measureReal_mono hcompl_sub).trans <| (measureReal_iUnion_fintype_le _).trans <|
        (Finset.sum_le_sum fun k _ ↦ htail_k k).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hK_pos.ne'])
    have hsum := measureReal_add_measureReal_compl hE_meas (μ := μ)
    rw [probReal_univ] at hsum; linarith
  · filter_upwards [ae_totalCost_ivweAlgorithm (σ_proxy := σ)
      (ν := gaussianScoreEnv s σ) (c := c) hT] with q hq
    exact hq.trans_le hcost

/-- **Proposition F.2 (`\label{prop:upper-bound-gaussian}`, optimal allocation)**: when the integer
pull matrix `N` realizes the oracle budget shares `c_j N_{k,j} / B = ω*_{k,j}` over horizon
`T ≥ ∑_{k,j} N_{k,j}`, **IVWE** achieves error rate `√(2 * 𝒜_p*(σ, c) * log(2K / δ) / B)`. -/
theorem ivwe_gaussian_optimalAlloc_budgetEfficient {K J T : ℕ} [NeZero K] [NeZero J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (s : Fin K → ℝ) {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {N : Fin K → Fin J → ℕ} {B δ : ℝ} (hB : 0 < B) (hδ : δ ∈ Ioo 0 1)
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j)
    (horacle : ∀ k j, c j * (N k j : ℝ) / B = oracleAlloc p σ c k j)
    (hT : ∑ k : Fin K, ∑ j : Fin J, N k j ≤ T) :
    IsGaussianBudgetEfficient (ivweAlgorithm N σ T) s σ c p B δ
      (√(2 * optimalAllocObj p σ c * Real.log (2 * K / δ) / B)) := by
  have hbw : budgetWeights c B N = oracleAlloc p σ c :=
    funext fun k ↦ funext fun j ↦ by rw [budgetWeights_apply, horacle k j]
  have hcost : ∑ j : Fin J, c j * ∑ k : Fin K, (N k j : ℝ) ≤ B := by
    have h1 : ∀ k j, c j * (N k j : ℝ) = B * oracleAlloc p σ c k j := fun k j ↦ by
      have := horacle k j; field_simp [hB.ne'] at this; linarith
    have hsum1 : ∑ k : Fin K, ∑ j : Fin J, oracleAlloc p σ c k j = 1 :=
      (mem_allocSimplex_iff.mp (oracleAlloc_mem_allocSimplex p hσ hc)).2
    refine le_of_eq ?_
    calc ∑ j : Fin J, c j * ∑ k : Fin K, (N k j : ℝ)
        = ∑ k : Fin K, ∑ j : Fin J, c j * (N k j : ℝ) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = B * ∑ k : Fin K, ∑ j : Fin J, oracleAlloc p σ c k j := by simp_rw [h1, ← Finset.mul_sum]
      _ = B := by rw [hsum1, mul_one]
  have hmain := ivwe_gaussian_budgetEfficient (p := p) s hB hδ hσ hc hcost
    (pos_of_horacle hσ hc horacle) hT
  rwa [hbw, allocObjective_oracleAlloc hσ hc] at hmain

/-! ### 4. Known-variance in-expectation `L^p` upper bound (`thm:in-exp-upper-bound-known`) -/

/-- Absolute `p`-th moment constant `m_p = (𝔼[|Z|^p])^{1/p}` for `Z ~ 𝒩(0, 1)`
(`906Gaussian.tex:123`). -/
noncomputable def gaussianMomentConst (p : ℝ) : ℝ :=
  (ProbabilityTheory.stdGaussianAbsMoment p) ^ (1 / p)

lemma gaussianMomentConst_def (p : ℝ) :
    gaussianMomentConst p = (ProbabilityTheory.stdGaussianAbsMoment p) ^ (1 / p) := by rfl

/-- Closed-form Gamma representation `m_p = √2 * (Γ((p + 1)/2) / √π)^{1/p}` for `0 < p`
(`906Gaussian.tex:123`). -/
theorem gaussianMomentConst_eq_gamma {p : ℝ} (hp : 0 < p) :
    gaussianMomentConst p = √2 * (Real.Gamma ((p + 1) / 2) / √Real.pi) ^ (1 / p) := by
  rw [gaussianMomentConst_def, ProbabilityTheory.stdGaussianAbsMoment_eq_gamma hp.le]
  have hΓ : 0 < Real.Gamma ((p + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [show 2 ^ (p / 2) * Real.Gamma ((p + 1) / 2) / √Real.pi =
      2 ^ (p / 2) * (Real.Gamma ((p + 1) / 2) / √Real.pi) by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
    show (p / 2) * (1 / p) = 1 / 2 by field_simp [hp.ne'], ← Real.sqrt_eq_rpow]

/-- Exact `L^p` in-expectation risk identity for **IVWE** under Gaussian scores
(`906Gaussian.tex:143`): for `1 ≤ p < ∞` (`r = p.toReal`) and any integer allocation `N` with at
least one pull per query over horizon `T ≥ ∑_{k,j} N_{k,j}`,
`(𝔼[‖ŝ - s‖_p^r])^{1/r} = m_r * √(𝒜_p(ω; σ, c) / B)`. -/
theorem ivwe_gaussian_lp_moment_eq {K J T : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (s : Fin K → ℝ) {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {N : Fin K → Fin J → ℕ} {B : ℝ} (hB : 0 < B) (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j)
    (hpos : ∀ k : Fin K, ∃ j : Fin J, 0 < N k j)
    (hT : ∑ k : Fin K, ∑ j : Fin J, N k j ≤ T) :
    (∫ ω, ‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal
        ∂runMeasure (ivweAlgorithm N σ T) (gaussianScoreEnv s σ)) ^ (1 / p.toReal) =
      gaussianMomentConst p.toReal * √(allocObjective p σ c (budgetWeights c B N) / B) := by
  have hr_pos : 0 < p.toReal :=
    zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p))
  let μ := trajMeasure (ivweAlgorithm N σ T) (gaussianScoreEnv s σ)
  let Ik : Fin K → ℝ := fun k ↦ ∑ j : Fin J, (N k j : ℝ) / (σ k j) ^ 2
  have hIk_pos : ∀ k : Fin K, 0 < Ik k := fun k ↦ by
    obtain ⟨j₀, hj₀⟩ := hpos k
    exact lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hj₀) (sq_pos_of_pos (hσ k j₀)))
      (Finset.single_le_sum (f := fun j ↦ (N k j : ℝ) / (σ k j) ^ 2)
        (fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Finset.mem_univ j₀))
  have hIk_eq : ∀ k : Fin K, Ik k = B * queryInfo σ c (budgetWeights c B N) k := fun k ↦ by
    dsimp [Ik]; rw [queryInfo_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [budgetWeights_apply]; field_simp [hB.ne', (hc j).ne']
  have hcoord_int : ∀ k : Fin K,
      Integrable (fun h : Hist K J T ↦ |histIvweEstimator σ h k - s k| ^ p.toReal) μ ∧
        ∫ h, |histIvweEstimator σ h k - s k| ^ p.toReal ∂μ =
          (Ik k) ^ (-(p.toReal / 2)) * ProbabilityTheory.stdGaussianAbsMoment p.toReal :=
    fun k ↦ by
      have hlaw := hasLaw_ivwe_coord_error N s hσ k hT (hpos k)
      dsimp only at hlaw
      let vk : ℝ≥0 := ⟨(Ik k)⁻¹, inv_nonneg.mpr (hIk_pos k).le⟩
      change HasLaw (fun h : Hist K J T ↦ histIvweEstimator σ h k - s k) (gaussianReal 0 vk) μ
        at hlaw
      have hint_g := ProbabilityTheory.integrable_rpow_abs_gaussianReal 0 vk hr_pos.le
      rw [← hlaw.map_eq] at hint_g
      refine ⟨(integrable_map_measure (by fun_prop) hlaw.aemeasurable).mp hint_g, ?_⟩
      rw [show ∫ h, |histIvweEstimator σ h k - s k| ^ p.toReal ∂μ =
          ∫ z, |z| ^ p.toReal ∂(gaussianReal 0 vk) by
        rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)],
        ProbabilityTheory.integral_rpow_abs_gaussianReal vk hr_pos.le]
      congr 1; change ((Ik k)⁻¹) ^ (p.toReal / 2) = (Ik k) ^ (-(p.toReal / 2))
      rw [Real.inv_rpow (hIk_pos k).le, Real.rpow_neg (hIk_pos k).le]
  have hnorm_pow : ∀ v : Fin K → ℝ, ‖WithLp.toLp p v‖ ^ p.toReal = ∑ k : Fin K, |v k| ^ p.toReal :=
    fun v ↦ by
      rw [PiLp.norm_eq_sum hr_pos, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
        one_div_mul_cancel hr_pos.ne', Real.rpow_one]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs]
  have hmeas_f : Measurable fun ω : Hist K J T × (Fin K → ℝ) ↦
      ‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal :=
    ((measurable_piLp_norm p).comp (measurable_snd.sub measurable_const)).pow_const p.toReal
  have hpair : Measurable fun h : Hist K J T ↦ (h, histIvweEstimator σ h) :=
    measurable_id.prodMk (measurable_histIvweEstimator σ)
  have hrun_int : ∫ ω, ‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal
        ∂runMeasure (ivweAlgorithm N σ T) (gaussianScoreEnv s σ) =
      ProbabilityTheory.stdGaussianAbsMoment p.toReal *
        ∑ k : Fin K, (Ik k) ^ (-(p.toReal / 2)) := by
    rw [runMeasure_def, ivweAlgorithm_estimator,
      Measure.compProd_deterministic (measurable_histIvweEstimator σ),
      integral_map hpair.aemeasurable hmeas_f.aestronglyMeasurable]
    simp_rw [hnorm_pow, Pi.sub_apply]
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hcoord_int k).1]
    simp_rw [fun k ↦ (hcoord_int k).2, ← Finset.sum_mul, mul_comm]
  rw [hrun_int, Real.mul_rpow (ProbabilityTheory.stdGaussianAbsMoment_pos hr_pos.le).le
    (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hIk_pos k).le _), ← gaussianMomentConst_def]
  congr 1
  have hsum_rw : (∑ k : Fin K, (Ik k) ^ (-(p.toReal / 2))) =
      B ^ (-(p.toReal / 2)) *
        ∑ k : Fin K, ‖(queryInfo σ c (budgetWeights c B N) k) ^ (-(1 / 2 : ℝ))‖ ^ p.toReal := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hqi_pos : 0 < queryInfo σ c (budgetWeights c B N) k :=
      pos_of_mul_pos_right (hIk_eq k ▸ hIk_pos k) hB.le
    rw [hIk_eq k, Real.mul_rpow hB.le hqi_pos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hqi_pos.le _), ← Real.rpow_mul hqi_pos.le]
    congr 2; ring
  rw [hsum_rw, Real.mul_rpow (Real.rpow_nonneg hB.le _) (Finset.sum_nonneg fun _ _ ↦ by positivity),
    ← Real.rpow_mul hB.le, show -(p.toReal / 2) * (1 / p.toReal) = -(1 / 2 : ℝ) by
      field_simp [hr_pos.ne'],
    Real.rpow_neg hB.le, ← Real.sqrt_eq_rpow, allocObjective_def, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), PiLp.norm_eq_sum hr_pos]
  ring

/-- **Theorem F.7 (`\label{thm:in-exp-upper-bound-known}`, exact oracle allocation)**: for
`1 ≤ p < ∞` (`r = p.toReal`), whenever an integer pull matrix `N` realizes the oracle allocation
`c_j N_{k,j} / B = ω*_{k,j}` over horizon `T ≥ ∑_{k,j} N_{k,j}`, **IVWE** achieves
`(𝔼[‖ŝ - s‖_p^r])^{1/r} ≤ m_r * √(𝒜_p*(σ, c) / B)`. -/
theorem ivwe_gaussian_optimalAlloc_lp_moment_le {K J T : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (s : Fin K → ℝ) {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {N : Fin K → Fin J → ℕ} {B : ℝ} (hB : 0 < B) (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j)
    (horacle : ∀ k j, c j * (N k j : ℝ) / B = oracleAlloc p σ c k j)
    (hT : ∑ k : Fin K, ∑ j : Fin J, N k j ≤ T) :
    (∫ ω, ‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal
        ∂runMeasure (ivweAlgorithm N σ T) (gaussianScoreEnv s σ)) ^ (1 / p.toReal) ≤
      gaussianMomentConst p.toReal * √(optimalAllocObj p σ c / B) := by
  have hbw : budgetWeights c B N = oracleAlloc p σ c :=
    funext fun k ↦ funext fun j ↦ by rw [budgetWeights_apply, horacle k j]
  have heq := ivwe_gaussian_lp_moment_eq hp s hB hσ hc (pos_of_horacle hσ hc horacle) hT
  rw [hbw, allocObjective_oracleAlloc hσ hc] at heq; exact heq.le

/-- **Floor-rounded finite-budget repair of Theorem F.7**:
for integer pull counts `N k j = ⌊B * ω*_{k,j} / c_j⌋₊` with `1 ≤ p < ∞`, whenever
`(1 - η) * (B * ω*_{k,j*(k)} / c_{j*(k)}) ≤ N k (j*(k))` (`η ∈ [0, 1/2]`) for all `k`,
`(𝔼[‖ŝ - s‖_p^r])^{1/r} ≤ (1 + η) * m_r * √(𝒜_p*(σ, c) / B)`. -/
theorem ivwe_gaussian_floorOptimalAlloc_lp_moment_le {K J T : ℕ} [NeZero K] [NeZero J]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (s : Fin K → ℝ) {σ : Fin K → Fin J → ℝ}
    {c : Fin J → ℝ} {B η : ℝ} (hB : 0 < B) (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j)
    (hη : η ∈ Icc (0 : ℝ) (1 / 2))
    (hfloor : ∀ k : Fin K,
      (1 - η) * (B * oracleAlloc p σ c k (optimalJudge σ c k) / c (optimalJudge σ c k)) ≤
        (phaseTwoPulls p c B σ k (optimalJudge σ c k) : ℝ))
    (hT : ∑ k : Fin K, ∑ j : Fin J, phaseTwoPulls p c B σ k j ≤ T) :
    (∫ ω, ‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal
        ∂runMeasure (ivweAlgorithm (phaseTwoPulls p c B σ) σ T) (gaussianScoreEnv s σ)) ^
          (1 / p.toReal) ≤
      (1 + η) * gaussianMomentConst p.toReal * √(optimalAllocObj p σ c / B) := by
  let N := phaseTwoPulls p c B σ
  have h1η : 0 < 1 - η := by linarith [hη.2]
  have hden_pos : 0 < ∑ k' : Fin K, (minCostVar σ c k') ^ (allocExp p) :=
    Finset.sum_pos (fun k' _ ↦ Real.rpow_pos_of_pos (minCostVar_pos hσ hc k') _)
      Finset.univ_nonempty
  have hpos : ∀ k : Fin K, ∃ j : Fin J, 0 < N k j := fun k ↦ by
    refine ⟨optimalJudge σ c k, ?_⟩
    have hω_pos : 0 < oracleAlloc p σ c k (optimalJudge σ c k) := by
      simp only [oracleAlloc_apply, ↓reduceIte]
      exact div_pos (Real.rpow_pos_of_pos (minCostVar_pos hσ hc k) _) hden_pos
    exact_mod_cast lt_of_lt_of_le (mul_pos h1η (div_pos (mul_pos hB hω_pos) (hc _))) (hfloor k)
  rw [ivwe_gaussian_lp_moment_eq hp s hB hσ hc hpos hT]
  have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hmp_nn : 0 ≤ gaussianMomentConst p.toReal := by
    rw [gaussianMomentConst_def]
    exact Real.rpow_nonneg (ProbabilityTheory.stdGaussianAbsMoment_pos (by linarith)).le _
  have hqi_ge : ∀ k : Fin K,
      (1 - η) * queryInfo σ c (oracleAlloc p σ c) k ≤ queryInfo σ c (budgetWeights c B N) k :=
    fun k ↦ by
      rw [queryInfo_def, queryInfo_def, Finset.sum_eq_single (optimalJudge σ c k),
        Finset.sum_eq_single (optimalJudge σ c k)]
      · rw [budgetWeights_apply]
        have hmul : (1 - η) * oracleAlloc p σ c k (optimalJudge σ c k) ≤
            c (optimalJudge σ c k) * (N k (optimalJudge σ c k) : ℝ) / B := by
          rw [le_div_iff₀ hB]
          have h1 := mul_le_mul_of_nonneg_left (hfloor k) (hc (optimalJudge σ c k)).le
          have hEq : c (optimalJudge σ c k) *
              ((1 - η) * (B * oracleAlloc p σ c k (optimalJudge σ c k) /
                c (optimalJudge σ c k))) =
              (1 - η) * oracleAlloc p σ c k (optimalJudge σ c k) * B := by
            field_simp [(hc _).ne']
          linarith
        exact ((div_le_div_iff_of_pos_right (mul_pos (hc _) (sq_pos_of_pos (hσ k _)))).mpr
          hmul).trans_eq' (by ring)
      · intro j _ hj; simp [budgetWeights_apply, N, phaseTwoPulls_apply, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj; simp [oracleAlloc_apply, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hobj_le : √(allocObjective p σ c (budgetWeights c B N) / B) ≤
      (1 + η) * √(optimalAllocObj p σ c / B) := by
    rw [← allocObjective_oracleAlloc (p := p) hσ hc,
      allocObjective_def, allocObjective_def, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have hnorm :
        ‖WithLp.toLp p (fun k ↦ (queryInfo σ c (budgetWeights c B N) k) ^ (-(1 / 2 : ℝ)))‖ ≤
          (1 + η) *
            ‖WithLp.toLp p (fun k ↦ (queryInfo σ c (oracleAlloc p σ c) k) ^ (-(1 / 2 : ℝ)))‖ := by
      rw [← piLp_norm_const_mul (by linarith [hη.1])]
      refine piLp_norm_mono fun k ↦ ?_
      have hqi_or_pos : 0 < queryInfo σ c (oracleAlloc p σ c) k :=
        queryInfo_oracleAlloc_pos p hσ hc k
      have hqi_bw_pos : 0 < queryInfo σ c (budgetWeights c B N) k :=
        lt_of_lt_of_le (mul_pos h1η hqi_or_pos) (hqi_ge k)
      rw [abs_of_nonneg (Real.rpow_nonneg hqi_bw_pos.le _)]
      calc (queryInfo σ c (budgetWeights c B N) k) ^ (-(1 / 2 : ℝ))
          ≤ ((1 - η) * queryInfo σ c (oracleAlloc p σ c) k) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos h1η hqi_or_pos) (hqi_ge k) (by norm_num)
        _ = (1 - η) ^ (-(1 / 2 : ℝ)) * (queryInfo σ c (oracleAlloc p σ c) k) ^ (-(1 / 2 : ℝ)) :=
            Real.mul_rpow h1η.le hqi_or_pos.le
        _ ≤ (1 + η) * (queryInfo σ c (oracleAlloc p σ c) k) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (rpow_neg_half_one_sub_le hη)
              (Real.rpow_nonneg hqi_or_pos.le _)
    calc ‖WithLp.toLp p (fun k ↦ (queryInfo σ c (budgetWeights c B N) k) ^ (-(1 / 2 : ℝ)))‖ / √B
        ≤ ((1 + η) * ‖WithLp.toLp p (fun k ↦
            (queryInfo σ c (oracleAlloc p σ c) k) ^ (-(1 / 2 : ℝ)))‖) / √B :=
          div_le_div_of_nonneg_right hnorm (Real.sqrt_nonneg B)
      _ = (1 + η) * (‖WithLp.toLp p (fun k ↦
            (queryInfo σ c (oracleAlloc p σ c) k) ^ (-(1 / 2 : ℝ)))‖ / √B) := by ring
  calc gaussianMomentConst p.toReal * √(allocObjective p σ c (budgetWeights c B N) / B)
      ≤ gaussianMomentConst p.toReal * ((1 + η) * √(optimalAllocObj p σ c / B)) :=
        mul_le_mul_of_nonneg_left hobj_le hmp_nn
    _ = (1 + η) * gaussianMomentConst p.toReal * √(optimalAllocObj p σ c / B) := by ring

/-- **Counterexample for Theorem F.7**: at
`K = 2, J = 1, p = 2, B = 3, c = 1, σ = 1`, the continuous optimum is `𝒜_2*(σ, c) = 4` giving
target risk `m_2 * √(4 / 3) = √(4 / 3)`, yet for every `s : Fin K → ℝ` and every budget-feasible
non-degenerate integer allocation `N` (`∀ k, ∃ j, 0 < N k j`, so the **IVWE** denominator in
`906Gaussian.tex:21` is non-zero; thus `(N 0 0, N 1 0) ∈ {(1, 1), (1, 2), (2, 1)}`) over any
horizon `T ≥ N 0 0 + N 1 0`, the exact `L^2` **IVWE** risk strictly exceeds `√(4 / 3)`. -/
theorem ivwe_gaussian_noninteger_counterexample :
    let K : ℕ := 2
    let J : ℕ := 1
    let p : ℝ≥0∞ := 2
    let B : ℝ := 3
    let c : Fin J → ℝ := fun _ ↦ 1
    let σ : Fin K → Fin J → ℝ := fun _ _ ↦ 1
    optimalAllocObj p σ c = 4 ∧
      gaussianMomentConst p.toReal = 1 ∧
      ∀ (s : Fin K → ℝ) (N : Fin K → Fin J → ℕ) (T : ℕ),
        (∀ k : Fin K, ∃ j : Fin J, 0 < N k j) →
        (∑ j : Fin J, c j * ∑ k : Fin K, (N k j : ℝ) ≤ B) →
        (∑ k : Fin K, ∑ j : Fin J, N k j ≤ T) →
        gaussianMomentConst p.toReal * √(optimalAllocObj p σ c / B) <
          (∫ ω, ‖WithLp.toLp p (ω.2 - s)‖ ^ p.toReal
            ∂runMeasure (ivweAlgorithm N σ T) (gaussianScoreEnv s σ)) ^ (1 / p.toReal) := by
  intro K J p B c σ
  have hopt : optimalAllocObj p σ c = 4 := by
    have hα : allocExp p = 1 / 2 := by norm_num [allocExp_def, p]
    have hm : ∀ k : Fin K, minCostVar σ c k = 1 := fun k ↦ by
      simp [minCostVar_def, σ, c]
    rw [optimalAllocObj_def, hα]; simp_rw [hm]; norm_num [K]
  have hm2 : gaussianMomentConst p.toReal = 1 := by
    have hp2 : p.toReal = 2 := by norm_num [p]
    rw [hp2, gaussianMomentConst_eq_gamma zero_lt_two]
    have hΓ : Real.Gamma ((2 + 1) / 2) = √Real.pi / 2 := by
      rw [show ((2 + 1) / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
    rw [hΓ, div_div, mul_comm 2 (√Real.pi), ← div_div,
      div_self (Real.sqrt_pos.mpr Real.pi_pos).ne', ← Real.sqrt_eq_rpow,
      ← Real.sqrt_mul zero_le_two]
    norm_num
  refine ⟨hopt, hm2, fun s N T hpos hcost hT ↦ ?_⟩
  rw [hopt, hm2, one_mul]
  have hN0 : 0 < N 0 0 := (hpos 0).elim fun j hj ↦ by fin_cases j; exact hj
  have hN1 : 0 < N 1 0 := (hpos 1).elim fun j hj ↦ by fin_cases j; exact hj
  have hsum_le : N 0 0 + N 1 0 ≤ 3 := by
    have h1 : ((N 0 0 + N 1 0 : ℕ) : ℝ) ≤ 3 := by
      simpa [K, J, c, B, Fin.sum_univ_two] using hcost
    exact_mod_cast h1
  have hm_eq := ivwe_gaussian_lp_moment_eq (p := p) (B := B) (by norm_num [p]) s
    (by norm_num [B]) (fun _ _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) hpos hT
  rw [hm_eq, hm2, one_mul]
  have halloc : allocObjective p σ c (budgetWeights c B N) / B =
      (N 0 0 : ℝ)⁻¹ + (N 1 0 : ℝ)⁻¹ := by
    rw [allocObjective_def]
    change ‖WithLp.toLp 2 (fun k : Fin K ↦
      (queryInfo σ c (budgetWeights c B N) k) ^ (-(1 / 2 : ℝ)))‖ ^ 2 / B = _
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hqi : ∀ k : Fin K, (queryInfo σ c (budgetWeights c B N) k) ^ (-(1 / 2 : ℝ)) =
        √(3 / (N k 0 : ℝ)) := fun k ↦ by
      have hNk : (0 : ℝ) < (N k 0 : ℝ) := by
        fin_cases k
        · exact Nat.cast_pos.mpr hN0
        · exact Nat.cast_pos.mpr hN1
      rw [queryInfo_def, Fin.sum_univ_one, budgetWeights_apply]
      have h1 : c 0 * (N k 0 : ℝ) / B / (c 0 * (σ k 0) ^ 2) = (N k 0 : ℝ) / 3 := by
        simp [c, σ, B]
      rw [h1, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_div (Nat.cast_nonneg _), inv_div, Real.sqrt_div (by positivity)]
    dsimp only [K]
    change (∑ k : Fin 2,
      ‖(queryInfo σ c (budgetWeights c B N) k) ^ (-(1 / 2 : ℝ))‖ ^ 2) / B = _
    simp_rw [Fin.sum_univ_two, hqi, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    dsimp [B]; ring
  rw [halloc]; refine Real.sqrt_lt_sqrt (by norm_num) ?_
  have hcases : (N 0 0 = 1 ∧ N 1 0 = 1) ∨ (N 0 0 = 1 ∧ N 1 0 = 2) ∨ (N 0 0 = 2 ∧ N 1 0 = 1) := by
    omega
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> norm_num [h0, h1]

end Papers.arxiv_2605_23362
