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

public import Papers.arxiv_2605_23362.KnownUpper
public import Papers.arxiv_2605_23362.UnknownUpper
public import Papers.arxiv_2605_23362.LowerWhp
public import Papers.arxiv_2605_23362.LowerInExp
public import Papers.arxiv_2605_23362.GaussianEstUpper
public import Papers.arxiv_2605_23362.GaussianLowerWhp
public import Papers.arxiv_2605_23362.GaussianPosteriorLower
public import Papers.arxiv_2605_23362.GaussianVanTreesLower

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

Concrete `K = 2, J = 2` witnesses demonstrating joint satisfiability of the standing and local
hypotheses for the main upper bounds, lower bounds, and repaired results of `arXiv:2605.23362v1`
under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_23362

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

/-- Non-degenerate range upper bound `R = 2`. -/
noncomputable def witnessR : ℝ := 2

/-- Non-degenerate `K = 2` ground-truth mean vector `s₀ = ![1 / 2, 3 / 2]`. -/
noncomputable def witnessS0 : Fin 2 → ℝ := ![1 / 2, 3 / 2]

/-- Non-degenerate `2 × 2` standard-deviation profile `σ = ![![1 / 4, 1 / 3], ![1 / 5, 1 / 4]]`. -/
noncomputable def witnessSigma : Fin 2 → Fin 2 → ℝ := ![![1 / 4, 1 / 3], ![1 / 5, 1 / 4]]

/-- Non-degenerate `J = 2` judge cost vector `c = ![1, 2]`. -/
noncomputable def witnessC : Fin 2 → ℝ := ![1, 2]

/-- Symmetric two-point bounded score environment `(1/2) • δ_{s_k - σ_{k,j}} +
(1/2) • δ_{s_k + σ_{k,j}}` on `K = 2, J = 2`. -/
noncomputable def symmTwoPointEnv (s : Fin 2 → ℝ) (k j : Fin 2) : Measure ℝ :=
  (2⁻¹ : ℝ≥0) • Measure.dirac (s k - witnessSigma k j) +
    (2⁻¹ : ℝ≥0) • Measure.dirac (s k + witnessSigma k j)

lemma witnessSigma_pos (k j : Fin 2) : 0 < witnessSigma k j := by
  fin_cases k <;> fin_cases j <;> norm_num [witnessSigma]

lemma witnessSigma_le_one_third (k j : Fin 2) : witnessSigma k j ≤ 1 / 3 := by
  fin_cases k <;> fin_cases j <;> norm_num [witnessSigma]

lemma witnessC_pos (j : Fin 2) : 0 < witnessC j := by
  fin_cases j <;> norm_num [witnessC]

lemma witnessS0_mem_Ioo (k : Fin 2) : witnessS0 k ∈ Ioo 0 witnessR := by
  fin_cases k <;> norm_num [witnessS0, witnessR]

lemma witnessS0_mem_Icc (k : Fin 2) : witnessS0 k ∈ Icc (1 / 3 : ℝ) (5 / 3) := by
  fin_cases k <;> norm_num [witnessS0]

lemma witness_betaRadius_eq (k : Fin 2) : betaRadius witnessR witnessS0 k = 1 / 2 := by
  fin_cases k <;> norm_num [betaRadius_def, witnessR, witnessS0]

lemma witnessSigma_sq_le_betaRadius (k j : Fin 2) :
    (witnessSigma k j) ^ 2 ≤ (betaRadius witnessR witnessS0 k) ^ 2 / 2 := by
  rw [witness_betaRadius_eq k]
  fin_cases k <;> fin_cases j <;> norm_num [witnessSigma]

/-- `symmTwoPointEnv s` is a genuine `IsBoundedScoreEnv 2 s witnessSigma` whenever
`s k ∈ [1/3, 5/3]` for each `k : Fin 2`. -/
theorem isBoundedScoreEnv_symmTwoPointEnv {s : Fin 2 → ℝ}
    (hs : ∀ k : Fin 2, s k ∈ Icc (1 / 3 : ℝ) (5 / 3)) :
    IsBoundedScoreEnv witnessR s witnessSigma (symmTwoPointEnv s) := by
  have hprob : ∀ k j, IsProbabilityMeasure (symmTwoPointEnv s k j) := fun k j ↦ ⟨by
    dsimp [symmTwoPointEnv]
    simp only [add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one,
      ← ENNReal.coe_add]
    norm_num⟩
  have hint (k j : Fin 2) (f : ℝ → ℝ) :
      ∫ x, f x ∂(symmTwoPointEnv s k j) =
        (1 / 2 : ℝ) * f (s k - witnessSigma k j) + (1 / 2 : ℝ) * f (s k + witnessSigma k j) := by
    have hi1 : Integrable f ((2⁻¹ : ℝ≥0) • Measure.dirac (s k - witnessSigma k j)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    have hi2 : Integrable f ((2⁻¹ : ℝ≥0) • Measure.dirac (s k + witnessSigma k j)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    dsimp [symmTwoPointEnv]
    rw [integral_add_measure hi1 hi2, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_dirac, integral_dirac]
    simp [NNReal.smul_def]
  rw [isBoundedScoreEnv_iff]
  refine ⟨hprob, fun k j ↦ ?_, fun k j ↦ ?_, fun k j ↦ ?_⟩
  · have h1 : s k - witnessSigma k j ∈ Icc 0 witnessR :=
      ⟨by linarith [(hs k).1, witnessSigma_le_one_third k j],
        by linarith [(hs k).2, witnessSigma_pos k j, show witnessR = 2 from rfl]⟩
    have h2 : s k + witnessSigma k j ∈ Icc 0 witnessR :=
      ⟨by linarith [(hs k).1, witnessSigma_pos k j],
        by linarith [(hs k).2, witnessSigma_le_one_third k j, show witnessR = 2 from rfl]⟩
    rw [ae_iff, show {x : ℝ | ¬x ∈ Icc 0 witnessR} = (Icc 0 witnessR)ᶜ from rfl]
    dsimp [symmTwoPointEnv]
    simp [Measure.dirac_apply' _ measurableSet_Icc.compl, h1, h2]
  · rw [hint k j (fun x ↦ x)]; ring
  · have hmean : ∫ x, x ∂(symmTwoPointEnv s k j) = s k := by
      rw [hint k j (fun x ↦ x)]; ring
    rw [variance_eq_integral aemeasurable_id]; simp only [id_eq, hmean]
    rw [hint k j (fun x ↦ (x - s k) ^ 2)]; ring

/-- Joint non-vacuity witness for `IsBoundedScoreEnv` and Proposition C.1 (`prop_beta_construction`)
on `K = 2, J = 2`. -/
theorem boundedScoreEnv_witness_nondegenerate :
    let Δ : Fin 2 → ℝ := ![1 / 16, -(1 / 16)]
    (∃ (s : Fin 2 → ℝ) (σ : Fin 2 → Fin 2 → ℝ) (ν : Fin 2 → Fin 2 → Measure ℝ),
      (∀ k, s k ∈ Ioo 0 witnessR) ∧ (∀ k j, 0 < σ k j) ∧
      IsBoundedScoreEnv witnessR s σ ν) ∧
    (IsBoundedScoreEnv witnessR (witnessS0 + Δ) witnessSigma
        (betaPerturbEnv witnessR witnessS0 witnessSigma Δ) ∧
      (∀ k j, (betaPerturbEnv witnessR witnessS0 witnessSigma Δ k j).support ⊆ Icc 0 witnessR) ∧
      (∀ k j, max
          (InformationTheory.klDiv (betaPerturbEnv witnessR witnessS0 witnessSigma 0 k j)
            (betaPerturbEnv witnessR witnessS0 witnessSigma Δ k j)).toReal
          (InformationTheory.klDiv (betaPerturbEnv witnessR witnessS0 witnessSigma Δ k j)
            (betaPerturbEnv witnessR witnessS0 witnessSigma 0 k j)).toReal ≤
        (71485 / 3528) * (Δ k) ^ 2 / (witnessSigma k j) ^ 2)) := by
  intro Δ
  have hΔ : ∀ k : Fin 2, |Δ k| ≤ betaRadius witnessR witnessS0 k / 4 := fun k ↦ by
    rw [witness_betaRadius_eq k]
    fin_cases k <;> norm_num [Δ]
  obtain ⟨hb, hsupp, hkl, _⟩ := prop_beta_construction witnessS0_mem_Ioo witnessSigma_pos
    witnessSigma_sq_le_betaRadius hΔ
  exact ⟨⟨witnessS0, witnessSigma, symmTwoPointEnv witnessS0, witnessS0_mem_Ioo, witnessSigma_pos,
    isBoundedScoreEnv_symmTwoPointEnv witnessS0_mem_Icc⟩, hb, hsupp, hkl⟩

lemma witness_optimalJudge (k : Fin 2) :
    optimalJudge witnessSigma witnessC k = 0 := by
  rcases hopt : optimalJudge witnessSigma witnessC k with ⟨v, hv⟩
  interval_cases v
  · rfl
  · have hm := optimalJudge_minimal witnessSigma witnessC k 0
    rw [hopt] at hm
    fin_cases k <;> norm_num [witnessSigma, witnessC] at hm

lemma witness_minCostVar_zero : minCostVar witnessSigma witnessC 0 = 1 / 16 := by
  rw [minCostVar_def, witness_optimalJudge 0]
  norm_num [witnessSigma, witnessC]

lemma witness_minCostVar_one : minCostVar witnessSigma witnessC 1 = 1 / 25 := by
  rw [minCostVar_def, witness_optimalJudge 1]
  norm_num [witnessSigma, witnessC]

lemma witness_optimalAllocObj_two : optimalAllocObj 2 witnessSigma witnessC = 81 / 400 := by
  have hexp : allocExp 2 = 1 / 2 := by norm_num [allocExp_def]
  rw [optimalAllocObj_def, hexp, Fin.sum_univ_two, witness_minCostVar_zero,
    witness_minCostVar_one]
  norm_num

lemma witness_oracleAlloc_two (k j : Fin 2) :
    oracleAlloc 2 witnessSigma witnessC k j = ![![5 / 9, 0], ![4 / 9, 0]] k j := by
  have hexp : allocExp 2 = 1 / 2 := by norm_num [allocExp_def]
  have hsum : ∑ k' : Fin 2, (minCostVar witnessSigma witnessC k') ^ (allocExp 2) = 9 / 20 := by
    rw [Fin.sum_univ_two, hexp, witness_minCostVar_zero, witness_minCostVar_one]
    norm_num
  rw [oracleAlloc_apply, witness_optimalJudge k, hsum, hexp]
  fin_cases k <;> fin_cases j
  · simp [witness_minCostVar_zero]; norm_num
  · simp
  · simp [witness_minCostVar_one]; norm_num
  · simp

/-- Joint non-vacuity witness for Proposition 3.1 (`ivwe_bounded_budgetEfficient`) and
Theorem 3.2 (`isLeast_allocObjectiveENNReal_allocSimplex`,
`isLeast_allocObjectiveENNReal_knapsackSimplex`) on `K = 2, J = 2`. -/
theorem knownUpper_witness_nondegenerate :
    let N : Fin 2 → Fin 2 → ℕ := ![![5, 0], ![4, 0]]
    IsBoundedBudgetEfficient witnessR (ivweAlgorithm N witnessSigma 9) witnessS0 witnessSigma
      witnessC 2 9 (1 / 2)
      (√(2 * allocObjective 2 witnessSigma witnessC (budgetWeights witnessC 9 N) *
          Real.log (2 * 2 / (1 / 2)) / 9) +
        witnessR * bernsteinObjective 2 witnessSigma witnessC (budgetWeights witnessC 9 N) *
          Real.log (2 * 2 / (1 / 2)) / (3 * 9)) ∧
    IsLeast (allocObjectiveENNReal 2 witnessSigma witnessC '' allocSimplex 2 2)
      (ENNReal.ofReal (optimalAllocObj 2 witnessSigma witnessC)) ∧
    IsLeast (allocObjectiveENNReal 2 witnessSigma witnessC '' knapsackSimplex 2 2)
      (ENNReal.ofReal (optimalAllocObj 2 witnessSigma witnessC)) := by
  intro N
  have hpos : ∀ k : Fin 2, ∃ j : Fin 2, 0 < N k j := fun k ↦ by
    fin_cases k
    · exact ⟨0, by norm_num [N]⟩
    · exact ⟨0, by norm_num [N]⟩
  have hcost : ∑ j : Fin 2, witnessC j * ∑ k : Fin 2, (N k j : ℝ) ≤ 9 := by
    simp [Fin.sum_univ_two, witnessC, N]; norm_num
  have hT : ∑ k : Fin 2, ∑ j : Fin 2, N k j ≤ 9 := by
    simp [Fin.sum_univ_two, N]
  exact ⟨ivwe_bounded_budgetEfficient (by norm_num [witnessR]) (by norm_num) (by norm_num)
      witnessSigma_pos witnessC_pos hcost hpos hT,
    isLeast_allocObjectiveENNReal_allocSimplex witnessSigma_pos witnessC_pos,
    isLeast_allocObjectiveENNReal_knapsackSimplex witnessSigma_pos witnessC_pos⟩

/-- Joint non-vacuity witness for Theorem 4.1 (`estIvwe_budgetEfficient`) on `K = 2, J = 2`. -/
theorem unknownUpper_witness_nondegenerate :
    let N₀ := estIvweExplorePulls 2 2 2 witnessR (1 / 2)
    let τ := estIvweBias 2 2 2 witnessR (1 / 2)
    let L₁ := Real.log (4 * 2 * 2 / (1 / 2))
    let L₂ := Real.log (4 * 2 / (1 / 2))
    ∃ ε : ℝ → ℝ,
      (∀ᶠ B : ℝ in atTop, 0 < ε B ∧
        IsBoundedBudgetEfficient witnessR (estIvweAlgorithm 2 witnessC B (N₀ B) (τ B))
          witnessS0 witnessSigma witnessC 2 B (1 / 2) (ε B)) ∧
      (fun B : ℝ ↦ ε B - √(2 * optimalAllocObj 2 witnessSigma witnessC * L₂ / B)) =O[atTop]
        (fun B : ℝ ↦ witnessR ^ (1 / 3 : ℝ) * optimalAllocObj 2 witnessSigma witnessC *
          L₁ ^ (2 / 3 : ℝ) / B ^ (2 / 3 : ℝ)) := by
  simpa using estIvwe_budgetEfficient (K := 2) (J := 2) (p := 2)
    (R := witnessR) (δ := (1 / 2 : ℝ)) (s := witnessS0)
    (by norm_num [witnessR]) (by norm_num) witnessSigma_pos witnessC_pos

private lemma witnessAlg9_ae_totalCost (ν : Fin 2 → Fin 2 → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (ν k j)] {B : ℝ} (hB : 9 ≤ B) :
    ∀ᵐ ω ∂(runMeasure (ivweAlgorithm ![![5, 0], ![4, 0]] witnessSigma 9) ν),
      totalCost witnessC ω.1 ≤ B := by
  filter_upwards [ae_totalCost_ivweAlgorithm (N := ![![5, 0], ![4, 0]])
    (σ_proxy := witnessSigma) (ν := ν) (c := witnessC) (by simp [Fin.sum_univ_two])] with ω hω
  rw [hω]
  have h9 : ∑ j : Fin 2, witnessC j * ∑ k : Fin 2,
      ((![![5, 0], ![4, 0]] k j : ℕ) : ℝ) = 9 := by
    simp [Fin.sum_univ_two, witnessC]; norm_num
  linarith

private lemma witnessAlg9_bounded_integrable (s : Fin 2 → ℝ)
    (ν : Fin 2 → Fin 2 → Measure ℝ) (hν : IsBoundedScoreEnv witnessR s witnessSigma ν) :
    let μ := runMeasure (ivweAlgorithm ![![5, 0], ![4, 0]] witnessSigma 9) ν
    Integrable (fun ω ↦ ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖) μ ∧
      Integrable (fun ω ↦ ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖ ^ (2 : ℝ≥0∞).toReal) μ := by
  have _ : ∀ k j, IsProbabilityMeasure (ν k j) := hν.isProbabilityMeasure
  let N9 : Fin 2 → Fin 2 → ℕ := ![![5, 0], ![4, 0]]
  let Q : Measure (Fin 9 → ℝ) := Measure.pi fun t : Fin 9 ↦ obsKernel ν (scheduledAction N9 t.1)
  have hT9 : ∑ k : Fin 2, ∑ j : Fin 2, N9 k j ≤ 9 := by simp [Fin.sum_univ_two, N9]
  have hq_ae : ∀ᵐ x ∂Q, ∀ t : Fin 9, x t ∈ Icc 0 witnessR := by
    rw [ae_all_iff]
    intro t
    have e := measurePreserving_eval (fun i : Fin 9 ↦ obsKernel ν (scheduledAction N9 i.1)) t
    rw [ae_iff, show {x : Fin 9 → ℝ | ¬x t ∈ Icc 0 witnessR} =
        (fun x : Fin 9 → ℝ ↦ x t) ⁻¹' (Icc 0 witnessR)ᶜ from rfl,
      e.measure_preimage measurableSet_Icc.compl.nullMeasurableSet,
      show (Icc 0 witnessR)ᶜ = {y : ℝ | ¬y ∈ Icc 0 witnessR} from rfl, ← ae_iff]
    cases hact : scheduledAction N9 t.1 with
    | query k j =>
        rw [obsKernel_query]
        exact hν.ae_mem_Icc k j
    | abstain =>
        rw [obsKernel_abstain]
        simp [witnessR]
  let C : ℝ := √(∑ k : Fin 2, (witnessR + |s k|) ^ 2)
  have hnorm_meas : Measurable fun ω : Hist 2 2 9 × (Fin 2 → ℝ) ↦
      ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖ :=
    (measurable_piLp_norm 2).comp (measurable_snd.sub measurable_const)
  have hemb_meas : Measurable fun x : Fin 9 → ℝ ↦
      let h : Hist 2 2 9 := fun t ↦ (scheduledAction N9 t.1, x t)
      (h, histIvweEstimator witnessSigma h) :=
    (measurable_pi_iff.mpr fun t ↦ measurable_const.prodMk (measurable_pi_apply t)).prodMk
      ((measurable_histIvweEstimator witnessSigma).comp
        (measurable_pi_iff.mpr fun t ↦ measurable_const.prodMk (measurable_pi_apply t)))
  have hbound : ∀ᵐ ω ∂(runMeasure (ivweAlgorithm N9 witnessSigma 9) ν),
      ‖‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖‖ ≤ C := by
    rw [runMeasure_ivweAlgorithm, ae_iff,
      show {ω : Hist 2 2 9 × (Fin 2 → ℝ) | ¬‖‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖‖ ≤ C} =
        {ω : Hist 2 2 9 × (Fin 2 → ℝ) | ‖‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖‖ ≤ C}ᶜ from rfl]
    rw [Measure.map_apply _ _]
    · rw [show ((fun x : Fin 9 → ℝ ↦
            let h : Hist 2 2 9 := fun t ↦ (scheduledAction N9 t.1, x t)
            (h, histIvweEstimator witnessSigma h)) ⁻¹'
              {ω : Hist 2 2 9 × (Fin 2 → ℝ) | ‖‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖‖ ≤ C}ᶜ) =
            {x : Fin 9 → ℝ | ¬‖‖WithLp.toLp (2 : ℝ≥0∞) (histIvweEstimator witnessSigma
              (fun t ↦ (scheduledAction N9 t.1, x t)) - s)‖‖ ≤ C} from rfl,
          ← ae_iff]
      refine hq_ae.mono fun x hx ↦ ?_
      let h : Hist 2 2 9 := fun t ↦ (scheduledAction N9 t.1, x t)
      have hcoord_mem : ∀ k : Fin 2, histIvweEstimator witnessSigma h k ∈ Icc 0 witnessR :=
        fun k ↦ by
          have hpc0 : pullCount h k 0 = N9 k 0 := pullCount_of_scheduledAction hT9 (fun _ ↦ rfl) k 0
          have hpc_pos : 0 < pullCount h k 0 := by rw [hpc0]; fin_cases k <;> decide
          have hpc_zero : ∀ j : Fin 2, j ≠ 0 → pullCount h k j = 0 := fun j hj ↦ by
            fin_cases j
            · exact absurd rfl hj
            · exact (pullCount_of_scheduledAction hT9 (fun _ ↦ rfl) k 1).trans
                (by fin_cases k <;> rfl)
          rw [histIvweEstimator_apply, ivweCombine_single_judge hpc_pos hpc_zero
              (witnessSigma_pos k 0).ne']
          simp only [histPairMean_def, hpc_pos.ne', ↓reduceIte, histPairSum_def]
          have hsum_nn : 0 ≤ ∑ i : Fin 9, if (h i).1 = QueryAct.query k 0 then (h i).2 else 0 :=
            Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [(hx i).1, le_rfl]
          have hsum_le : (∑ i : Fin 9, if (h i).1 = QueryAct.query k 0 then (h i).2 else 0) ≤
              (pullCount h k 0 : ℝ) * witnessR := by
            calc (∑ i : Fin 9, if (h i).1 = QueryAct.query k 0 then (h i).2 else 0)
                ≤ ∑ i : Fin 9, if (h i).1 = QueryAct.query k 0 then witnessR else 0 :=
                  Finset.sum_le_sum fun i _ ↦ by split_ifs; exacts [(hx i).2, le_rfl]
              _ = (pullCount h k 0 : ℝ) * witnessR := by
                  rw [pullCount_def]
                  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
          have hcnt_pos : (0 : ℝ) < (pullCount h k 0 : ℝ) := Nat.cast_pos.mpr hpc_pos
          exact ⟨div_nonneg hsum_nn hcnt_pos.le, (div_le_iff₀ hcnt_pos).mpr (by linarith)⟩
      have hnorm_le : ‖WithLp.toLp (2 : ℝ≥0∞) (histIvweEstimator witnessSigma h - s)‖ ≤ C := by
        rw [PiLp.norm_eq_of_L2]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
        have habs : |histIvweEstimator witnessSigma h k - s k| ≤ witnessR + |s k| := by
          calc |histIvweEstimator witnessSigma h k - s k|
              ≤ |histIvweEstimator witnessSigma h k| + |s k| := abs_sub _ _
            _ = histIvweEstimator witnessSigma h k + |s k| := by
                rw [abs_of_nonneg (hcoord_mem k).1]
            _ ≤ witnessR + |s k| := by linarith [(hcoord_mem k).2]
        have hwR : (0 : ℝ) ≤ witnessR := by norm_num [witnessR]
        rw [Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp, Pi.sub_apply]
        exact sq_le_sq.mpr (habs.trans_eq (abs_of_nonneg (add_nonneg hwR (abs_nonneg _))).symm)
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hnorm_le
    · exact (measurable_pi_iff.mpr fun t ↦ measurable_const.prodMk (measurable_pi_apply t)).prodMk
        ((measurable_histIvweEstimator witnessSigma).comp
          (measurable_pi_iff.mpr fun t ↦ measurable_const.prodMk (measurable_pi_apply t)))
    · exact (measurableSet_le hnorm_meas.norm measurable_const).compl
  have hmem : MemLp (fun ω : Hist 2 2 9 × (Fin 2 → ℝ) ↦
      ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖) 2 (runMeasure (ivweAlgorithm N9 witnessSigma 9) ν) :=
    MemLp.of_bound hnorm_meas.aestronglyMeasurable C hbound
  refine ⟨hmem.integrable one_le_two, ?_⟩
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hmem.integrable_sq

private lemma witnessAlg9_gaussian_integrable_and_eq (s : Fin 2 → ℝ) :
    let μ := runMeasure (ivweAlgorithm ![![5, 0], ![4, 0]] witnessSigma 9)
      (gaussianScoreEnv s witnessSigma)
    Integrable (fun ω ↦ ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖) μ ∧
      Integrable (fun ω ↦ ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖ ^ (2 : ℝ≥0∞).toReal) μ ∧
      ∫ ω, ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖ ^ (2 : ℝ≥0∞).toReal ∂μ = 9 / 400 ∧
      ∫ ω, ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖ ∂μ ≤ 409 / 400 := by
  let N9 : Fin 2 → Fin 2 → ℕ := ![![5, 0], ![4, 0]]
  let μ := runMeasure (ivweAlgorithm N9 witnessSigma 9) (gaussianScoreEnv s witnessSigma)
  have hpos : ∀ k : Fin 2, ∃ j : Fin 2, 0 < N9 k j := fun k ↦ by
    fin_cases k
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  have hT : ∑ k : Fin 2, ∑ j : Fin 2, N9 k j ≤ 9 := by simp [Fin.sum_univ_two, N9]
  have hcoord : ∀ k : Fin 2,
      Integrable (fun ω : Hist 2 2 9 × (Fin 2 → ℝ) ↦ |ω.2 k - s k| ^ (2 : ℝ)) μ := fun k ↦ by
    have hlaw := hasLaw_ivwe_coord_error N9 s witnessSigma_pos k hT (hpos k)
    dsimp only at hlaw
    let Ik : ℝ := ∑ j : Fin 2, (N9 k j : ℝ) / (witnessSigma k j) ^ 2
    have hIk_pos : 0 < Ik := by fin_cases k <;> norm_num [Ik, N9, witnessSigma]
    let vk : ℝ≥0 := ⟨Ik⁻¹, inv_nonneg.mpr hIk_pos.le⟩
    have hint_g := ProbabilityTheory.integrable_rpow_abs_gaussianReal 0 vk (by norm_num : (0 : ℝ) ≤
      2)
    have hlaw_run : HasLaw (fun ω : Hist 2 2 9 × (Fin 2 → ℝ) ↦ ω.2 k - s k)
        (gaussianReal 0 vk) μ := by
      refine ⟨((measurable_pi_apply k).comp measurable_snd |>.sub measurable_const).aemeasurable,
        ?_⟩
      have hμ_eq : μ = (trajMeasure (ivweAlgorithm N9 witnessSigma 9)
          (gaussianScoreEnv s witnessSigma)).map
          (fun h ↦ (h, histIvweEstimator witnessSigma h)) := by
        dsimp [μ]; rw [runMeasure_def, ivweAlgorithm_estimator, Measure.compProd_deterministic]
      rw [hμ_eq]
      refine (Measure.map_map (by fun_prop)
        (measurable_id.prodMk (measurable_histIvweEstimator witnessSigma))).trans ?_
      exact hlaw.map_eq
    rw [← hlaw_run.map_eq] at hint_g
    exact (integrable_map_measure
      (continuous_abs.measurable.pow measurable_const).aestronglyMeasurable
      hlaw_run.aemeasurable).mp hint_g
  have hnorm_sq : ∀ ω : Hist 2 2 9 × (Fin 2 → ℝ),
      ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖ ^ (2 : ℝ≥0∞).toReal =
        ∑ k : Fin 2, |ω.2 k - s k| ^ (2 : ℝ) := fun ω ↦ by
    rw [ENNReal.toReal_ofNat, Real.rpow_two, PiLp.norm_eq_of_L2,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have hint2 : Integrable (fun ω ↦ ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖ ^ (2 : ℝ≥0∞).toReal) μ := by
    simp_rw [hnorm_sq]
    exact integrable_finsetSum Finset.univ fun k _ ↦ hcoord k
  have hmeas1 : AEStronglyMeasurable (fun ω : Hist 2 2 9 × (Fin 2 → ℝ) ↦
      ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖) μ :=
    ((measurable_piLp_norm 2).comp (measurable_snd.sub measurable_const)).aestronglyMeasurable
  have hint1 : Integrable (fun ω ↦ ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖) μ :=
    ((integrable_const (1 : ℝ)).add hint2).mono' hmeas1 (ae_of_all _ fun ω ↦ by
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (norm_nonneg _), ENNReal.toReal_ofNat, Real.rpow_two]
      nlinarith [sq_nonneg (‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖ - 1 / 2)])
  have hmom := ivwe_gaussian_lp_moment_eq (K := 2) (J := 2) (T := 9) (p := 2) (by norm_num) s
    (B := 9) (by norm_num) witnessSigma_pos witnessC_pos hpos hT
  have horacle : ∀ k j : Fin 2,
      witnessC j * ((N9 k j : ℕ) : ℝ) / 9 = oracleAlloc 2 witnessSigma witnessC k j := fun k j ↦ by
    rw [witness_oracleAlloc_two k j]
    fin_cases k <;> fin_cases j <;> norm_num [witnessC, N9]
  have hbw : budgetWeights witnessC 9 N9 = oracleAlloc 2 witnessSigma witnessC :=
    funext fun k ↦ funext fun j ↦ by rw [budgetWeights_apply, horacle k j]
  rw [hbw, allocObjective_oracleAlloc witnessSigma_pos witnessC_pos,
    witness_optimalAllocObj_two, ENNReal.toReal_ofNat,
    gaussianMomentConst_two_eq_vanTrees.2.1] at hmom
  have hval : (∫ ω, ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖ ^ (2 : ℝ≥0∞).toReal ∂μ) ^ (1 / (2 : ℝ)) =
      3 / 20 := by
    rw [ENNReal.toReal_ofNat]
    have hnum : (1 : ℝ) * √((81 / 400 : ℝ) / 9) = 3 / 20 := by
      rw [one_mul, show (81 / 400 : ℝ) / 9 = (3 / 20) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact hmom.trans hnum
  have h_nn : 0 ≤ ∫ ω, ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖ ^ (2 : ℝ≥0∞).toReal ∂μ :=
    integral_nonneg fun _ ↦ by positivity
  rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_eq_sq h_nn (by norm_num)] at hval
  have heq : ∫ ω, ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖ ^ (2 : ℝ≥0∞).toReal ∂μ = 9 / 400 := by
    linarith [show ((3 / 20 : ℝ) ^ 2 = 9 / 400) by norm_num]
  have hle : ∫ ω, ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖ ∂μ ≤ 409 / 400 := by
    have hm := integral_mono hint1 ((integrable_const (1 : ℝ)).add hint2) (fun ω ↦ by
      dsimp only [Pi.add_apply]
      rw [ENNReal.toReal_ofNat, Real.rpow_two]
      nlinarith [sq_nonneg (‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖ - 1 / 2)])
    dsimp only [Pi.add_apply] at hm
    rw [integral_add (integrable_const 1) hint2, integral_const, probReal_univ, smul_eq_mul,
      one_mul, heq] at hm
    linarith
  exact ⟨hint1, hint2, heq, hle⟩

private lemma isEnvBudgetEfficient_mono_eps {K J T : ℕ} {alg : SequentialAlgorithm K J T}
    {ν : Fin K → Fin J → Measure ℝ} [∀ k j, IsProbabilityMeasure (ν k j)]
    {s : Fin K → ℝ} {c : Fin J → ℝ} {p : ℝ≥0∞}
    {B δ ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (h : IsEnvBudgetEfficient alg ν s c p B δ ε₁) :
    IsEnvBudgetEfficient alg ν s c p B δ ε₂ := by
  rw [isEnvBudgetEfficient_iff] at h ⊢
  refine ⟨h.1.trans (measureReal_mono fun ω hω ↦ hω.trans hε), h.2⟩

private lemma whpWitness_allocObj_lt :
    let N : Fin 2 → Fin 2 → ℕ := ![![10000, 0], ![10000, 0]]
    let ω := budgetWeights witnessC 20000 N
    allocObjective 2 witnessSigma witnessC ω < 1 / 4 ∧
      bernsteinObjective 2 witnessSigma witnessC ω < 3 := by
  intro N ω
  have hqi0 : queryInfo witnessSigma witnessC ω 0 = 8 := by
    dsimp [ω]
    rw [queryInfo_def, Fin.sum_univ_two, budgetWeights_apply, budgetWeights_apply]
    norm_num [witnessSigma, witnessC, N]
  have hqi1 : queryInfo witnessSigma witnessC ω 1 = 25 / 2 := by
    dsimp [ω]
    rw [queryInfo_def, Fin.sum_univ_two, budgetWeights_apply, budgetWeights_apply]
    norm_num [witnessSigma, witnessC, N]
  have ha : allocObjective 2 witnessSigma witnessC ω = 41 / 200 := by
    rw [allocObjective_def]
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, hqi0, hqi1]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hbt0 : bernsteinTerm witnessSigma witnessC ω 0 = 2 := by
    have hne : (Finset.univ.filter fun j : Fin 2 ↦ 0 < ω 0 j).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by norm_num [ω, budgetWeights_apply, witnessC,
        N]⟩⟩
    rw [bernsteinTerm_of_nonempty hne]
    have hsup : (Finset.univ.filter fun j : Fin 2 ↦ 0 < ω 0 j).sup' hne
          (fun j ↦ ((witnessSigma 0 j) ^ 2 * queryInfo witnessSigma witnessC ω 0)⁻¹) =
        ((witnessSigma 0 0) ^ 2 * queryInfo witnessSigma witnessC ω 0)⁻¹ := by
      refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_)
        (Finset.le_sup' (fun j ↦ ((witnessSigma 0 j) ^ 2 * queryInfo witnessSigma witnessC ω 0)⁻¹)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ 0,
            by norm_num [ω, budgetWeights_apply, witnessC, N]⟩))
      fin_cases j
      · exact le_rfl
      · exfalso; revert hj; simp [ω, budgetWeights_apply, witnessC, N]
    rw [hsup, hqi0]; norm_num [witnessSigma]
  have hbt1 : bernsteinTerm witnessSigma witnessC ω 1 = 2 := by
    have hne : (Finset.univ.filter fun j : Fin 2 ↦ 0 < ω 1 j).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by norm_num [ω, budgetWeights_apply, witnessC,
        N]⟩⟩
    rw [bernsteinTerm_of_nonempty hne]
    have hsup : (Finset.univ.filter fun j : Fin 2 ↦ 0 < ω 1 j).sup' hne
          (fun j ↦ ((witnessSigma 1 j) ^ 2 * queryInfo witnessSigma witnessC ω 1)⁻¹) =
        ((witnessSigma 1 0) ^ 2 * queryInfo witnessSigma witnessC ω 1)⁻¹ := by
      refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_)
        (Finset.le_sup' (fun j ↦ ((witnessSigma 1 j) ^ 2 * queryInfo witnessSigma witnessC ω 1)⁻¹)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ 0,
            by norm_num [ω, budgetWeights_apply, witnessC, N]⟩))
      fin_cases j
      · exact le_rfl
      · exfalso; revert hj; simp [ω, budgetWeights_apply, witnessC, N]
    rw [hsup, hqi1]; norm_num [witnessSigma]
  have hb : bernsteinObjective 2 witnessSigma witnessC ω < 3 := by
    rw [bernsteinObjective_def, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, hbt0, hbt1]
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨by rw [ha]; norm_num, hb⟩

private lemma whpWitness_log_lt :
    Real.log (2 * 2 / Real.exp (-2)) < 4 := by
  have hlt : 4 < Real.exp 2 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : (2.7182818283 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by gcongr
    rw [← Real.exp_nat_mul, mul_one] at h2
    linarith
  rw [show (2 * 2 / Real.exp (-2) : ℝ) = 4 * Real.exp 2 by rw [Real.exp_neg, div_inv_eq_mul]; ring,
    Real.log_mul (by norm_num) (Real.exp_pos 2).ne', Real.log_exp]
  have hlog4 : Real.log 4 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt
  linarith

private lemma witness_exp_neg_two_lt_half : Real.exp (-2) < 1 / 2 := by
  have hlt : 2 < Real.exp 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2 : (2 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by gcongr
    rw [← Real.exp_nat_mul, mul_one] at h2
    norm_num at h2 ⊢; linarith
  rw [Real.exp_neg, inv_lt_comm₀ (by positivity) (by norm_num)]
  linarith

/-- Complete `K = 2, J = 2` joint-hypothesis witness for Theorem 5.1 (`lower_bound_whp`)
and repaired Theorem 5.2 (`lower_bound_exp_lintegral`, `lower_bound_exp_integral`,
`lower_bound_exp_moment_lintegral`, `lower_bound_exp_moment_integral`), instantiating all
universal neighborhood hypotheses on genuine querying algorithms (`T = 20000` and `T = 9`). -/
theorem lowerWhp_and_lowerExp_witness_nondegenerate :
    let N : Fin 2 → Fin 2 → ℕ := ![![10000, 0], ![10000, 0]]
    let alg_whp := ivweAlgorithm N witnessSigma 20000
    let alg_exp := ivweAlgorithm ![![5, 0], ![4, 0]] witnessSigma 9
    let B_whp : ℝ := 20000
    let δ : ℝ := Real.exp (-2)
    let ε_p : ℝ := (Finset.univ.inf' Finset.univ_nonempty (betaRadius witnessR witnessS0)) / 8
    (0 < witnessR ∧ 0 < B_whp ∧ δ ∈ Ioc (0 : ℝ) (Real.exp (-2)) ∧
      (∀ k, witnessS0 k ∈ Ioo 0 witnessR) ∧ (∀ k j, 0 < witnessSigma k j) ∧
      (∀ k j, (witnessSigma k j) ^ 2 ≤ (betaRadius witnessR witnessS0 k) ^ 2 / 2) ∧
      (∀ j, 0 < witnessC j) ∧ 0 < ε_p ∧
      ε_p ≤ (Finset.univ.inf' Finset.univ_nonempty (betaRadius witnessR witnessS0)) / 8 ∧
      (∀ s' : Fin 2 → ℝ, ‖WithLp.toLp (2 : ℝ≥0∞) (s' - witnessS0)‖ ≤ 2 * ε_p →
        IsBoundedBudgetEfficient witnessR alg_whp s' witnessSigma witnessC 2 B_whp δ ε_p) ∧
      √(Real.log (1 / δ) / (whpLowerConst2 * B_whp) *
        optimalAllocObj ⊤ witnessSigma witnessC) ≤ ε_p) ∧
    (lowerExpThreshold 2 witnessR witnessS0 witnessSigma witnessC ≤ (100 : ℝ) ∧
      (2 : ℝ) * lowerExpThreshold 2 witnessR witnessS0 witnessSigma witnessC ≤ (100 : ℝ) ∧
      (∀ s : Fin 2 → ℝ, ‖WithLp.toLp (2 : ℝ≥0∞) (s - witnessS0)‖ ≤
          √(2 : ℝ) * lowerExpRadius 2 100 witnessSigma witnessC →
        ∀ ν, IsBoundedScoreEnv witnessR s witnessSigma ν →
          ∀ᵐ ω ∂(runMeasure alg_exp ν), totalCost witnessC ω.1 ≤ 100) ∧
      ENNReal.ofReal (C₃ * √(optimalAllocObj 2 witnessSigma witnessC / 100)) ≤
        ⨆ (s) (_ : ‖WithLp.toLp (2 : ℝ≥0∞) (s - witnessS0)‖ ≤
            lowerExpRadius 2 100 witnessSigma witnessC)
          (ν) (_ : IsBoundedScoreEnv witnessR s witnessSigma ν),
          ∫⁻ q, ENNReal.ofReal ‖WithLp.toLp (2 : ℝ≥0∞) (q.2 - s)‖
            ∂runMeasure alg_exp ν ∧
      (∃ s ν, ‖WithLp.toLp (2 : ℝ≥0∞) (s - witnessS0)‖ ≤
          lowerExpRadius 2 100 witnessSigma witnessC ∧
        IsBoundedScoreEnv witnessR s witnessSigma ν ∧
        C₃ * √(optimalAllocObj 2 witnessSigma witnessC / 100) ≤
          ∫ q, ‖WithLp.toLp (2 : ℝ≥0∞) (q.2 - s)‖ ∂runMeasure alg_exp ν) ∧
      ENNReal.ofReal (4 ^ (1 - 1 / (2 : ℝ≥0∞).toReal) * C₃ *
          √((2 : ℝ≥0∞).toReal * optimalAllocObj 2 witnessSigma witnessC / 100)) ≤
        (⨆ (s) (_ : ‖WithLp.toLp (2 : ℝ≥0∞) (s - witnessS0)‖ ≤
              √(2 : ℝ≥0∞).toReal * lowerExpRadius 2 100 witnessSigma witnessC)
            (ν) (_ : IsBoundedScoreEnv witnessR s witnessSigma ν),
            ∫⁻ q, ENNReal.ofReal (‖WithLp.toLp (2 : ℝ≥0∞) (q.2 - s)‖ ^ (2 : ℝ≥0∞).toReal)
              ∂runMeasure alg_exp ν) ^ (1 / (2 : ℝ≥0∞).toReal) ∧
      (∃ s ν, ‖WithLp.toLp (2 : ℝ≥0∞) (s - witnessS0)‖ ≤
          √(2 : ℝ≥0∞).toReal * lowerExpRadius 2 100 witnessSigma witnessC ∧
        IsBoundedScoreEnv witnessR s witnessSigma ν ∧
        4 ^ (1 - 1 / (2 : ℝ≥0∞).toReal) * C₃ *
            √((2 : ℝ≥0∞).toReal * optimalAllocObj 2 witnessSigma witnessC / 100) ≤
          (∫ q, ‖WithLp.toLp (2 : ℝ≥0∞) (q.2 - s)‖ ^ (2 : ℝ≥0∞).toReal
            ∂runMeasure alg_exp ν) ^ (1 / (2 : ℝ≥0∞).toReal))) := by
  intro N alg_whp alg_exp B_whp δ ε_p
  have hrad_inf :
      Finset.univ.inf' Finset.univ_nonempty (betaRadius witnessR witnessS0) = 1 / 2 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun k _ ↦ by rw [witness_betaRadius_eq k])
    exact (Finset.inf'_le (betaRadius witnessR witnessS0) (Finset.mem_univ 0)).trans_eq
      (witness_betaRadius_eq 0)
  have hε_eq : ε_p = 1 / 16 := by dsimp [ε_p]; rw [hrad_inf]; norm_num
  have hε_pos : 0 < ε_p := by rw [hε_eq]; norm_num
  have hδ : δ ∈ Ioc (0 : ℝ) (Real.exp (-2)) := ⟨Real.exp_pos _, le_rfl⟩
  have hδ01 : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδ.1, witness_exp_neg_two_lt_half.trans (by norm_num)⟩
  have hposN : ∀ k : Fin 2, ∃ j : Fin 2, 0 < N k j := fun k ↦ by
    fin_cases k
    · exact ⟨0, by norm_num [N]⟩
    · exact ⟨0, by norm_num [N]⟩
  have hcostN : ∑ j : Fin 2, witnessC j * ∑ k : Fin 2, (N k j : ℝ) ≤ B_whp := by
    simp [Fin.sum_univ_two, witnessC, N, B_whp]; norm_num
  have hTN : ∑ k : Fin 2, ∑ j : Fin 2, N k j ≤ 20000 := by
    simp [Fin.sum_univ_two, N]
  have halg_whp : ∀ s' : Fin 2 → ℝ, ‖WithLp.toLp (2 : ℝ≥0∞) (s' - witnessS0)‖ ≤ 2 * ε_p →
      IsBoundedBudgetEfficient witnessR alg_whp s' witnessSigma witnessC 2 B_whp δ ε_p := by
    intro s' _
    have hbase := ivwe_bounded_budgetEfficient (R := witnessR) (p := 2) (s := s')
      (by norm_num [witnessR]) (by norm_num [B_whp]) hδ01 witnessSigma_pos witnessC_pos
      hcostN hposN hTN
    obtain ⟨ha, hb⟩ := whpWitness_allocObj_lt
    have hlog := whpWitness_log_lt
    have halloc_nn : 0 ≤
      allocObjective 2 witnessSigma witnessC (budgetWeights witnessC B_whp N) := by
      rw [allocObjective_def]; exact sq_nonneg _
    have hbern_nn :
        0 ≤ bernsteinObjective 2 witnessSigma witnessC (budgetWeights witnessC B_whp N) := by
      rw [bernsteinObjective_def]; exact norm_nonneg _
    have hterm1 : √(2 * allocObjective 2 witnessSigma witnessC (budgetWeights witnessC B_whp N) *
        Real.log (2 * (2 : ℝ) / δ) / B_whp) ≤ 1 / 100 := by
      rw [show (1 / 100 : ℝ) = √(1 / 10000) by
        rw [show (1 / 10000 : ℝ) = (1 / 100) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      refine Real.sqrt_le_sqrt ?_
      have hmul : 2 * allocObjective 2 witnessSigma witnessC (budgetWeights witnessC B_whp N) *
          Real.log (2 * (2 : ℝ) / δ) < 2 * (1 / 4) * 4 :=
        mul_lt_mul'' (mul_lt_mul_of_pos_left ha two_pos) hlog
          (mul_nonneg two_pos.le halloc_nn)
          (Real.log_pos (by rw [one_lt_div hδ01.1]; linarith [hδ01.2])).le
      dsimp [B_whp]; linarith
    have hterm2 : witnessR * bernsteinObjective 2 witnessSigma witnessC
        (budgetWeights witnessC B_whp N) * Real.log (2 * (2 : ℝ) / δ) / (3 * B_whp) ≤ 1 / 2500 := by
      have hmul : bernsteinObjective 2 witnessSigma witnessC (budgetWeights witnessC B_whp N) *
          Real.log (2 * (2 : ℝ) / δ) < 3 * 4 :=
        mul_lt_mul'' hb hlog hbern_nn
          (Real.log_pos (by rw [one_lt_div hδ01.1]; linarith [hδ01.2])).le
      dsimp [witnessR, B_whp]; linarith
    rw [isBoundedBudgetEfficient_iff] at hbase ⊢
    intro ν hν
    have : ∀ k j, IsProbabilityMeasure (ν k j) := hν.isProbabilityMeasure
    exact isEnvBudgetEfficient_mono_eps (by linarith) (hbase ν hν)
  have hwhp_conc := (lower_bound_whp (by norm_num [witnessR]) (by norm_num [B_whp]) hδ
    witnessS0_mem_Ioo witnessSigma_pos witnessSigma_sq_le_betaRadius witnessC_pos
    hε_pos le_rfl halg_whp).2 le_rfl
  have hthresh : lowerExpThreshold 2 witnessR witnessS0 witnessSigma witnessC = 9 / 80 := by
    have hexp : allocExp 2 = 1 / 2 := by norm_num [allocExp_def]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 2 ↦
        (minCostVar witnessSigma witnessC k) ^ (1 - (1 / 2 : ℝ)) /
          (4 * (betaRadius witnessR witnessS0 k) ^ 2)) = 1 / 4 := by
      refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
      · fin_cases k
        · change (minCostVar witnessSigma witnessC 0) ^ (1 - (1 / 2 : ℝ)) /
              (4 * (betaRadius witnessR witnessS0 0) ^ 2) ≤ 1 / 4
          rw [witness_betaRadius_eq 0, witness_minCostVar_zero]; norm_num
        · change (minCostVar witnessSigma witnessC 1) ^ (1 - (1 / 2 : ℝ)) /
              (4 * (betaRadius witnessR witnessS0 1) ^ 2) ≤ 1 / 4
          rw [witness_betaRadius_eq 1, witness_minCostVar_one]; norm_num
      · refine le_trans ?_ (Finset.le_sup' (fun k : Fin 2 ↦
            (minCostVar witnessSigma witnessC k) ^ (1 - (1 / 2 : ℝ)) /
              (4 * (betaRadius witnessR witnessS0 k) ^ 2)) (Finset.mem_univ 0))
        rw [witness_betaRadius_eq 0, witness_minCostVar_zero]; norm_num
    rw [lowerExpThreshold_def, hexp, hsup, Fin.sum_univ_two,
      witness_minCostVar_zero, witness_minCostVar_one]
    norm_num
  have hB1 : lowerExpThreshold 2 witnessR witnessS0 witnessSigma witnessC ≤ (100 : ℝ) := by
    rw [hthresh]; norm_num
  have hB2 : (2 : ℝ) * lowerExpThreshold 2 witnessR witnessS0 witnessSigma witnessC ≤
    (100 : ℝ) := by
    rw [hthresh]; norm_num
  have hcost_exp1 : ∀ s : Fin 2 → ℝ,
      ‖WithLp.toLp (2 : ℝ≥0∞) (s - witnessS0)‖ ≤ lowerExpRadius 2 100 witnessSigma witnessC →
      ∀ ν, IsBoundedScoreEnv witnessR s witnessSigma ν →
        ∀ᵐ ω ∂(runMeasure alg_exp ν), totalCost witnessC ω.1 ≤ 100 := by
    intro s _ ν hν
    have _ : ∀ k j, IsProbabilityMeasure (ν k j) := hν.isProbabilityMeasure
    exact witnessAlg9_ae_totalCost ν (by norm_num)
  have hcost_exp2 : ∀ s : Fin 2 → ℝ, ‖WithLp.toLp (2 : ℝ≥0∞) (s - witnessS0)‖ ≤
        √(2 : ℝ) * lowerExpRadius 2 100 witnessSigma witnessC →
      ∀ ν, IsBoundedScoreEnv witnessR s witnessSigma ν →
        ∀ᵐ ω ∂(runMeasure alg_exp ν), totalCost witnessC ω.1 ≤ 100 := by
    intro s _ ν hν
    have _ : ∀ k j, IsProbabilityMeasure (ν k j) := hν.isProbabilityMeasure
    exact witnessAlg9_ae_totalCost ν (by norm_num)
  have hexp1 := lower_bound_exp_lintegral (p := 2) alg_exp (by norm_num)
    witnessS0_mem_Ioo witnessSigma_pos witnessSigma_sq_le_betaRadius witnessC_pos hB1 hcost_exp1
  have hexp1_int := lower_bound_exp_integral (p := 2) alg_exp (by norm_num)
    witnessS0_mem_Ioo witnessSigma_pos witnessSigma_sq_le_betaRadius witnessC_pos hB1 hcost_exp1
    (fun s _ ν hν ↦ (witnessAlg9_bounded_integrable s ν hν).1)
  have hexp2 := lower_bound_exp_moment_lintegral (p := 2) (B := 100) alg_exp
    (by norm_num) (by norm_num) witnessS0_mem_Ioo witnessSigma_pos witnessSigma_sq_le_betaRadius
    witnessC_pos (by rw [ENNReal.toReal_ofNat]; exact hB2)
    (by rwa [ENNReal.toReal_ofNat])
  have hexp2_int := lower_bound_exp_moment_integral (p := 2) (B := 100) alg_exp
    (by norm_num) (by norm_num) witnessS0_mem_Ioo witnessSigma_pos witnessSigma_sq_le_betaRadius
    witnessC_pos (by rw [ENNReal.toReal_ofNat]; exact hB2)
    (by rwa [ENNReal.toReal_ofNat])
    (fun s _ ν hν ↦ (witnessAlg9_bounded_integrable s ν hν).2)
  exact ⟨⟨by norm_num [witnessR], by norm_num [B_whp], hδ, witnessS0_mem_Ioo, witnessSigma_pos,
      witnessSigma_sq_le_betaRadius, witnessC_pos, hε_pos, le_rfl,
      halg_whp, hwhp_conc⟩, hB1, hB2, hcost_exp2, hexp1, hexp1_int, hexp2, hexp2_int⟩

/-- Joint non-vacuity witness for the Gaussian-score results on `K = 2, J = 2`:
repaired Lemma F.3 (`gaussian_sample_variance_concentration`), repaired Theorem F.4
(`estIvweGaussian_budgetEfficient`), repaired Theorem F.5 (`lower_bound_whp_gaussian`),
Theorem F.6 (`gaussian_global_exp_lower_lintegral`, `gaussian_global_exp_lower_integral`,
`gaussian_global_moment_lower_lintegral`, `gaussian_global_moment_lower_integral`),
repaired Theorem F.7 (`ivwe_gaussian_optimalAlloc_lp_moment_le`), and Theorem F.8
(`gaussian_van_trees_lower_lintegral`, `gaussian_van_trees_lower_integral`) on a genuine `T = 9`
querying algorithm (`ivweAlgorithm ![![5, 0], ![4, 0]] witnessSigma 9`, `B = 9`) with finite
integrable risk across all `s : Fin 2 → ℝ`. -/
theorem gaussian_witness_nondegenerate :
    let P : Measure (Fin 2 × Fin 2 × Fin 16 → ℝ) :=
      Measure.pi fun i ↦ gaussianScoreEnv witnessS0 witnessSigma i.1 i.2.1
    let X : Fin 2 → Fin 2 → Fin 16 → (Fin 2 × Fin 2 × Fin 16 → ℝ) → ℝ :=
      fun k j n ω ↦ ω (k, j, n)
    let ε₀ : ℝ := Real.log (2 * 2 * 2 / (1 / 2))
    let N_whp : Fin 2 → Fin 2 → ℕ := ![![10000, 0], ![10000, 0]]
    let alg9 := ivweAlgorithm ![![5, 0], ![4, 0]] witnessSigma 9
    (1 - (1 / 2 : ℝ) ≤ P.real {ω | ∀ (k : Fin 2) (j : Fin 2),
      (sampleSumSqDev (fun n ↦ X k j n ω) / ((16 : ℝ) - 1)) /
          (1 + 2 * √(ε₀ / ((16 : ℕ) - 1)) + 2 * ε₀ / ((16 : ℕ) - 1)) ≤
        (witnessSigma k j) ^ 2 ∧
      (witnessSigma k j) ^ 2 ≤
        (sampleSumSqDev (fun n ↦ X k j n ω) / ((16 : ℝ) - 1)) /
          (1 - 2 * √(ε₀ / ((16 : ℕ) - 1)))}) ∧
    (let N₀ : ℕ := 1 + ⌈16 * Real.log (4 * 2 * 2 / (1 / 2))⌉₊
      ∃ ε : ℝ → ℝ,
        (∀ᶠ B in atTop, 0 < ε B ∧
          IsGaussianBudgetEfficient (estIvweGaussianAlgorithm 2 witnessC B N₀) witnessS0
            witnessSigma witnessC 2 B (1 / 2) (ε B)) ∧
        (fun B : ℝ ↦ ε B - √(13 * optimalAllocObj 2 witnessSigma witnessC *
            Real.log (4 * 2 / (1 / 2)) / (2 * B)))
          =O[atTop]
        (fun B : ℝ ↦ √(optimalAllocObj 2 witnessSigma witnessC) *
          (Real.log (2 * 2 / (1 / 2))) ^ (3 / 2 : ℝ) / B ^ (3 / 2 : ℝ))) ∧
    ((∀ s' : Fin 2 → ℝ, ‖WithLp.toLp (2 : ℝ≥0∞) (s' - witnessS0)‖ ≤ 2 * (1 : ℝ) →
        IsGaussianBudgetEfficient (ivweAlgorithm N_whp witnessSigma 20000) s' witnessSigma witnessC
          2 20000 (Real.exp (-2)) 1) ∧
      √(Real.log (1 / Real.exp (-2)) / (whpGaussianLowerConst2 * 20000) *
        optimalAllocObj ⊤ witnessSigma witnessC) ≤ 1) ∧
    (ENNReal.ofReal (√(2 / Real.pi) * √(optimalAllocObj 2 witnessSigma witnessC / 9)) ≤
      ⨆ s : Fin 2 → ℝ, ∫⁻ ω, ENNReal.ofReal ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖
        ∂runMeasure alg9 (gaussianScoreEnv s witnessSigma)) ∧
    (√(2 / Real.pi) * √(optimalAllocObj 2 witnessSigma witnessC / 9) ≤
      ⨆ s : Fin 2 → ℝ, ∫ ω, ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖
        ∂runMeasure alg9 (gaussianScoreEnv s witnessSigma)) ∧
    (ENNReal.ofReal (gaussianMomentConst (2 : ℝ≥0∞).toReal *
        √(optimalAllocObj 2 witnessSigma witnessC / 9)) ≤
      (⨆ s : Fin 2 → ℝ, ∫⁻ ω, ENNReal.ofReal (‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖ ^
        (2 : ℝ≥0∞).toReal)
        ∂runMeasure alg9 (gaussianScoreEnv s witnessSigma)) ^ (1 / (2 : ℝ≥0∞).toReal)) ∧
    (gaussianMomentConst (2 : ℝ≥0∞).toReal * √(optimalAllocObj 2 witnessSigma witnessC / 9) ≤
      (⨆ s : Fin 2 → ℝ, ∫ ω, ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖ ^ (2 : ℝ≥0∞).toReal
        ∂runMeasure alg9 (gaussianScoreEnv s witnessSigma)) ^ (1 / (2 : ℝ≥0∞).toReal)) ∧
    (∫ ω, ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - witnessS0)‖ ^ (2 : ℝ≥0∞).toReal
        ∂runMeasure alg9 (gaussianScoreEnv witnessS0 witnessSigma)) ^ (1 / (2 : ℝ≥0∞).toReal) ≤
      gaussianMomentConst (2 : ℝ≥0∞).toReal * √(optimalAllocObj 2 witnessSigma witnessC / 9) ∧
    (ENNReal.ofReal (√(2 * Real.pi * Real.exp 1) /
        InformationTheory.lpMaxEntropyConst (2 : ℝ≥0∞).toReal *
        √(optimalAllocObj 2 witnessSigma witnessC / 9)) ≤
      (⨆ s : Fin 2 → ℝ, ∫⁻ ω, ENNReal.ofReal (‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖ ^
        (2 : ℝ≥0∞).toReal)
        ∂runMeasure alg9 (gaussianScoreEnv s witnessSigma)) ^ (1 / (2 : ℝ≥0∞).toReal)) ∧
    (√(2 * Real.pi * Real.exp 1) / InformationTheory.lpMaxEntropyConst (2 : ℝ≥0∞).toReal *
        √(optimalAllocObj 2 witnessSigma witnessC / 9) ≤
      (⨆ s : Fin 2 → ℝ, ∫ ω, ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖ ^ (2 : ℝ≥0∞).toReal
        ∂runMeasure alg9 (gaussianScoreEnv s witnessSigma)) ^ (1 / (2 : ℝ≥0∞).toReal)) := by
  intro P X ε₀ N_whp alg9
  have hind : ∀ k j, iIndepFun (X k j) P := fun k j ↦
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).precomp fun n₁ n₂ h ↦
      Prod.ext_iff.mp (Prod.ext_iff.mp h).2 |>.2
  have hlaw : ∀ k j n, HasLaw (X k j n) (gaussianScoreEnv witnessS0 witnessSigma k j) P :=
    fun k j n ↦ (MeasureTheory.measurePreserving_eval
      (fun i : Fin 2 × Fin 2 × Fin 16 ↦ gaussianScoreEnv witnessS0 witnessSigma i.1 i.2.1)
      (k, j, n)).hasLaw
  have hN₀ : 4 * Real.log (2 * 2 * 2 / (1 / 2)) < ((16 : ℕ) : ℝ) - 1 := by
    have hlog16 : Real.log (2 * 2 * 2 / (1 / 2)) < 3 := by
      rw [show (2 * 2 * 2 / (1 / 2) : ℝ) = 16 by norm_num,
        Real.log_lt_iff_lt_exp (by norm_num)]
      have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have h2 : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := by gcongr
      rw [← Real.exp_nat_mul, mul_one] at h2
      linarith
    norm_num; linarith
  have hf3 := gaussian_sample_variance_concentration witnessS0 (δ := (1 / 2 : ℝ))
    (by norm_num) witnessSigma_pos hind hlaw hN₀
  have hf4 := estIvweGaussian_budgetEfficient (K := 2) (J := 2) (p := 2) witnessS0
    (δ := (1 / 2 : ℝ)) (by norm_num) witnessSigma_pos witnessC_pos
  have hδ : Real.exp (-2) ∈ Ioc (0 : ℝ) (Real.exp (-2)) := ⟨Real.exp_pos _, le_rfl⟩
  have hδ01 : Real.exp (-2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨hδ.1, witness_exp_neg_two_lt_half.trans (by norm_num)⟩
  have hposN : ∀ k : Fin 2, ∃ j : Fin 2, 0 < N_whp k j := fun k ↦ by
    fin_cases k
    · exact ⟨0, by norm_num [N_whp]⟩
    · exact ⟨0, by norm_num [N_whp]⟩
  have hcostN : ∑ j : Fin 2, witnessC j * ∑ k : Fin 2, (N_whp k j : ℝ) ≤ 20000 := by
    simp [Fin.sum_univ_two, witnessC, N_whp]; norm_num
  have hTN : ∑ k : Fin 2, ∑ j : Fin 2, N_whp k j ≤ 20000 := by
    simp [Fin.sum_univ_two, N_whp]
  have halg_g : ∀ s' : Fin 2 → ℝ, ‖WithLp.toLp (2 : ℝ≥0∞) (s' - witnessS0)‖ ≤ 2 * (1 : ℝ) →
      IsGaussianBudgetEfficient (ivweAlgorithm N_whp witnessSigma 20000) s' witnessSigma witnessC
        2 20000 (Real.exp (-2)) 1 := by
    intro s' _
    have hbase := ivwe_gaussian_budgetEfficient (p := 2) s' (by norm_num) hδ01
      witnessSigma_pos witnessC_pos hcostN hposN hTN
    obtain ⟨ha, _⟩ := whpWitness_allocObj_lt
    have hlog := whpWitness_log_lt
    have hle1 : √(2 * allocObjective 2 witnessSigma witnessC (budgetWeights witnessC 20000 N_whp) *
        Real.log (2 * (2 : ℝ) / Real.exp (-2)) / 20000) ≤ 1 := by
      rw [← Real.sqrt_one]
      refine Real.sqrt_le_sqrt ?_
      have halloc_nn :
          0 ≤ allocObjective 2 witnessSigma witnessC (budgetWeights witnessC 20000 N_whp) := by
        rw [allocObjective_def]; exact sq_nonneg _
      have hmul : 2 * allocObjective 2 witnessSigma witnessC (budgetWeights witnessC 20000 N_whp) *
          Real.log (2 * (2 : ℝ) / Real.exp (-2)) < 2 * (1 / 4) * 4 :=
        mul_lt_mul'' (mul_lt_mul_of_pos_left ha two_pos) hlog
          (mul_nonneg two_pos.le halloc_nn)
          (Real.log_pos (by rw [one_lt_div hδ01.1]; linarith [hδ01.2])).le
      linarith
    rw [isGaussianBudgetEfficient_iff] at hbase ⊢
    exact isEnvBudgetEfficient_mono_eps hle1 hbase
  have hf5 := (lower_bound_whp_gaussian (by norm_num) hδ witnessSigma_pos witnessC_pos
    one_pos halg_g).2 le_rfl
  have hcost9 : ∀ s : Fin 2 → ℝ,
      ∀ᵐ ω ∂(runMeasure alg9 (gaussianScoreEnv s witnessSigma)), totalCost witnessC ω.1 ≤ 9 :=
    fun s ↦ witnessAlg9_ae_totalCost (gaussianScoreEnv s witnessSigma) le_rfl
  have hint1 : ∀ s : Fin 2 → ℝ,
      Integrable (fun ω ↦ ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖)
        (runMeasure alg9 (gaussianScoreEnv s witnessSigma)) :=
    fun s ↦ (witnessAlg9_gaussian_integrable_and_eq s).1
  have hint2 : ∀ s : Fin 2 → ℝ,
      Integrable (fun ω ↦ ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖ ^ (2 : ℝ≥0∞).toReal)
        (runMeasure alg9 (gaussianScoreEnv s witnessSigma)) :=
    fun s ↦ (witnessAlg9_gaussian_integrable_and_eq s).2.1
  have hbdd1 : BddAbove (Set.range fun s : Fin 2 → ℝ ↦
      ∫ ω, ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖
        ∂(runMeasure alg9 (gaussianScoreEnv s witnessSigma))) :=
    ⟨409 / 400, by
      rintro _ ⟨s, rfl⟩
      exact (witnessAlg9_gaussian_integrable_and_eq s).2.2.2⟩
  have hbdd2 : BddAbove (Set.range fun s : Fin 2 → ℝ ↦
      ∫ ω, ‖WithLp.toLp (2 : ℝ≥0∞) (ω.2 - s)‖ ^ (2 : ℝ≥0∞).toReal
        ∂(runMeasure alg9 (gaussianScoreEnv s witnessSigma))) :=
    ⟨9 / 400, by
      rintro _ ⟨s, rfl⟩
      exact (witnessAlg9_gaussian_integrable_and_eq s).2.2.1.le⟩
  have hf6_exp_lin := gaussian_global_exp_lower_lintegral (K := 2) (J := 2) (p := 2)
    alg9 (B := (9 : ℝ)) (by norm_num) witnessSigma_pos witnessC_pos hcost9
  have hf6_exp_int := gaussian_global_exp_lower_integral (K := 2) (J := 2) (p := 2)
    alg9 (B := (9 : ℝ)) (by norm_num) witnessSigma_pos witnessC_pos hcost9 hint1 hbdd1
  have hf6_mom_lin := gaussian_global_moment_lower_lintegral (K := 2) (J := 2) (p := 2)
    (by norm_num) alg9 (B := (9 : ℝ)) (by norm_num) witnessSigma_pos witnessC_pos hcost9
  have hf6_mom_int := gaussian_global_moment_lower_integral (K := 2) (J := 2) (p := 2)
    (by norm_num) alg9 (B := (9 : ℝ)) (by norm_num) witnessSigma_pos witnessC_pos hcost9
    hint2 hbdd2
  have horacle : ∀ k j : Fin 2,
      witnessC j * ((![![5, 0], ![4, 0]] k j : ℕ) : ℝ) / 9 =
        oracleAlloc 2 witnessSigma witnessC k j := fun k j ↦ by
    rw [witness_oracleAlloc_two k j]
    fin_cases k <;> fin_cases j <;> norm_num [witnessC]
  have hT : ∑ k : Fin 2, ∑ j : Fin 2, ![![5, 0], ![4, 0]] k j ≤ 9 := by
    simp [Fin.sum_univ_two]
  have hf7 := ivwe_gaussian_optimalAlloc_lp_moment_le (p := 2) (by norm_num) witnessS0
    (by norm_num) witnessSigma_pos witnessC_pos horacle hT
  have hf8_lin := gaussian_van_trees_lower_lintegral (K := 2) (J := 2) (p := 2) (by norm_num)
    alg9 (B := (9 : ℝ)) (by norm_num) witnessSigma_pos witnessC_pos hcost9
  have hf8_int := gaussian_van_trees_lower_integral (K := 2) (J := 2) (p := 2) (by norm_num)
    alg9 (B := (9 : ℝ)) (by norm_num) witnessSigma_pos witnessC_pos hcost9 hint2 hbdd2
  exact ⟨hf3, hf4, ⟨halg_g, hf5⟩, hf6_exp_lin, hf6_exp_int, hf6_mom_lin, hf6_mom_int,
    hf7, hf8_lin, hf8_int⟩

end Papers.arxiv_2605_23362
