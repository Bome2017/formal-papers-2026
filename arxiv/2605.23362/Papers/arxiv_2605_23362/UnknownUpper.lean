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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2605_23362.UnknownConcentration

import Mathlib.Analysis.Asymptotics.Ring

/-!
# Finite-Sample and Asymptotic Error Rates for Est-IVWE

Section 4 (`004UnknownUpper.tex`) and Appendix B (`902Proof-Unknown.tex`) upper bounds for
**Est-IVWE** (`arXiv:2605.23362v1`): `estIvwe_good_fiber_bad_le`,
`estIvwe_budgetEfficient_explicit`, and `\label{thm:est-ivwe}` (`estIvwe_budgetEfficient`,
`estIvwe_budgetEfficient_of_two_le`, `estIvwe_budgetEfficient_of_lt_two`).
Source correspondence: `004UnknownUpper.tex` (`estIvweExplorePulls`, `estIvweBias`,
`estIvwe_budgetEfficient*`), `902Proof-Unknown.tex` (`estIvwe_good_fiber_bad_le`,
`estIvwe_budgetEfficient_explicit`). Formalization notes: None.
-/

public section

namespace Papers.arxiv_2605_23362

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Estimator disintegration and good Phase-I fiber error bound -/

private noncomputable def estIvweFn {K J : ℕ} [NeZero J] (c : Fin J → ℝ) (B : ℝ) (N₀ : ℕ)
    (τ : ℝ) (h : Hist K J (K * J * N₀ + phaseTwoHorizon K c B N₀)) : Fin K → ℝ :=
  histIvweEstimator (fun k j ↦ τ + phaseOneStdDev h k j) (phaseTwoHist h)

private lemma measurable_estIvweFn {K J : ℕ} [NeZero J] (c : Fin J → ℝ) (B : ℝ) (N₀ : ℕ)
    (τ : ℝ) : Measurable (@estIvweFn K J _ c B N₀ τ) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  simp_rw [estIvweFn, histIvweEstimator_apply, ivweCombine_def]
  exact Measurable.mul ((Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_from_top.comp ((measurable_pullCount k j).comp measurable_phaseTwoHist)).div
      ((measurable_const.add (measurable_phaseOneStdDev k j)).pow_const 2)).inv)
    (Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_from_top.comp ((measurable_pullCount k j).comp measurable_phaseTwoHist)).mul
        ((measurable_histPairMean k j).comp measurable_phaseTwoHist)).div
        ((measurable_const.add (measurable_phaseOneStdDev k j)).pow_const 2))

private lemma runMeasure_estIvweAlgorithm {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (c : Fin J → ℝ)
    (B : ℝ) (N₀ : ℕ) (τ : ℝ) (ν : Fin K → Fin J → Measure ℝ)
    [∀ k j, IsProbabilityMeasure (ν k j)] :
    runMeasure (estIvweAlgorithm p c B N₀ τ) ν =
      (trajMeasure (estIvweAlgorithm p c B N₀ τ) ν).map (fun h ↦ (h, estIvweFn c B N₀ τ h)) := by
  have hest : (estIvweAlgorithm p c B N₀ τ).estimator =
      Kernel.deterministic (estIvweFn c B N₀ τ) (measurable_estIvweFn (K := K) c B N₀ τ) := by
    ext h s hs; rw [estIvweAlgorithm_estimator_apply, Kernel.deterministic_apply]; rfl
  rw [runMeasure_def, hest, Measure.compProd_deterministic]

/-- Finite-sample Phase-II error bound `ε` produced by `estIvwe_error_algebra`. -/
noncomputable def estIvweErr {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (R δ B B' η τ : ℝ)
    (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ) : ℝ :=
  let L₂ := Real.log (4 * (K : ℝ) / δ); let q := 2 * allocExp p
  √(2 * L₂ / B) * (1 + η) * (1 + (B - B') / B) *
      (√(optimalAllocObj p σ c) + estIvweConst1 p σ c * τ + estIvweConst2 p σ c * τ ^ q) +
    (2 * R * L₂ / B') * (optimalAllocObj p σ c * τ ^ (-2 : ℝ) + (estIvweConst1 p σ c) ^ 2 +
      (estIvweConst2 p σ c) ^ 2 * τ ^ (2 * q - 2))

lemma estIvweErr_def {K J : ℕ} [NeZero J] (p : ℝ≥0∞) (R δ B B' η τ : ℝ)
    (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ) :
    estIvweErr p R δ B B' η τ σ c =
      √(2 * Real.log (4 * (K : ℝ) / δ) / B) * (1 + η) * (1 + (B - B') / B) *
          (√(optimalAllocObj p σ c) + estIvweConst1 p σ c * τ +
            estIvweConst2 p σ c * τ ^ (2 * allocExp p)) +
        (2 * R * Real.log (4 * (K : ℝ) / δ) / B') * (optimalAllocObj p σ c * τ ^ (-2 : ℝ) +
          (estIvweConst1 p σ c) ^ 2 +
          (estIvweConst2 p σ c) ^ 2 * τ ^ (2 * (2 * allocExp p) - 2)) := by rfl

lemma estIvweErr_pos {K J : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {R δ B B' η τ : ℝ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} (hR : 0 < R)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hB : 0 < B) (hB' : 0 < B') (hB'_le : B' ≤ B) (hη : 0 ≤ η)
    (hτ : 0 < τ) (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) :
    0 < estIvweErr p R δ B B' η τ σ c := by
  rw [estIvweErr_def]
  have hL₂ : 0 < Real.log (4 * (K : ℝ) / δ) := log_mul_pos_of_Ioo (by norm_num) hδ
  have h𝒜 := optimalAllocObj_pos p hσ hc
  have hC₁ := estIvweConst1_nonneg hp σ c; have hC₂ := estIvweConst2_nonneg hp σ c
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity))
    (by linarith)) (add_pos_of_pos_of_nonneg one_pos (div_nonneg (sub_nonneg.mpr hB'_le) hB.le)))
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr h𝒜)
      (mul_nonneg hC₁ hτ.le)) (mul_nonneg hC₂ (Real.rpow_nonneg hτ.le _))))
    (by positivity [h𝒜.le, Real.rpow_nonneg hτ.le (-2 : ℝ),
      Real.rpow_nonneg hτ.le (2 * (2 * allocExp p) - 2)])

/-- **Good-fiber Phase-II bound**: on a Phase-I prefix `h₁` in `G₁`, the Phase-II kernel
places at most `δ / 2` probability on exceeding `estIvweErr`. -/
theorem estIvwe_good_fiber_bad_le {K J N₀ : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {R B B' δ τ η : ℝ} {s : Fin K → ℝ} {σ : Fin K → Fin J → ℝ}
    {c : Fin J → ℝ} {ν : Fin K → Fin J → Measure ℝ}
    (hR : 0 < R) (hB : 0 < B) (hB' : 0 < B')
    (hB'_eq : B' = B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j)
    (hB'_le : B' ≤ B) (hB_half : B - B' ≤ B / 2)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j)
    (hτ : 0 < τ) (hη : η ∈ Icc (0 : ℝ) (1 / 2)) (hν : IsBoundedScoreEnv R s σ ν)
    (h₁ : Hist K J (K * J * N₀))
    (hg₁ : ∀ k j, σ k j ≤ τ + prefixPhaseOneStdDev le_rfl h₁ k j ∧
      τ + prefixPhaseOneStdDev le_rfl h₁ k j ≤ σ k j + 2 * τ)
    (hfloor : let σ_bar := fun k j ↦ τ + prefixPhaseOneStdDev le_rfl h₁ k j
      ∀ k : Fin K, (1 - η) * (B' * oracleAlloc p σ_bar c k (optimalJudge σ_bar c k) /
          c (optimalJudge σ_bar c k)) ≤
        (phaseTwoPulls p c B' σ_bar k (optimalJudge σ_bar c k) : ℝ)) :
    let T₂ := phaseTwoHorizon K c B N₀
    let σ_bar := fun k j ↦ τ + prefixPhaseOneStdDev le_rfl h₁ k j
    let ker₂ := twoPhaseKernel p c B N₀ (fun σ_hat k j ↦ τ + σ_hat k j)
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun j ↦
        measurable_const.add ((measurable_pi_apply j).comp (measurable_pi_apply k))) ν T₂ le_rfl
    (ker₂ h₁) {h₂ : Hist K J T₂ |
        estIvweErr p R δ B B' η τ σ c < ‖WithLp.toLp p (histIvweEstimator σ_bar h₂ - s)‖} ≤
      ENNReal.ofReal (δ / 2) := by
  classical
  intro T₂ σ_bar ker₂; have : ∀ k j, IsProbabilityMeasure (ν k j) := hν.isProbabilityMeasure
  let jhat := optimalJudge σ_bar c; let N₂ := phaseTwoPulls p c B' σ_bar
  have hσ_bar_pos : ∀ k j, 0 < σ_bar k j := fun k j ↦ (hσ k j).trans_le (hg₁ k j).1
  have hτ_le : ∀ k j, τ ≤ σ_bar k j := fun k j ↦
    le_add_of_nonneg_right (by rw [prefixPhaseOneStdDev_apply]; exact Real.sqrt_nonneg _)
  have hT₂ := (phaseTwo_cost_le (p := p) hc hB'.le hB'_eq σ_bar).1
  have hN₂_zero : ∀ k j, j ≠ jhat k → N₂ k j = 0 := fun k j hj ↦ by
    simp [N₂, phaseTwoPulls_apply, oracleAlloc_apply, jhat, hj]
  have hN₂_pos : ∀ k, 0 < N₂ k (jhat k) := fun k ↦ Nat.cast_pos.mp <|
    (mul_pos (by linarith [hη.2]) (div_pos (mul_pos hB' (by
      simp only [oracleAlloc_apply, ↓reduceIte]
      exact div_pos (Real.rpow_pos_of_pos (minCostVar_pos hσ_bar_pos hc k) _)
        (Finset.sum_pos (fun k' _ ↦ Real.rpow_pos_of_pos (minCostVar_pos hσ_bar_pos hc k') _)
          Finset.univ_nonempty))) (hc _))).trans_le (hfloor k)
  let Q := Measure.pi fun i : Fin T₂ ↦ obsKernel ν (scheduledAction N₂ i.1)
  let emb₂ : (Fin T₂ → ℝ) → Hist K J T₂ := fun x i ↦ (scheduledAction N₂ i.1, x i)
  have hemb₂ : Measurable emb₂ :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.prodMk (measurable_pi_apply i)
  let L₂ := Real.log (4 * (K : ℝ) / δ)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hL₂_pos : 0 < L₂ := log_mul_pos_of_Ioo (by norm_num) hδ
  let q₁ := fun k ↦ √(2 * L₂) * (σ k (jhat k) / √(N₂ k (jhat k) : ℝ))
  let q₂ := fun k ↦ (R * L₂ / 3) * (N₂ k (jhat k) : ℝ)⁻¹; let q := fun k ↦ q₁ k + q₂ k
  have hsum0 (k : Fin K) (f : Fin J → ℝ) (hf : ∀ j, j ≠ jhat k → f j = 0) :
      ∑ j, f j = f (jhat k) :=
    Finset.sum_eq_single _ (fun j _ hj ↦ hf j hj) (fun h ↦ absurd (Finset.mem_univ _) h)
  have hest_eq : ∀ x k, histIvweEstimator σ_bar (emb₂ x) k =
      histIvweEstimator (fun _ _ ↦ 1) (emb₂ x) k := fun x k ↦ by
    have hpc : ∀ j, pullCount (emb₂ x) k j = N₂ k j :=
      fun j ↦ pullCount_of_scheduledAction hT₂ (fun _ ↦ rfl) k j
    rw [histIvweEstimator_apply, histIvweEstimator_apply,
      ivweCombine_single_judge (hpc (jhat k) ▸ hN₂_pos k) (fun j hj ↦ (hpc j).trans
        (hN₂_zero k j hj)) (hσ_bar_pos k _).ne',
      ivweCombine_single_judge (hpc (jhat k) ▸ hN₂_pos k) (fun j hj ↦ (hpc j).trans
        (hN₂_zero k j hj)) one_ne_zero]
  have htail : ∀ k : Fin K, Q.real {x : Fin T₂ → ℝ |
      q k < |histIvweEstimator σ_bar (emb₂ x) k - s k|} ≤ δ / (2 * (K : ℝ)) := fun k ↦ by
    have hv_eq : (∑ j : Fin J, (N₂ k j : ℝ) / (1 : ℝ) ^ 2)⁻¹ ^ 2 *
        ∑ j : Fin J, (N₂ k j : ℝ) * (σ k j) ^ 2 / (1 : ℝ) ^ 4 =
        (σ k (jhat k)) ^ 2 / (N₂ k (jhat k) : ℝ) := by
      rw [hsum0 k _ (fun j hj ↦ by simp [hN₂_zero k j hj]),
        hsum0 k _ (fun j hj ↦ by simp [hN₂_zero k j hj])]
      simp only [one_pow, div_one]; field_simp [Nat.cast_ne_zero.mpr (hN₂_pos k).ne']
    have hsup_le : ∀ t ∈ Finset.univ.filter
        (fun t : Fin T₂ ↦ ∃ j : Fin J, scheduledAction N₂ t.1 = QueryAct.query k j),
        ivweStepWeight N₂ (fun _ _ ↦ 1) k t * R ≤ R / (N₂ k (jhat k) : ℝ) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; rcases ht with ⟨j, hact⟩
      rw [ivweStepWeight_of_query hact, hsum0 k _ (fun j' hj' ↦ by simp [hN₂_zero k j' hj'])]
      simp only [one_pow, div_one, mul_one]
      exact le_of_eq (by ring)
    have hquant : √(2 * ((σ k (jhat k)) ^ 2 / (N₂ k (jhat k) : ℝ)) * L₂) +
        (R / (N₂ k (jhat k) : ℝ) / 3) * L₂ = q k := by
      rw [show 2 * ((σ k (jhat k)) ^ 2 / (N₂ k (jhat k) : ℝ)) * L₂ =
          (2 * L₂) * ((σ k (jhat k)) ^ 2 / (N₂ k (jhat k) : ℝ)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hσ k _).le]
      dsimp [q, q₁, q₂]; ring
    have htail0 := measureReal_abs_histIvweEstimator_sub_gt_le (N := N₂)
      (σ_proxy := fun _ _ ↦ 1) (k := k) hR.le hν hT₂ (fun _ ↦ zero_lt_one) ⟨jhat k, hN₂_pos k⟩
      hv_eq.le (by positivity) hsup_le (by positivity) hL₂_pos.le
    rw [hquant] at htail0
    have hset : {x : Fin T₂ → ℝ | q k < |histIvweEstimator σ_bar (emb₂ x) k - s k|} =
        {x : Fin T₂ → ℝ | q k < |histIvweEstimator (fun _ _ ↦ 1)
          (fun t : Fin T₂ ↦ (scheduledAction N₂ t.1, x t)) k - s k|} := by
      ext x; simp only [mem_ofPred_eq]; rw [hest_eq x k]
    rw [hset]
    refine htail0.trans_eq ?_; dsimp [L₂]
    rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ.1)]
    field_simp [hK_pos.ne', hδ.1.ne']; norm_num
  have hnorm_q : ‖WithLp.toLp p q‖ ≤ estIvweErr p R δ B B' η τ σ c := by
    have halg := estIvwe_error_algebra (p := p) hB hB' hB'_le hB_half hσ hc hτ hτ_le hg₁ hη hfloor
    have h1 : ‖WithLp.toLp p q₁‖ ≤ √(2 * L₂ / B) * (1 + η) * (1 + (B - B') / B) *
        (√(optimalAllocObj p σ c) + estIvweConst1 p σ c * τ +
          estIvweConst2 p σ c * τ ^ (2 * allocExp p)) := by
      rw [show q₁ = fun k ↦ √(2 * L₂) * (σ k (jhat k) / √(N₂ k (jhat k) : ℝ)) from rfl,
        piLp_norm_const_mul (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left halg.1 (Real.sqrt_nonneg _)).trans_eq (by
        rw [← mul_assoc _ ((1 + η) * _ / √B), ← mul_div_assoc', Real.sqrt_div (by positivity) B]
        ring)
    have h2 : ‖WithLp.toLp p q₂‖ ≤ (2 * R * L₂ / B') * (optimalAllocObj p σ c * τ ^ (-2 : ℝ) +
        (estIvweConst1 p σ c) ^ 2 + (estIvweConst2 p σ c) ^ 2 * τ ^ (2 * (2 * allocExp p) - 2)) :=
      by rw [show q₂ = fun k ↦ (R * L₂ / 3) * (N₂ k (jhat k) : ℝ)⁻¹ from rfl,
          piLp_norm_const_mul (by positivity)]
         exact (mul_le_mul_of_nonneg_left halg.2 (by positivity)).trans_eq
          (by rw [← mul_assoc, show R * L₂ / 3 * (6 / B') = 2 * R * L₂ / B' by ring])
    exact (norm_add_le (WithLp.toLp p q₁) (WithLp.toLp p q₂)).trans (add_le_add h1 h2)
  let bad := ⋃ k : Fin K, {x : Fin T₂ → ℝ | q k < |histIvweEstimator σ_bar (emb₂ x) k - s k|}
  let S_bad := {h₂ : Hist K J T₂ |
    estIvweErr p R δ B B' η τ σ c < ‖WithLp.toLp p (histIvweEstimator σ_bar h₂ - s)‖}
  have hS_meas : MeasurableSet S_bad := measurableSet_lt measurable_const
    ((measurable_piLp_norm p).comp ((measurable_histIvweEstimator σ_bar).sub measurable_const))
  have hsub : emb₂ ⁻¹' S_bad ⊆ bad := fun x hx ↦ by
    by_contra hnot; simp only [bad, mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hnot
    exact hx.not_ge ((piLp_norm_mono fun k ↦ hnot k).trans hnorm_q)
  have hbad_le : Q.real bad ≤ δ / 2 := (measureReal_iUnion_fintype_le _).trans <|
    (Finset.sum_le_sum fun k _ ↦ htail k).trans_eq <| by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hK_pos.ne']
  rw [show ker₂ h₁ = Q.map emb₂ from by
      rw [twoPhaseKernel_apply, trajPrefixMeasure_ivweAlgorithm, ← hB'_eq],
    Measure.map_apply hemb₂ hS_meas, ← ofReal_measureReal (measure_ne_top Q _)]
  exact ENNReal.ofReal_le_ofReal ((measureReal_mono hsub).trans hbad_le)

/-! ### 2. Finite-sample budget efficiency (`estIvwe_budgetEfficient_explicit`) -/

private noncomputable def estIvweFloorConst (K J : ℕ) [NeZero K] [NeZero J] (p : ℝ≥0∞)
    (σ : Fin K → Fin J → ℝ) (c : Fin J → ℝ) (τ₀ : ℝ) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty (minCostVar σ c)) ^ allocExp p /
    ((Finset.univ.sup' Finset.univ_nonempty c) * (K : ℝ) *
      (Finset.univ.sup' Finset.univ_nonempty fun k : Fin K ↦
        c (optimalJudge σ c k) * (σ k (optimalJudge σ c k) + 2 * τ₀) ^ 2) ^ allocExp p)

private lemma estIvweFloorConst_pos {K J : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ} {τ₀ : ℝ}
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) (hτ₀ : 0 ≤ τ₀) :
    0 < estIvweFloorConst K J p σ c τ₀ := by
  dsimp only [estIvweFloorConst]
  obtain ⟨k₁, _, hk₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (minCostVar σ c)
  obtain ⟨k₂, _, hk₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k' : Fin K ↦ c (optimalJudge σ c k') * (σ k' (optimalJudge σ c k') + 2 * τ₀) ^ 2)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty c
  have h1 := hk₁ ▸ minCostVar_pos hσ hc k₁; have h3 := hj₀ ▸ hc j₀
  have h2 : 0 < Finset.univ.sup' Finset.univ_nonempty fun k' : Fin K ↦
      c (optimalJudge σ c k') * (σ k' (optimalJudge σ c k') + 2 * τ₀) ^ 2 := by
    rw [hk₂]; positivity [hc (optimalJudge σ c k₂), hσ k₂ (optimalJudge σ c k₂)]
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K); have hα := allocExp_pos hp; positivity

private lemma phaseTwoPulls_floor_of_sandwich {K J : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞}
    (hp : 1 ≤ p) {σ σ_bar : Fin K → Fin J → ℝ} {c : Fin J → ℝ} {B' η τ₀ : ℝ}
    (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) (hη : η ∈ Ioc (0 : ℝ) (1 / 2))
    (hsand : ∀ k j, σ k j ≤ σ_bar k j ∧ σ_bar k j ≤ σ k j + 2 * τ₀)
    (hB'_lb : (1 / η) / estIvweFloorConst K J p σ c τ₀ ≤ B') :
    ∀ k : Fin K, (1 - η) * (B' * oracleAlloc p σ_bar c k (optimalJudge σ_bar c k) /
        c (optimalJudge σ_bar c k)) ≤
      (phaseTwoPulls p c B' σ_bar k (optimalJudge σ_bar c k) : ℝ) := by
  intro k; dsimp only [estIvweFloorConst] at hB'_lb
  let α := allocExp p; have hα := allocExp_pos hp
  let jhat := optimalJudge σ_bar c; let mhat := minCostVar σ_bar c
  let m_min := Finset.univ.inf' Finset.univ_nonempty (minCostVar σ c)
  let M₀ := Finset.univ.sup' Finset.univ_nonempty fun k' : Fin K ↦
    c (optimalJudge σ c k') * (σ k' (optimalJudge σ c k') + 2 * τ₀) ^ 2
  have hσ_bar_pos : ∀ k' j, 0 < σ_bar k' j := fun k' j ↦ (hσ k' j).trans_le (hsand k' j).1
  have hmhat_pos := minCostVar_pos hσ_bar_pos hc
  have hτ₀ : 0 ≤ τ₀ := by have := (hsand k 0).1.trans (hsand k 0).2; linarith
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (minCostVar σ c)
  have hm_min_pos : 0 < m_min := by dsimp [m_min]; rw [hk₀]; exact minCostVar_pos hσ hc k₀
  obtain ⟨k₂, _, hk₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k' : Fin K ↦ c (optimalJudge σ c k') * (σ k' (optimalJudge σ c k') + 2 * τ₀) ^ 2)
  have hM₀_pos : 0 < M₀ := by
    dsimp [M₀]; rw [hk₂]; positivity [hc (optimalJudge σ c k₂), hσ k₂ (optimalJudge σ c k₂)]
  have hm_lb : m_min ^ α ≤ mhat k ^ α := Real.rpow_le_rpow hm_min_pos.le
    ((Finset.inf'_le (minCostVar σ c) (Finset.mem_univ k)).trans
      ((minCostVar_le σ c k (jhat k)).trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hσ k (jhat k)).le (hsand k (jhat k)).1 2) (hc _).le).trans_eq
        (minCostVar_def σ_bar c k).symm))) hα.le
  have hShat_ub : ∑ k' : Fin K, mhat k' ^ α ≤ (K : ℝ) * M₀ ^ α :=
    (Finset.sum_le_sum fun k' _ ↦ Real.rpow_le_rpow (hmhat_pos k').le
      ((minCostVar_le σ_bar c k' (optimalJudge σ c k')).trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hσ_bar_pos k' _).le (hsand k' _).2 2) (hc _).le).trans
          (Finset.le_sup' (fun k'' : Fin K ↦ c (optimalJudge σ c k'') *
            (σ k'' (optimalJudge σ c k'') + 2 * τ₀) ^ 2) (Finset.mem_univ k')))) hα.le).trans_eq
      (show (∑ _ : Fin K, M₀ ^ α) = _ by simp)
  have hdiv_lb : m_min ^ α / ((K : ℝ) * M₀ ^ α) ≤ oracleAlloc p σ_bar c k (jhat k) := by
    simp only [oracleAlloc_apply, jhat, ↓reduceIte]
    exact div_le_div₀ (Real.rpow_nonneg (hmhat_pos k).le _) hm_lb
      (Finset.sum_pos (fun k' _ ↦ Real.rpow_pos_of_pos (hmhat_pos k') α) Finset.univ_nonempty)
      hShat_ub
  have hB' := lt_of_lt_of_le (div_pos (one_div_pos.mpr hη.1)
    (estIvweFloorConst_pos hp hσ hc hτ₀)) hB'_lb
  have hmul : (1 / η) * (Finset.univ.sup' Finset.univ_nonempty c) ≤
      B' * (m_min ^ α / ((K : ℝ) * M₀ ^ α)) := by
    rw [div_div_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos hm_min_pos α)] at hB'_lb
    rw [mul_div_assoc', le_div_iff₀
      (mul_pos (Nat.cast_pos.mpr (NeZero.pos K)) (Real.rpow_pos_of_pos hM₀_pos α))]; linarith
  have hηr : 1 ≤ (B' * oracleAlloc p σ_bar c k (jhat k) / c (jhat k)) * η :=
    (div_le_iff₀ hη.1).mp ((le_div_iff₀ (hc (jhat k))).mpr (((mul_le_mul_of_nonneg_left
      (Finset.le_sup' c (Finset.mem_univ (jhat k))) (one_div_pos.mpr hη.1).le).trans hmul).trans
        (mul_le_mul_of_nonneg_left hdiv_lb hB'.le)))
  rw [phaseTwoPulls_apply]
  linarith [Nat.lt_floor_add_one (B' * oracleAlloc p σ_bar c k (jhat k) / c (jhat k)),
    show (1 - η) * (B' * oracleAlloc p σ_bar c k (jhat k) / c (jhat k)) =
      B' * oracleAlloc p σ_bar c k (jhat k) / c (jhat k) -
      (B' * oracleAlloc p σ_bar c k (jhat k) / c (jhat k)) * η by ring]

/-- **Finite-Sample `(B, δ, ℓ_p)`-Budget Efficiency of Est-IVWE** (`902Proof-Unknown.tex`). -/
theorem estIvwe_budgetEfficient_explicit {K J N₀ : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {R B δ τ η : ℝ} {s : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    (hR : 0 < R) (hN₀ : 2 ≤ N₀) (hδ : δ ∈ Ioo (0 : ℝ) 1) (hσ : ∀ k j, 0 < σ k j)
    (hc : ∀ j, 0 < c j)
    (hτ_lb : R * √(2 * Real.log (4 * (K : ℝ) * (J : ℝ) / δ) / ((N₀ : ℝ) - 1)) ≤ τ)
    (hB_half : (N₀ : ℝ) * (K : ℝ) * (∑ j : Fin J, c j) ≤ B / 2)
    (hB_pos : 0 < B) (hη : η ∈ Icc (0 : ℝ) (1 / 2))
    (hfloor : ∀ (h₁ : Hist K J (K * J * N₀)),
      (∀ k j, σ k j ≤ τ + prefixPhaseOneStdDev le_rfl h₁ k j ∧
        τ + prefixPhaseOneStdDev le_rfl h₁ k j ≤ σ k j + 2 * τ) →
      let B' := B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j
      let σ_bar := fun k j ↦ τ + prefixPhaseOneStdDev le_rfl h₁ k j
      ∀ k : Fin K, (1 - η) * (B' * oracleAlloc p σ_bar c k (optimalJudge σ_bar c k) /
          c (optimalJudge σ_bar c k)) ≤
        (phaseTwoPulls p c B' σ_bar k (optimalJudge σ_bar c k) : ℝ)) :
    IsBoundedBudgetEfficient R (estIvweAlgorithm p c B N₀ τ) s σ c p B δ
      (estIvweErr p R δ B (B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j) η τ σ c) := by
  let T₁ := K * J * N₀; let T₂ := phaseTwoHorizon K c B N₀
  let B' := B - (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j
  have hC_nn : 0 ≤ (N₀ : ℝ) * (K : ℝ) * ∑ j : Fin J, c j :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun j _ ↦ (hc j).le)
  have hB' : 0 < B' := sub_pos.mpr (by linarith); have hB'_le : B' ≤ B := sub_le_self _ hC_nn
  have hB_sub : B - B' ≤ B / 2 := (sub_sub_cancel B _).symm ▸ hB_half
  have hL₁ : 0 < Real.log (4 * (K : ℝ) * (J : ℝ) / δ) := log_div_pos_of_Ioo (by norm_num) hδ
  have hN₀_2 : (2 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
  have hτ : 0 < τ := (mul_pos hR (Real.sqrt_pos.mpr
    (div_pos (mul_pos two_pos hL₁) (by linarith)))).trans_le hτ_lb
  rw [isBoundedBudgetEfficient_iff]; intro ν hν
  have : ∀ k j, IsProbabilityMeasure (ν k j) := hν.isProbabilityMeasure
  rw [isEnvBudgetEfficient_iff]; let ε := estIvweErr p R δ B B' η τ σ c
  refine ⟨?_, ?_⟩
  · let μ₁ := trajPrefixMeasure
      (ivweAlgorithm (K := K) (J := J) (fun _ _ ↦ N₀) (fun _ _ ↦ 1) T₁) ν T₁ le_rfl
    let ker₂ := twoPhaseKernel p c B N₀ (fun σ_hat k j ↦ τ + σ_hat k j)
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun j ↦
        measurable_const.add ((measurable_pi_apply j).comp (measurable_pi_apply k))) ν T₂ le_rfl
    let G₁ : Set (Hist K J T₁) := {h₁ | ∀ (k : Fin K) (j : Fin J),
      σ k j ≤ τ + prefixPhaseOneStdDev le_rfl h₁ k j ∧
        τ + prefixPhaseOneStdDev le_rfl h₁ k j ≤ σ k j + 2 * τ}
    let Good : Set (Hist K J (T₁ + T₂) × (Fin K → ℝ)) := {ω | ‖WithLp.toLp p (ω.2 - s)‖ ≤ ε}
    let B_pair : Set (Hist K J T₁ × Hist K J T₂) :=
      {q | ε < ‖WithLp.toLp p (estIvweFn c B N₀ τ (joinHist q.1 q.2) - s)‖}
    have hGood_meas : MeasurableSet Good := measurableSet_le
      ((measurable_piLp_norm p).comp (measurable_snd.sub measurable_const)) measurable_const
    have hB_pair_meas : MeasurableSet B_pair := measurableSet_lt measurable_const
      ((measurable_piLp_norm p).comp
        (((measurable_estIvweFn c B N₀ τ).comp measurable_joinHist).sub measurable_const))
    let map_fn := fun h : Hist K J (T₁ + T₂) ↦ (h, estIvweFn c B N₀ τ h)
    have hmap_fn : Measurable map_fn := measurable_id.prodMk (measurable_estIvweFn c B N₀ τ)
    have hpt : ∀ h₁, ker₂ h₁ (Prod.mk h₁ ⁻¹' B_pair) ≤
        G₁ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) h₁ + ENNReal.ofReal (δ / 2) := fun h₁ ↦ by
      by_cases hh₁ : h₁ ∈ G₁
      · simp only [mem_compl_iff, hh₁, not_true_eq_false, not_false_eq_true,
          indicator_of_notMem, zero_add]
        rw [show Prod.mk h₁ ⁻¹' B_pair = {h₂ : Hist K J T₂ |
            ε < ‖WithLp.toLp p (histIvweEstimator
              (fun k j ↦ τ + prefixPhaseOneStdDev le_rfl h₁ k j) h₂ - s)‖} by
          ext h₂; change ε < ‖WithLp.toLp p (estIvweFn c B N₀ τ (joinHist h₁ h₂) - s)‖ ↔ _
          simp only [estIvweFn, phaseOneStdDev_joinHist, phaseTwoHist_joinHist]; rfl]
        exact estIvwe_good_fiber_bad_le hR hB_pos hB' rfl hB'_le hB_sub hδ hσ hc hτ hη hν h₁
          hh₁ (hfloor h₁ hh₁)
      · simp only [mem_compl_iff, hh₁, not_false_eq_true, indicator_of_mem]
        exact (measure_mono (subset_univ _)).trans
          (le_self_add.trans_eq' (measure_univ (μ := ker₂ h₁)).symm)
    have hRun_eq : (runMeasure (estIvweAlgorithm p c B N₀ τ) ν) Goodᶜ =
        ∫⁻ h₁, ker₂ h₁ (Prod.mk h₁ ⁻¹' B_pair) ∂μ₁ := by
      rw [runMeasure_estIvweAlgorithm, trajMeasure_estIvweAlgorithm,
        Measure.map_map hmap_fn measurable_joinHist,
        Measure.map_apply (hmap_fn.comp measurable_joinHist) hGood_meas.compl,
        show (map_fn ∘ Function.uncurry joinHist) ⁻¹' Goodᶜ = B_pair by
          ext ⟨h₁, h₂⟩; simp [B_pair, Good, map_fn]]
      exact Measure.compProd_apply hB_pair_meas
    have hBad_le : (runMeasure (estIvweAlgorithm p c B N₀ τ) ν) Goodᶜ ≤ ENNReal.ofReal δ :=
      hRun_eq.trans_le <| (lintegral_mono hpt).trans <| (by
        rw [lintegral_add_right _ measurable_const,
          lintegral_indicator_const (measurableSet_phaseOne_sandwich σ τ).compl, one_mul,
          lintegral_const, measure_univ, mul_one] :
        ∫⁻ h₁, (G₁ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) h₁ + ENNReal.ofReal (δ / 2)) ∂μ₁ =
          μ₁ G₁ᶜ + ENNReal.ofReal (δ / 2)).trans_le <| (add_le_add_left
        (estIvwe_phaseOne_good_compl_le hR.le hN₀ hδ (fun k j ↦ (hσ k j).le) hν hτ_lb)
        _).trans_eq (by rw [← ENNReal.ofReal_add (half_pos hδ.1).le (half_pos hδ.1).le]; ring_nf)
    have hBad_real : (runMeasure (estIvweAlgorithm p c B N₀ τ) ν).real Goodᶜ ≤ δ := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad_le).trans_eq
        (ENNReal.toReal_ofReal hδ.1.le)
    have hsum := measureReal_add_measureReal_compl
      (μ := runMeasure (estIvweAlgorithm p c B N₀ τ) ν) hGood_meas
    rw [probReal_univ] at hsum; linarith
  · have hmeas_cost : MeasurableSet {ω : Hist K J (T₁ + T₂) × (Fin K → ℝ) | totalCost c ω.1 ≤ B} :=
      measurableSet_le ((measurable_totalCost c).comp measurable_fst) measurable_const
    have hmap : Measurable fun h : Hist K J (T₁ + T₂) ↦ (h, estIvweFn c B N₀ τ h) :=
      measurable_id.prodMk (measurable_estIvweFn c B N₀ τ)
    rw [runMeasure_estIvweAlgorithm, ae_map_iff hmap.aemeasurable hmeas_cost,
      trajMeasure_estIvweAlgorithm]
    exact ae_totalCost_twoPhase_le _ _ ν hc hB'.le

/-! ### 3. Asymptotic oracle-matching theorem -/

/-- Phase-I exploration pull count `N₀(B)` per `(k, j)` pair from `004UnknownUpper.tex:50`. -/
noncomputable def estIvweExplorePulls (K J : ℕ) (p : ℝ≥0∞) (R δ B : ℝ) : ℕ :=
  let L₁ := Real.log (4 * (K : ℝ) * (J : ℝ) / δ)
  if 2 ≤ p then ⌈(2 * B) ^ (1 / 3 : ℝ) * (R ^ 2 * L₁) ^ (2 / 3 : ℝ)⌉₊
  else let r := p.toReal
    ⌈2 ^ (r / (2 * r + 2)) * R ^ ((3 * r + 2) / (2 * r + 2)) *
      L₁ ^ ((3 * r + 2) / (4 * r + 4)) * B ^ ((r + 2) / (4 * r + 4))⌉₊

lemma estIvweExplorePulls_def (K J : ℕ) (p : ℝ≥0∞) (R δ B : ℝ) :
    estIvweExplorePulls K J p R δ B =
      let L₁ := Real.log (4 * (K : ℝ) * (J : ℝ) / δ)
      if 2 ≤ p then ⌈(2 * B) ^ (1 / 3 : ℝ) * (R ^ 2 * L₁) ^ (2 / 3 : ℝ)⌉₊
      else let r := p.toReal
        ⌈2 ^ (r / (2 * r + 2)) * R ^ ((3 * r + 2) / (2 * r + 2)) *
          L₁ ^ ((3 * r + 2) / (4 * r + 4)) * B ^ ((r + 2) / (4 * r + 4))⌉₊ := by rfl

/-- Optimistic Phase-I standard-deviation bias `τ(B)` from `004UnknownUpper.tex:50`. -/
noncomputable def estIvweBias (K J : ℕ) (p : ℝ≥0∞) (R δ B : ℝ) : ℝ :=
  R * √(2 * Real.log (4 * (K : ℝ) * (J : ℝ) / δ) / ((estIvweExplorePulls K J p R δ B : ℝ) - 1))

lemma estIvweBias_def (K J : ℕ) (p : ℝ≥0∞) (R δ B : ℝ) :
    estIvweBias K J p R δ B =
      R * √(2 * Real.log (4 * (K : ℝ) * (J : ℝ) / δ) /
        ((estIvweExplorePulls K J p R δ B : ℝ) - 1)) := by rfl

private lemma estIvwe_ceil_eventual {N_fn : ℝ → ℕ} {a e C_cost R L₁ c_alloc : ℝ}
    (ha : 0 < a) (he0 : 0 < e) (he1 : e < 1 / 2) (hC : 0 < C_cost) (hR : 0 < R)
    (hL₁ : 0 < L₁) (hc : 0 < c_alloc) (hN : ∀ B, 0 ≤ B → (N_fn B : ℝ) = (⌈a * B ^ e⌉₊ : ℝ)) :
    ∀ᶠ B : ℝ in atTop,
      let B' := B - (N_fn B : ℝ) * C_cost; let η := (B' * c_alloc)⁻¹
      let τ := R * √(2 * L₁ / ((N_fn B : ℝ) - 1))
      1 ≤ B ∧ 2 ≤ N_fn B ∧ (N_fn B : ℝ) ≤ 2 * a * B ^ e ∧ (N_fn B : ℝ) * C_cost ≤ B / 2 ∧
        B / 2 ≤ B' ∧ B' ≤ B ∧ η ∈ Ioc 0 (1 / 2) ∧ η ≤ 2 / (B * c_alloc) ∧
        0 < τ ∧ τ ≤ 1 ∧ R * √(L₁ / a) * B ^ (-e / 2) ≤ τ ∧
        τ ≤ 2 * R * √(L₁ / a) * B ^ (-e / 2) ∧ τ ^ (-2 : ℝ) ≤ (a / (R ^ 2 * L₁)) * B ^ e := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (4 / c_alloc),
    (tendsto_rpow_atTop he0).eventually (eventually_ge_atTop (2 / a)),
    (tendsto_rpow_atTop he0).eventually (eventually_ge_atTop (4 * R ^ 2 * L₁ / a)),
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - e)).eventually
      (Iic_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * a * C_cost)))]
    with B hB1 hBc h2a h4R hCe
  have hB : 0 < B := zero_lt_one.trans_le hB1
  have h2_le : 2 ≤ a * B ^ e := (div_le_iff₀' ha).mp h2a
  have hN_ge2 : 2 ≤ N_fn B := by
    rw [← Nat.cast_le (α := ℝ), hN B hB.le]; exact h2_le.trans (Nat.le_ceil _)
  have hN_sub_pos : 0 < (N_fn B : ℝ) - 1 := by
    have hN_2 : (2 : ℝ) ≤ N_fn B := by exact_mod_cast hN_ge2
    linarith
  have hN_ub : (N_fn B : ℝ) ≤ 2 * a * B ^ e := by
    rw [hN B hB.le]; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ a * B ^ e), h2_le]
  have hN_sub_lb : a * B ^ e / 2 ≤ (N_fn B : ℝ) - 1 := by
    have hceil := Nat.le_ceil (a * B ^ e); rw [← hN B hB.le] at hceil; linarith
  have hCe' : 4 * a * C_cost * B ^ (e - 1) ≤ 1 := by
    rw [show e - 1 = -(1 - e) by ring]; exact (le_div_iff₀' (by positivity)).mp hCe
  have hCost : (N_fn B : ℝ) * C_cost ≤ B / 2 :=
    ((mul_le_mul_of_nonneg_right hN_ub hC.le).trans_eq
      (show 2 * a * B ^ e * C_cost = (2 * a * C_cost * B ^ (e - 1)) * B by
        rw [Real.rpow_sub hB, Real.rpow_one]; field_simp [hB.ne'])).trans
      ((mul_le_mul_of_nonneg_right
        (show 2 * a * C_cost * B ^ (e - 1) ≤ 1 / 2 by linarith) hB.le).trans_eq (by ring))
  have hB'_lb : B / 2 ≤ B - (N_fn B : ℝ) * C_cost := by linarith
  have hB'_le : B - (N_fn B : ℝ) * C_cost ≤ B := by
    linarith [mul_nonneg (Nat.cast_nonneg (N_fn B)) hC.le]
  have hη_mem : ((B - (N_fn B : ℝ) * C_cost) * c_alloc)⁻¹ ∈ Ioc 0 (1 / 2) := by
    have hB'_pos : 0 < B - (N_fn B : ℝ) * C_cost := (half_pos hB).trans_le hB'_lb
    have h2B : 2 ≤ (B - (N_fn B : ℝ) * C_cost) * c_alloc :=
      (show (2 : ℝ) = (4 / c_alloc / 2) * c_alloc by field_simp [hc.ne']; norm_num).trans_le
        ((mul_le_mul_of_nonneg_right (by linarith) hc.le).trans
          (mul_le_mul_of_nonneg_right hB'_lb hc.le))
    exact ⟨inv_pos.mpr (mul_pos hB'_pos hc),
      (inv_le_iff_one_le_mul₀ (mul_pos hB'_pos hc)).mpr (by linarith)⟩
  have hη_ub : ((B - (N_fn B : ℝ) * C_cost) * c_alloc)⁻¹ ≤ 2 / (B * c_alloc) :=
    (inv_anti₀ (mul_pos (half_pos hB) hc) (mul_le_mul_of_nonneg_right hB'_lb hc.le)).trans_eq
      (by ring)
  have hτ_pos : 0 < R * √(2 * L₁ / ((N_fn B : ℝ) - 1)) := by positivity
  have hτ_le1 : R * √(2 * L₁ / ((N_fn B : ℝ) - 1)) ≤ 1 := by
    have h2 : 4 * L₁ / (a * B ^ e) ≤ 1 / R ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hR)]
      linarith [mul_le_mul_of_nonneg_left h4R ha.le,
        show 4 * L₁ * R ^ 2 = a * (4 * R ^ 2 * L₁ / a) by field_simp [ha.ne']]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (((div_le_div_of_nonneg_left
      (by positivity) (by positivity) hN_sub_lb).trans_eq (by ring)).trans h2)) hR.le).trans_eq
      (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hR.le]; field_simp)
  have hsqrt_L : √((L₁ / a) * B ^ (-e)) = √(L₁ / a) * B ^ (-e / 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (B ^ (-e)), ← Real.rpow_mul hB.le]
    congr 1; ring
  have hτ_ub : R * √(2 * L₁ / ((N_fn B : ℝ) - 1)) ≤ 2 * R * √(L₁ / a) * B ^ (-e / 2) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      ((div_le_div_of_nonneg_left (by positivity) (by positivity) hN_sub_lb).trans_eq
        (show 2 * L₁ / (a * B ^ e / 2) = 4 * (L₁ / a) * B ^ (-e) by
          rw [Real.rpow_neg hB.le]; ring))) hR.le).trans_eq (by
      rw [show 4 * (L₁ / a) * B ^ (-e) = 2 ^ 2 * ((L₁ / a) * B ^ (-e)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two, hsqrt_L]; ring)
  have hτ_lb : R * √(L₁ / a) * B ^ (-e / 2) ≤ R * √(2 * L₁ / ((N_fn B : ℝ) - 1)) :=
    (show R * √(L₁ / a) * B ^ (-e / 2) = R * √((L₁ / a) * B ^ (-e)) by
      rw [hsqrt_L]; ring).trans_le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      ((show (L₁ / a) * B ^ (-e) = 2 * L₁ / (2 * a * B ^ e) by
        rw [Real.rpow_neg hB.le]; ring).trans_le
        (div_le_div_of_nonneg_left (by positivity) hN_sub_pos (by linarith)))) hR.le)
  have hτ_neg2 :
      (R * √(2 * L₁ / ((N_fn B : ℝ) - 1))) ^ (-2 : ℝ) ≤ (a / (R ^ 2 * L₁)) * B ^ e := by
    have hpow2 : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ 2 := fun x ↦ by rw [← Real.rpow_natCast x 2]; norm_num
    rw [Real.rpow_neg hτ_pos.le, hpow2, mul_pow, Real.sq_sqrt (by positivity)]
    exact (by field_simp [hR.ne', hL₁.ne', hN_sub_pos.ne'] :
      (R ^ 2 * (2 * L₁ / ((N_fn B : ℝ) - 1)))⁻¹ = ((N_fn B : ℝ) - 1) / (2 * R ^ 2 * L₁)).symm ▸
        (div_le_div_of_nonneg_right (by linarith : (N_fn B : ℝ) - 1 ≤ 2 * a * B ^ e)
          (by positivity)).trans_eq (by ring)
  exact ⟨hB1, hN_ge2, hN_ub, hCost, hB'_lb, hB'_le, hη_mem, hη_ub, hτ_pos, hτ_le1, hτ_lb, hτ_ub,
    hτ_neg2⟩

private lemma estIvwe_err_sub_lead_le {B B' u τ 𝒜 L₂ R C₁ C₂ q e γ K_c K_d M_v : ℝ}
    (hB1 : 1 ≤ B) (hB' : B / 2 ≤ B') (hB'_le : B' ≤ B) (hu : u ∈ Ioc 0 (1 / 2))
    (hMv : 0 ≤ M_v) (hu_ub : u ≤ M_v / B) (hv_ub : (B - B') / B ≤ M_v * B ^ (e - 1))
    (hτ : 0 < τ) (h𝒜 : 0 < 𝒜) (hL₂ : 0 < L₂) (hR : 0 < R) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (he : 1 - γ = e)
    (hC_bd : C₁ * τ + C₂ * τ ^ q ≤ K_c * B ^ (1 / 2 - γ))
    (hD_bd : 𝒜 * τ ^ (-2 : ℝ) + C₁ ^ 2 + C₂ ^ 2 * τ ^ (2 * q - 2) ≤ K_d * B ^ (1 - γ)) :
    let val := √(2 * L₂ / B) * (1 + u) * (1 + (B - B') / B) * (√𝒜 + C₁ * τ + C₂ * τ ^ q) +
      (2 * R * L₂ / B') * (𝒜 * τ ^ (-2 : ℝ) + C₁ ^ 2 + C₂ ^ 2 * τ ^ (2 * q - 2)) -
      √(2 * 𝒜 * L₂ / B)
    0 ≤ val ∧ val ≤ ((3 / 2 * M_v + M_v) * √(2 * L₂ * 𝒜) +
      (9 / 4) * √(2 * L₂) * K_c + 4 * R * L₂ * K_d) * B ^ (-γ) := by
  have hB : 0 < B := zero_lt_one.trans_le hB1; let v := (B - B') / B
  have hv_half : v ≤ 1 / 2 := (div_le_iff₀ hB).mpr (by linarith)
  have huv_94 : (1 + u) * (1 + v) ≤ 9 / 4 := by nlinarith [hu.1, hu.2, hv_half]
  have hB'_pos : 0 < B' := (half_pos hB).trans_le hB'
  have hdiff_eq : √(2 * L₂ / B) * (1 + u) * (1 + v) * (√𝒜 + C₁ * τ + C₂ * τ ^ q) +
      (2 * R * L₂ / B') * (𝒜 * τ ^ (-2 : ℝ) + C₁ ^ 2 + C₂ ^ 2 * τ ^ (2 * q - 2)) -
      √(2 * 𝒜 * L₂ / B) =
      √(2 * L₂ / B) * ((u + v + u * v) * √𝒜 + (1 + u) * (1 + v) * (C₁ * τ + C₂ * τ ^ q)) +
      (2 * R * L₂ / B') * (𝒜 * τ ^ (-2 : ℝ) + C₁ ^ 2 + C₂ ^ 2 * τ ^ (2 * q - 2)) := by
    rw [show √(2 * 𝒜 * L₂ / B) = √(2 * L₂ / B) * √𝒜 by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring]; ring
  have hnn : 0 ≤ √(2 * L₂ / B) * (1 + u) * (1 + v) * (√𝒜 + C₁ * τ + C₂ * τ ^ q) +
      (2 * R * L₂ / B') * (𝒜 * τ ^ (-2 : ℝ) + C₁ ^ 2 + C₂ ^ 2 * τ ^ (2 * q - 2)) -
      √(2 * 𝒜 * L₂ / B) := by
    rw [hdiff_eq]; have hv_nn : 0 ≤ v := div_nonneg (sub_nonneg.mpr hB'_le) hB.le
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (mul_nonneg (by positivity [hu.1])
      (Real.sqrt_nonneg _)) (mul_nonneg (by positivity [hu.1]) (add_nonneg (mul_nonneg hC₁ hτ.le)
        (mul_nonneg hC₂ (Real.rpow_nonneg hτ.le _))))))
      (by positivity [h𝒜.le, Real.rpow_nonneg hτ.le (-2 : ℝ), Real.rpow_nonneg hτ.le (2 * q - 2)])
  have hsqrt_B : √(2 * L₂ / B) = √(2 * L₂) * B ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div (by positivity) B, Real.sqrt_eq_rpow B, Real.rpow_neg hB.le]; ring
  have hterm (x k_x t : ℝ) (hk : 0 ≤ k_x) (ht : t ≤ -γ) (hx : x ≤ k_x * B ^ (t + 1 / 2)) :
      √(2 * L₂ / B) * (x * √𝒜) ≤ k_x * √(2 * L₂ * 𝒜) * B ^ (-γ) :=
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)).trans_eq (by
        rw [hsqrt_B, Real.sqrt_mul (by positivity) 𝒜,
          show √(2 * L₂) * B ^ (-(1 / 2 : ℝ)) * (k_x * B ^ (t + 1 / 2) * √𝒜) =
            k_x * (√(2 * L₂) * √𝒜) * (B ^ (-(1 / 2 : ℝ)) * B ^ (t + 1 / 2)) by ring,
          ← Real.rpow_add hB, show -(1 / 2 : ℝ) + (t + 1 / 2) = t by ring])).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB1 ht) (by positivity))
  have hAB : √(2 * L₂ / B) * ((u + v + u * v) * √𝒜) ≤
      (3 / 2 * M_v + M_v) * √(2 * L₂ * 𝒜) * B ^ (-γ) := by
    linarith [hterm (u + u * v) (3 / 2 * M_v) (-(3 / 2 : ℝ)) (by positivity) (by linarith) (by
        rw [show -(3 / 2 : ℝ) + 1 / 2 = -1 by norm_num, Real.rpow_neg_one]
        exact (by nlinarith [hu.1, hv_half] : u + u * v ≤ 3 / 2 * u).trans
          ((mul_le_mul_of_nonneg_left hu_ub (by norm_num)).trans_eq (by ring))),
      hterm v M_v (e - 3 / 2) hMv (by linarith)
        (by rw [show e - 3 / 2 + 1 / 2 = e - 1 by ring]; exact hv_ub)]
  have hC_le : √(2 * L₂ / B) * ((1 + u) * (1 + v) * (C₁ * τ + C₂ * τ ^ q)) ≤
      (9 / 4) * √(2 * L₂) * K_c * B ^ (-γ) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul huv_94 hC_bd (add_nonneg (mul_nonneg hC₁ hτ.le)
      (mul_nonneg hC₂ (Real.rpow_nonneg hτ.le _))) (by norm_num)) (Real.sqrt_nonneg _)).trans_eq
      (by rw [hsqrt_B, show √(2 * L₂) * B ^ (-(1 / 2 : ℝ)) * (9 / 4 * (K_c * B ^ (1 / 2 - γ))) =
            9 / 4 * √(2 * L₂) * K_c * (B ^ (-(1 / 2 : ℝ)) * B ^ (1 / 2 - γ)) by ring,
          ← Real.rpow_add hB, show -(1 / 2 : ℝ) + (1 / 2 - γ) = -γ by ring])
  have hD_le : (2 * R * L₂ / B') * (𝒜 * τ ^ (-2 : ℝ) + C₁ ^ 2 + C₂ ^ 2 * τ ^ (2 * q - 2)) ≤
      4 * R * L₂ * K_d * B ^ (-γ) :=
    (mul_le_mul ((div_le_div_of_nonneg_left (by positivity) (half_pos hB) hB').trans_eq
      (show 2 * R * L₂ / (B / 2) = 4 * R * L₂ * B ^ (-1 : ℝ) by
        rw [Real.rpow_neg_one]; ring)) hD_bd (by positivity [Real.rpow_nonneg hτ.le])
      (by positivity)).trans_eq (by
        rw [show 4 * R * L₂ * B ^ (-1 : ℝ) * (K_d * B ^ (1 - γ)) =
            4 * R * L₂ * K_d * (B ^ (-1 : ℝ) * B ^ (1 - γ)) by ring,
          ← Real.rpow_add hB, show (-1 : ℝ) + (1 - γ) = -γ by ring])
  refine ⟨hnn, ?_⟩; rw [hdiff_eq]; linarith

/-- **Theorem 4.1 (`\label{thm:est-ivwe}`, `004UnknownUpper.tex:47-59`)**:
with `N₀ = estIvweExplorePulls` and `τ = estIvweBias`, **Est-IVWE** is `(B, δ, ℓ_p)`-budget
efficient for large `B`, matching `√(2 𝒜_p*(σ, c) log(4K/δ) / B)` with `O(B^{-2/3})` remainder
for `p ≥ 2` and `O(B^{-(3p+2)/(4p+4)})` remainder for `1 ≤ p < 2`. -/
theorem estIvwe_budgetEfficient {K J : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R δ : ℝ} {s : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    (hR : 0 < R) (hδ : δ ∈ Ioo (0 : ℝ) 1) (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) :
    let N₀ := estIvweExplorePulls K J p R δ; let τ := estIvweBias K J p R δ
    let L₁ := Real.log (4 * (K : ℝ) * (J : ℝ) / δ); let L₂ := Real.log (4 * (K : ℝ) / δ)
    ∃ ε : ℝ → ℝ,
      (∀ᶠ B : ℝ in atTop, 0 < ε B ∧
        IsBoundedBudgetEfficient R (estIvweAlgorithm p c B (N₀ B) (τ B)) s σ c p B δ (ε B)) ∧
      (fun B : ℝ ↦ ε B - √(2 * optimalAllocObj p σ c * L₂ / B)) =O[atTop]
        (fun B : ℝ ↦
          if 2 ≤ p then
            R ^ (1 / 3 : ℝ) * optimalAllocObj p σ c * L₁ ^ (2 / 3 : ℝ) / B ^ (2 / 3 : ℝ)
          else
            R ^ (p.toReal / (2 * p.toReal + 2)) * optimalAllocObj p σ c *
              L₁ ^ ((3 * p.toReal + 2) / (4 * p.toReal + 4)) /
              B ^ ((3 * p.toReal + 2) / (4 * p.toReal + 4))) := by
  intro N₀ τ L₁ L₂; have hp : 1 ≤ p := Fact.out
  have hL₁ : 0 < L₁ := log_div_pos_of_Ioo (by norm_num) hδ
  have hL₂ : 0 < L₂ := log_mul_pos_of_Ioo (by norm_num) hδ
  let C_cost : ℝ := (K : ℝ) * ∑ j : Fin J, c j; let c_alloc := estIvweFloorConst K J p σ c 1
  have hC_cost : 0 < C_cost := mul_pos (Nat.cast_pos.mpr (NeZero.pos K))
    (Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty)
  have hc_alloc : 0 < c_alloc := estIvweFloorConst_pos hp hσ hc zero_le_one
  let B' := fun B ↦ B - (N₀ B : ℝ) * C_cost; let η := fun B ↦ (B' B * c_alloc)⁻¹
  let ε := fun B ↦ estIvweErr p R δ B (B' B) (η B) (τ B) σ c
  let e₀ : ℝ := if 2 ≤ p then 1 / 3 else (p.toReal + 2) / (4 * p.toReal + 4)
  let γ₀ : ℝ := if 2 ≤ p then 2 / 3 else (3 * p.toReal + 2) / (4 * p.toReal + 4)
  let a₀ : ℝ := if 2 ≤ p then 2 ^ (1 / 3 : ℝ) * (R ^ 2 * L₁) ^ (2 / 3 : ℝ) else
    2 ^ (p.toReal / (2 * p.toReal + 2)) * R ^ ((3 * p.toReal + 2) / (2 * p.toReal + 2)) *
      L₁ ^ ((3 * p.toReal + 2) / (4 * p.toReal + 4))
  have ha₀ : 0 < a₀ := by dsimp [a₀]; split_ifs <;> positivity
  have hr_bounds : ¬ 2 ≤ p → 1 ≤ p.toReal ∧ p.toReal < 2 := fun hnot ↦
    have hlt := lt_of_not_ge hnot; have hnt := ne_top_of_lt hlt
    ⟨by simpa using ENNReal.toReal_mono hnt hp,
      by simpa using ENNReal.toReal_strict_mono (by norm_num) hlt⟩
  have heγ : 0 < e₀ ∧ e₀ < 1 / 2 ∧ 0 < γ₀ ∧ γ₀ < 1 ∧ 1 - γ₀ = e₀ := by
    dsimp [e₀, γ₀]; split_ifs with hp2
    · norm_num
    · have := (hr_bounds hp2).1
      exact ⟨by positivity, (div_lt_div_iff₀ (by positivity) two_pos).mpr (by linarith),
        by positivity, (div_lt_one (by positivity)).mpr (by linarith),
        by field_simp [(by positivity : 4 * p.toReal + 4 ≠ 0)]; ring⟩
  have hN₀_eq : ∀ B : ℝ, 0 ≤ B → (N₀ B : ℝ) = (⌈a₀ * B ^ e₀⌉₊ : ℝ) := fun B hB ↦ by
    dsimp only [N₀, estIvweExplorePulls, a₀, e₀]; split_ifs
    · congr 2; rw [Real.mul_rpow zero_le_two hB]; ring
    · rfl
  have h_ev := estIvwe_ceil_eventual ha₀ heγ.1 heγ.2.1 hC_cost hR hL₁ hc_alloc hN₀_eq
  refine ⟨ε, ?_, ?_⟩
  · filter_upwards [h_ev] with B ⟨hB1, hN₀_ge2, _, hCost_half, hB'_lb, hB'_le, hη_mem, _,
        hτ_pos, hτ_le1, _, _, _⟩
    have hB_pos : 0 < B := zero_lt_one.trans_le hB1
    have hB'_assoc : B' B = B - (N₀ B : ℝ) * (K : ℝ) * ∑ j : Fin J, c j := by
      dsimp [B', C_cost]; ring
    refine ⟨estIvweErr_pos hp hR hδ hB_pos ((half_pos hB_pos).trans_le hB'_lb) hB'_le
      hη_mem.1.le hτ_pos hσ hc, ?_⟩
    rw [show ε B = estIvweErr p R δ B (B - (N₀ B : ℝ) * (K : ℝ) * ∑ j : Fin J, c j)
        (η B) (τ B) σ c by dsimp [ε]; rw [hB'_assoc]]
    exact estIvwe_budgetEfficient_explicit (s := s) hR hN₀_ge2 hδ hσ hc le_rfl
      ((mul_assoc (N₀ B : ℝ) _ _).symm ▸ hCost_half) hB_pos ⟨hη_mem.1.le, hη_mem.2⟩
      fun h₁ hg₁ ↦ phaseTwoPulls_floor_of_sandwich (τ₀ := 1) hp hσ hc hη_mem
        (fun k j ↦ ⟨(hg₁ k j).1, (hg₁ k j).2.trans (by linarith [(show τ B ≤ 1 from hτ_le1)])⟩)
        (by dsimp [η, c_alloc]; rw [one_div, inv_inv, mul_div_cancel_right₀ _ hc_alloc.ne']
            exact hB'_assoc.le)
  · let 𝒜 := optimalAllocObj p σ c; let C₁ := estIvweConst1 p σ c; let C₂ := estIvweConst2 p σ c
    have h𝒜 := optimalAllocObj_pos p hσ hc
    have hC₁ := estIvweConst1_nonneg hp σ c; have hC₂ := estIvweConst2_nonneg hp σ c
    let q := 2 * allocExp p; have hq_pos : 0 < q := mul_pos two_pos (allocExp_pos hp)
    let C_rate : ℝ := if 2 ≤ p then R ^ (1 / 3 : ℝ) * 𝒜 * L₁ ^ (2 / 3 : ℝ) else
      R ^ (p.toReal / (2 * p.toReal + 2)) * 𝒜 * L₁ ^ ((3 * p.toReal + 2) / (4 * p.toReal + 4))
    have hC_rate : 0 < C_rate := by dsimp [C_rate]; split_ifs <;> positivity
    let K_τ := 2 * R * √(L₁ / a₀); let M_v := max (2 / c_alloc) (2 * a₀ * C_cost)
    let K_c : ℝ := if 2 ≤ p then C₁ * K_τ else (C₁ + C₂) * K_τ ^ q
    let K_d : ℝ := 𝒜 * (a₀ / (R ^ 2 * L₁)) + C₁ ^ 2 +
      if 2 ≤ p then 0 else C₂ ^ 2 * (R * √(L₁ / a₀)) ^ (2 * q - 2)
    let M_tot := (3 / 2 * M_v + M_v) * √(2 * L₂ * 𝒜) + (9 / 4) * √(2 * L₂) * K_c +
      4 * R * L₂ * K_d
    refine Asymptotics.IsBigO.of_bound (M_tot / C_rate) ?_
    filter_upwards [h_ev] with B ⟨hB1, _, hN₀_ub, _, hB'_lb, hB'_le, hη_mem, hη_ub,
        hτ_pos, hτ_le1, hτ_lb, hτ_ub, hτ_neg2⟩
    have hB : 0 < B := zero_lt_one.trans_le hB1; let τB := R * √(2 * L₁ / ((N₀ B : ℝ) - 1))
    have hu_ub : η B ≤ M_v / B := hη_ub.trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hB.le |>.trans_eq' (by ring))
    have hv_ub : (B - B' B) / B ≤ M_v * B ^ (e₀ - 1) := by
      dsimp [B', M_v]
      rw [show (B - (B - (N₀ B : ℝ) * C_cost)) / B = (N₀ B : ℝ) * C_cost / B by ring,
        div_le_iff₀ hB]
      exact (((mul_le_mul_of_nonneg_right hN₀_ub hC_cost.le).trans_eq
        (show 2 * a₀ * B ^ e₀ * C_cost = 2 * a₀ * C_cost * B ^ e₀ by ring)).trans
        (mul_le_mul_of_nonneg_right (le_max_right (2 / c_alloc) _) (by positivity))).trans_eq
        (by rw [Real.rpow_sub hB, Real.rpow_one]; field_simp [hB.ne'])
    have hCD : (C₁ * τB + C₂ * τB ^ q ≤ K_c * B ^ (1 / 2 - γ₀)) ∧
        (𝒜 * τB ^ (-2 : ℝ) + C₁ ^ 2 + C₂ ^ 2 * τB ^ (2 * q - 2) ≤ K_d * B ^ (1 - γ₀)) := by
      have h1B : 1 ≤ B ^ (1 - γ₀) := Real.one_le_rpow hB1 (by linarith [heγ.2.2.2.1])
      have hτ2' : τB ^ (-2 : ℝ) ≤ (a₀ / (R ^ 2 * L₁)) * B ^ (1 - γ₀) := heγ.2.2.2.2.symm ▸ hτ_neg2
      by_cases hp2 : 2 ≤ p
      · have hC₂_0 : C₂ = 0 := by dsimp [C₂]; rw [estIvweConst2_def]; simp [hp2]
        refine ⟨?_, ?_⟩
        · rw [hC₂_0, zero_mul, add_zero, show K_c = C₁ * K_τ by dsimp [K_c]; simp [hp2],
            show 1 / 2 - γ₀ = -e₀ / 2 by dsimp [e₀, γ₀]; simp [hp2]; norm_num]
          exact (mul_le_mul_of_nonneg_left hτ_ub hC₁).trans_eq (by dsimp [K_τ]; ring)
        · rw [hC₂_0, zero_pow two_ne_zero, zero_mul, add_zero]
          exact (add_le_add (mul_le_mul_of_nonneg_left hτ2' h𝒜.le)
            (by simpa using mul_le_mul_of_nonneg_left h1B (sq_nonneg C₁))).trans_eq
            (by dsimp [K_d]; simp [hp2]; ring)
      · obtain ⟨_, hr2⟩ := hr_bounds hp2; have hnt := ne_top_of_lt (lt_of_not_ge hp2)
        have hq_lt1 : q < 1 := by
          dsimp [q]; rw [allocExp_of_ne_top hnt, mul_div_assoc', div_lt_one (by positivity)]
          linarith
        have hτ_le_q : τB ≤ τB ^ q := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 hq_lt1.le
        have hτq_ub : τB ^ q ≤ K_τ ^ q * B ^ (-e₀ / 2 * q) :=
          (Real.rpow_le_rpow hτ_pos.le hτ_ub hq_pos.le).trans_eq
            (by rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hB.le])
        have heq : -e₀ / 2 * q = 1 / 2 - γ₀ := by
          dsimp [e₀, γ₀, q]; simp only [hp2, ↓reduceIte, allocExp_of_ne_top hnt]
          field_simp [(by positivity : p.toReal + 2 ≠ 0), (by positivity : 4 * p.toReal + 4 ≠ 0)]
          ring
        have hτq2 : τB ^ (2 * q - 2) ≤ (R * √(L₁ / a₀)) ^ (2 * q - 2) * B ^ (e₀ * (1 - q)) :=
          (Real.rpow_le_rpow_of_nonpos (by positivity) hτ_lb (by linarith)).trans_eq (by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hB.le]
            congr 2; ring)
        refine ⟨?_, ?_⟩
        · rw [show K_c = (C₁ + C₂) * K_τ ^ q by dsimp [K_c]; simp [hp2], ← heq]
          exact (show C₁ * τB + C₂ * τB ^ q ≤ (C₁ + C₂) * τB ^ q by nlinarith).trans
            ((mul_le_mul_of_nonneg_left hτq_ub (by positivity)).trans_eq (by ring))
        · have hexp : e₀ * (1 - q) ≤ 1 - γ₀ := by rw [heγ.2.2.2.2]; nlinarith [heγ.1, hq_pos]
          have hτq2' : C₂ ^ 2 * τB ^ (2 * q - 2) ≤
              C₂ ^ 2 * (R * √(L₁ / a₀)) ^ (2 * q - 2) * B ^ (1 - γ₀) :=
            (mul_le_mul_of_nonneg_left hτq2 (sq_nonneg _)).trans <| by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hB1 hexp) (by positivity)) (sq_nonneg _)
          exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hτ2' h𝒜.le)
            (by simpa using mul_le_mul_of_nonneg_left h1B (sq_nonneg C₁))) hτq2').trans_eq
            (by dsimp [K_d]; simp [hp2]; ring)
    obtain ⟨hnn, hbd⟩ := estIvwe_err_sub_lead_le hB1 hB'_lb hB'_le hη_mem
      (le_trans (by positivity) (le_max_left _ _)) hu_ub hv_ub hτ_pos h𝒜 hL₂ hR hC₁ hC₂
      heγ.2.2.1 heγ.2.2.2.1 heγ.2.2.2.2 hCD.1 hCD.2
    have hε_eq : ε B - √(2 * 𝒜 * L₂ / B) = √(2 * L₂ / B) * (1 + η B) * (1 + (B - B' B) / B) *
        (√𝒜 + C₁ * τB + C₂ * τB ^ q) + (2 * R * L₂ / B' B) *
        (𝒜 * τB ^ (-2 : ℝ) + C₁ ^ 2 + C₂ ^ 2 * τB ^ (2 * q - 2)) - √(2 * 𝒜 * L₂ / B) := rfl
    have htgt : (if 2 ≤ p then R ^ (1 / 3 : ℝ) * 𝒜 * L₁ ^ (2 / 3 : ℝ) / B ^ (2 / 3 : ℝ)
        else R ^ (p.toReal / (2 * p.toReal + 2)) * 𝒜 *
          L₁ ^ ((3 * p.toReal + 2) / (4 * p.toReal + 4)) /
          B ^ ((3 * p.toReal + 2) / (4 * p.toReal + 4))) = C_rate * B ^ (-γ₀) := by
      dsimp [C_rate, γ₀]; split_ifs <;> rw [Real.rpow_neg hB.le, div_eq_mul_inv]
    rw [show √(2 * optimalAllocObj p σ c * L₂ / B) = √(2 * 𝒜 * L₂ / B) from rfl, hε_eq,
      Real.norm_of_nonneg hnn, htgt, Real.norm_of_nonneg (by positivity)]
    exact hbd.trans_eq (by dsimp [M_tot]; field_simp [hC_rate.ne']; ring)

/-- Specialization of `estIvwe_budgetEfficient` to `2 ≤ p` (`004UnknownUpper.tex:56`). -/
theorem estIvwe_budgetEfficient_of_two_le {K J : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp2 : 2 ≤ p) {R δ : ℝ} {s : Fin K → ℝ}
    {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    (hR : 0 < R) (hδ : δ ∈ Ioo (0 : ℝ) 1) (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) :
    let N₀ := estIvweExplorePulls K J p R δ; let τ := estIvweBias K J p R δ
    ∃ ε : ℝ → ℝ,
      (∀ᶠ B : ℝ in atTop, 0 < ε B ∧
        IsBoundedBudgetEfficient R (estIvweAlgorithm p c B (N₀ B) (τ B)) s σ c p B δ (ε B)) ∧
      (fun B : ℝ ↦ ε B - √(2 * optimalAllocObj p σ c * Real.log (4 * (K : ℝ) / δ) / B)) =O[atTop]
        (fun B : ℝ ↦ R ^ (1 / 3 : ℝ) * optimalAllocObj p σ c *
          (Real.log (4 * (K : ℝ) * (J : ℝ) / δ)) ^ (2 / 3 : ℝ) / B ^ (2 / 3 : ℝ)) := by
  simpa [hp2] using estIvwe_budgetEfficient (p := p) (s := s) hR hδ hσ hc

/-- Specialization of `estIvwe_budgetEfficient` to `1 ≤ p < 2` (`004UnknownUpper.tex:57`). -/
theorem estIvwe_budgetEfficient_of_lt_two {K J : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp2 : p < 2) {R δ : ℝ} {s : Fin K → ℝ}
    {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    (hR : 0 < R) (hδ : δ ∈ Ioo (0 : ℝ) 1) (hσ : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) :
    let N₀ := estIvweExplorePulls K J p R δ; let τ := estIvweBias K J p R δ
    ∃ ε : ℝ → ℝ,
      (∀ᶠ B : ℝ in atTop, 0 < ε B ∧
        IsBoundedBudgetEfficient R (estIvweAlgorithm p c B (N₀ B) (τ B)) s σ c p B δ (ε B)) ∧
      (fun B : ℝ ↦ ε B - √(2 * optimalAllocObj p σ c * Real.log (4 * (K : ℝ) / δ) / B)) =O[atTop]
        (fun B : ℝ ↦ R ^ (p.toReal / (2 * p.toReal + 2)) * optimalAllocObj p σ c *
          (Real.log (4 * (K : ℝ) * (J : ℝ) / δ)) ^ ((3 * p.toReal + 2) / (4 * p.toReal + 4)) /
          B ^ ((3 * p.toReal + 2) / (4 * p.toReal + 4))) := by
  simpa [not_le.mpr hp2] using estIvwe_budgetEfficient (p := p) (s := s) hR hδ hσ hc

end Papers.arxiv_2605_23362
