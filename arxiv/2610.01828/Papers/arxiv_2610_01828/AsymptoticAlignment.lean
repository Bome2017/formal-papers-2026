module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, V. Arvind
   Rameshwar, "The Asymptotics of Language Model Alignment with Memory", arXiv:2610.01828 (v1),
   https://arxiv.org/abs/2610.01828v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01828.AverageRewardLDP
public import Papers.arxiv_2610_01828.LongTermBehavior

/-!
# Asymptotic Equivalence of KL-Constrained RL and Best-of-$n$ with Memory

Formalization of Section 5 (`Connecting the KL-constrained RL and best-of-n solutions`:
Lemma 5.1, Corollary 5.2, Lemma 5.3, and Theorem 2.5) and Appendices H–I of
Haricharan Balasundaram and V. Arvind Rameshwar,
*"The Asymptotics of Language Model Alignment with Memory"* (`arXiv:2610.01828v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Best-of-`n` sequence distribution and average reward (`Eq. (24)`)**:
   `bestOfNMarkovSeqDist`, `bestOfNAvgReward`, `bestOfNAvgReward_succ_eq_sup'`,
   `bestOfNAvgReward_succ_mem_Icc`, `div_expectedReward_bestOfNMarkovSeqDist_eq`.
2. **Convergence in probability and expectation of Best-of-`exp(m δ)` average reward
   (`Lemma 5.1`, `lem:T_m_convergence`, and Section 5 Corollary)**:
   `tendsto_bestOfNAvgReward_prob`, `tendsto_integral_bestOfNAvgReward`, and
   `tendsto_div_expectedReward_bestOfNMarkovSeqDist`.
3. **Log-Perron Legendre identity (`Lemma 5.3`, `lem:delta_lambda_relation`)**:
   `delta_sub_beta_deriv_tiltedCumulant_add_eq_zero`.
4. **Asymptotic KL equivalence (`Theorem 2.5`, `thm:KL-constrained_best-of-n`, `Eq. (21)`)**:
   `discreteKLDiv_bestOfNMarkovSeqDist_tiltedSeqDist_eq`,
   `tendsto_div_log_dotProduct_tiltedTransitionMatrix_pow`, and
   `tendsto_div_discreteKLDiv_bestOfNMarkovSeqDist_tiltedSeqDist`.

## Source correspondence

* `main_content.tex` (Section 2.3 lines 146–154; Section 5
  lines 367–421) and `appendices_content.tex` (Appendices H–I,
  lines 205–296).
-/

public section

open Asymptotics Filter Finset Matrix MeasureTheory ProbabilityTheory InformationTheory Set Topology
open TauCeti.Probability
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2610_01828

/-! ### 1. Best-of-`n` Markov sequence distribution and average reward (Eq. (24)) -/

section BestOfNMarkov

variable {Y : Type*}

/-- Best-of-`(n + 1)` distribution `q^{best}_{n+1, m}` over length-`(m + 1)` Markov trajectories
drawn from `markovSeqDist π P m` (Eq. `eqn:best-of-n_definition`). -/
@[expose] public noncomputable def bestOfNMarkovSeqDist [Fintype Y]
    (π : Y → ℝ) (P : Matrix Y Y ℝ) (r : Matrix Y Y ℝ) (m n : ℕ)
    (y : Fin (m + 1) → Y) : ℝ :=
  bestOfNDist (markovSeqDist π P m) (decomposedReward r m) n y

/-- Definitional expansion of `bestOfNMarkovSeqDist`. -/
theorem bestOfNMarkovSeqDist_def [Fintype Y]
    (π : Y → ℝ) (P : Matrix Y Y ℝ) (r : Matrix Y Y ℝ) (m n : ℕ)
    (y : Fin (m + 1) → Y) :
    bestOfNMarkovSeqDist π P r m n y =
      bestOfNDist (markovSeqDist π P m) (decomposedReward r m) n y := rfl

/-- `bestOfNMarkovSeqDist π P r m n` is a valid probability distribution on `Fin (m + 1) → Y`. -/
theorem isProbDist_bestOfNMarkovSeqDist [Fintype Y]
    {π : Y → ℝ} (hπ : IsProbDist π) {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P)
    (r : Matrix Y Y ℝ) (m n : ℕ) :
    IsProbDist (bestOfNMarkovSeqDist π P r m n) :=
  isProbDist_bestOfNDist (isProbDist_markovSeqDist hπ hP m) (decomposedReward r m) n

/-- Empirical average reward `T_{m, n+1} = (1 / m) * r(Y^{m+1, K*})` of the sequence selected by
Best-of-`(n + 1)` across `n + 1` i.i.d. trajectories (Section 5, line 385). -/
@[expose] public noncomputable def bestOfNAvgReward
    (r : Matrix Y Y ℝ) (m n : ℕ) (ω : Fin (n + 1) → Fin (m + 1) → Y) : ℝ :=
  avgReward r m (bestOfNSample (decomposedReward r m) ω)

/-- Definitional expansion of `bestOfNAvgReward`. -/
theorem bestOfNAvgReward_def
    (r : Matrix Y Y ℝ) (m n : ℕ) (ω : Fin (n + 1) → Fin (m + 1) → Y) :
    bestOfNAvgReward r m n ω = avgReward r m (bestOfNSample (decomposedReward r m) ω) := rfl

/-- Maximum representation `T_{m+1, n+1} = max_{i} S_{m+1}^{(i)}` (Eq. `eqn:T_definition`). -/
theorem bestOfNAvgReward_succ_eq_sup'
    (r : Matrix Y Y ℝ) (m n : ℕ) (ω : Fin (n + 1) → Fin (m + 2) → Y) :
    bestOfNAvgReward r (m + 1) n ω =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n + 1) ↦ avgReward r (m + 1) (ω i)) := by
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  refine le_antisymm ?_ ?_
  · exact Finset.le_sup' (fun i : Fin (n + 1) ↦ avgReward r (m + 1) (ω i))
      (Finset.mem_univ (bestOfNIndex (decomposedReward r (m + 1)) ω))
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [bestOfNAvgReward_def, bestOfNSample_def, avgReward_def, avgReward_def]
    push_cast at hm_pos ⊢
    exact div_le_div_of_nonneg_right (le_bestOfNIndex (decomposedReward r (m + 1)) ω i) hm_pos.le

/-- Uniform lower and upper bounds on `bestOfNAvgReward r (m + 1) n ω`. -/
theorem bestOfNAvgReward_succ_mem_Icc [Fintype Y] [Nonempty Y]
    (r : Matrix Y Y ℝ) (m n : ℕ) (ω : Fin (n + 1) → Fin (m + 2) → Y) :
    bestOfNAvgReward r (m + 1) n ω ∈ Set.Icc
      (Finset.univ.inf' Finset.univ_nonempty (fun ab : Y × Y ↦ r ab.1 ab.2))
      (Finset.univ.sup' Finset.univ_nonempty (fun ab : Y × Y ↦ r ab.1 ab.2)) :=
  avgReward_succ_mem_Icc r m (bestOfNSample (decomposedReward r (m + 1)) ω)

/-- Identity connecting normalized expected reward under `bestOfNMarkovSeqDist` with the product
measure expectation of `bestOfNAvgReward` (Section 5, line 385). -/
theorem div_expectedReward_bestOfNMarkovSeqDist_eq [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {π : Y → ℝ} (hπ : IsProbDist π) {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P)
    (r : Matrix Y Y ℝ) (m n : ℕ) :
    expectedReward (bestOfNMarkovSeqDist π P r (m + 1) n) (decomposedReward r (m + 1)) /
      ((m + 1 : ℕ) : ℝ) =
      ∫ ω : Fin (n + 1) → Fin (m + 2) → Y, bestOfNAvgReward r (m + 1) n ω
        ∂(Measure.pi (fun _ : Fin (n + 1) ↦
          (isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure)) := by
  classical
  let Q_m : (Fin (m + 2) → Y) → ℝ := markovSeqDist π P (m + 1)
  have hQm : IsProbDist Q_m := isProbDist_markovSeqDist hπ hP (m + 1)
  let μπ : Measure (Fin (n + 1) → Fin (m + 2) → Y) :=
    Measure.pi (fun _ : Fin (n + 1) ↦ hQm.toPMF.toMeasure)
  have hpi_fin : ∀ ω : Fin (n + 1) → Fin (m + 2) → Y,
      μπ.real {ω} = ∏ i : Fin (n + 1), Q_m (ω i) := by
    intro ω
    have hsing : ({ω} : Set (Fin (n + 1) → Fin (m + 2) → Y)) =
        Set.pi Set.univ (fun i : Fin (n + 1) ↦ ({ω i} : Set (Fin (m + 2) → Y))) := by
      ext η; simp [funext_iff]
    rw [measureReal_def, hsing, Measure.pi_pi]
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      IsProbDist.toPMF_apply]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hQm.nonneg (ω i)),
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ hQm.nonneg (ω i))]
  have hprob_pi : IsProbabilityMeasure
      (Measure.pi fun _ : Fin (n + 1) ↦
        (isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure) :=
    Measure.pi.instIsProbabilityMeasure _
  rw [integral_fintype, expectedReward_def, Finset.sum_div]
  · dsimp [μπ, Q_m] at hpi_fin
    simp_rw [smul_eq_mul, hpi_fin, bestOfNAvgReward_def, avgReward_def,
      bestOfNMarkovSeqDist_def, bestOfNDist_def, Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Finset.sum_eq_single (bestOfNSample (decomposedReward r (m + 1)) ω)
      (fun y _ hy ↦ by simp [hy.symm])
      (fun hy ↦ absurd (Finset.mem_univ _) hy)]
    simp only [↓reduceIte, mul_div_assoc]
  · exact Integrable.of_finite

end BestOfNMarkov

/-! ### 2. Convergence in probability and expectation of `T_{m, exp(m δ)}` (Lemma 5.1) -/

section BestOfNConvergence

variable {Y : Type*} [Fintype Y] [Nonempty Y]
  [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]

private lemma lt_sInf_avgRewardRate_Ici [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P) (_hIrr : P.IsIrreducible)
    (r : Matrix Y Y ℝ) {δ ε : ℝ} (_hδ : 0 < δ) (hε : 0 < ε) :
    ENNReal.ofReal δ < ⨅ s ∈ Set.Ici (optimalFlowReward P r δ + ε), avgRewardRate P hP r s := by
  let sδ : ℝ := optimalFlowReward P r δ
  let F : Set ℝ := Set.Ici (sδ + ε)
  by_contra hle
  push Not at hle
  by_cases hinf_top : (⨅ s ∈ F, avgRewardRate P hP r s) = ∞
  · rw [hinf_top] at hle; exact ENNReal.ofReal_ne_top (top_unique hle)
  · obtain ⟨s₁, hs₁F, hs₁_lt⟩ : ∃ s₁ ∈ F, avgRewardRate P hP r s₁ < ∞ := by
      simpa only [iInf_lt_iff, exists_prop] using lt_top_iff_ne_top.mpr hinf_top
    have hgood := isGoodRateFunction_avgRewardRate hP r
    let K : Set ℝ := {s | avgRewardRate P hP r s ≤ avgRewardRate P hP r s₁} ∩ F
    have hK_comp : IsCompact K :=
      (hgood.isCompact_sublevel _ hs₁_lt.ne).inter_right isClosed_Ici
    have hK_ne : K.Nonempty :=
      ⟨s₁, by simp only [K, Set.mem_inter_iff, Set.mem_ofPred_eq]; exact ⟨le_rfl, hs₁F⟩⟩
    obtain ⟨s₀, ⟨_, hs₀F⟩, hs₀_min⟩ :=
      (hgood.lowerSemicontinuous.lowerSemicontinuousOn K).exists_isMinOn hK_ne hK_comp
    have hs₀_le_iInf : avgRewardRate P hP r s₀ ≤ ⨅ s ∈ F, avgRewardRate P hP r s := by
      refine le_iInf₂ fun s hsF ↦ ?_
      by_cases h : avgRewardRate P hP r s ≤ avgRewardRate P hP r s₁
      · exact hs₀_min ⟨h, hsF⟩
      · exact (not_le.mp h).le.trans'
          (hs₀_min ⟨by simp only [Set.mem_ofPred_eq]; exact le_rfl, hs₁F⟩)
    have hs₀_le_δ : avgRewardRate P hP r s₀ ≤ ENNReal.ofReal δ := hs₀_le_iInf.trans hle
    have hA_bdd : BddAbove {s | avgRewardRate P hP r s ≤ ENNReal.ofReal δ} := by
      convert bddAbove_flowRewardSet P r δ using 1
      ext s
      exact avgRewardRate_le_ofReal_iff hP r s δ
    have hs₀_le_max : s₀ ≤ ldpRateSublevelMax P hP r δ :=
      le_csSup hA_bdd hs₀_le_δ
    rw [← optimalFlowReward_eq_ldpRateSublevelMax hP r δ] at hs₀_le_max
    have hs₀_ge : sδ + ε ≤ s₀ := hs₀F
    linarith

private lemma sInf_avgRewardRate_Ioi_lt [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (r : Matrix Y Y ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    (⨅ s ∈ Set.Ioi (optimalFlowReward P r δ - ε), avgRewardRate P hP r s) < ENNReal.ofReal δ := by
  let sδ : ℝ := optimalFlowReward P r δ
  let s₀ : ℝ := flowExpectedReward r (hIrr.isUnichain hP).stationary P
  have hs₀_rate : avgRewardRate P hP r s₀ = 0 := avgRewardRate_mean_eq_zero hP hIrr r
  let A : Set ℝ := {s | avgRewardRate P hP r s ≤ ENNReal.ofReal δ}
  have hs₀_mem : s₀ ∈ A := by simp only [A, Set.mem_ofPred_eq, hs₀_rate, zero_le]
  have hA_ne : A.Nonempty := ⟨s₀, hs₀_mem⟩
  have hA_bdd : BddAbove A := by
    have hb := bddAbove_flowRewardSet P r δ
    convert hb using 1
    ext s
    exact avgRewardRate_le_ofReal_iff hP r s δ
  have htδ_eq : ldpRateSublevelMax P hP r δ = sδ :=
    (optimalFlowReward_eq_ldpRateSublevelMax hP r δ).symm
  have hs₀_le_sδ : s₀ ≤ sδ := by
    rw [← htδ_eq]; exact le_csSup hA_bdd hs₀_mem
  let η : ℝ := min (ε / 2) 1
  have hη : 0 < η := lt_min (half_pos hε) zero_lt_one
  obtain ⟨s₁, hs₁A, hs₁_gt⟩ : ∃ s₁ ∈ A, sδ - η < s₁ := by
    have hlt : sδ - η < sSup A := by rw [← ldpRateSublevelMax_def, htδ_eq]; linarith
    exact exists_lt_of_lt_csSup hA_ne hlt
  have hs₁_le_sδ : s₁ ≤ sδ := by
    rw [← htδ_eq]; exact le_csSup hA_bdd hs₁A
  rcases le_or_gt s₁ s₀ with hs₁_le_s₀ | hs₀_lt_s₁
  · have hs₀_gt : sδ - ε < s₀ := by
      have : η ≤ ε / 2 := min_le_left _ _
      linarith
    calc (⨅ s ∈ Set.Ioi (sδ - ε), avgRewardRate P hP r s)
        ≤ avgRewardRate P hP r s₀ := biInf_le _ hs₀_gt
      _ = 0 := hs₀_rate
      _ < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
  · let Δ : ℝ := min (ε / 2) ((s₁ - s₀) / 2)
    have hΔ : 0 < Δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hs₀_lt_s₁))
    let sStar : ℝ := s₁ - Δ
    have hsStar_gt : sδ - ε < sStar := by
      have h1 : η ≤ ε / 2 := min_le_left _ _
      have h2 : Δ ≤ ε / 2 := min_le_left _ _
      dsimp [sStar]; linarith
    have hsStar_gt_s₀ : s₀ < sStar := by
      have h2 : Δ ≤ (s₁ - s₀) / 2 := min_le_right _ _
      dsimp [sStar]; linarith
    have hsStar_lt_s₁ : sStar < s₁ := by dsimp [sStar]; linarith
    let θ : ℝ := (s₁ - sStar) / (s₁ - s₀)
    have hden : 0 < s₁ - s₀ := sub_pos.mpr hs₀_lt_s₁
    have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hsStar_lt_s₁) hden
    have hθ_lt_one : θ < 1 := (div_lt_one hden).mpr (by linarith)
    have hcomb : (1 - θ) * s₁ + θ * s₀ = sStar := by
      dsimp [θ]; field_simp [hden.ne']; ring
    have hs₁_ne : avgRewardRate P hP r s₁ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs₁A
    have hs₀_ne : avgRewardRate P hP r s₀ ≠ ∞ := by rw [hs₀_rate]; exact ENNReal.zero_ne_top
    have hconv := avgRewardRate_convex hP r hs₁_ne hs₀_ne
      (sub_nonneg.mpr hθ_lt_one.le) hθ_pos.le (sub_add_cancel 1 θ)
    rw [hcomb, hs₀_rate, mul_zero, add_zero] at hconv
    have hrate_lt : avgRewardRate P hP r sStar < ENNReal.ofReal δ := by
      calc avgRewardRate P hP r sStar
          ≤ ENNReal.ofReal (1 - θ) * avgRewardRate P hP r s₁ := hconv
        _ ≤ ENNReal.ofReal (1 - θ) * ENNReal.ofReal δ :=
            mul_le_mul_of_nonneg_left hs₁A zero_le
        _ = ENNReal.ofReal ((1 - θ) * δ) :=
            (ENNReal.ofReal_mul (sub_nonneg.mpr hθ_lt_one.le)).symm
        _ < ENNReal.ofReal δ :=
            (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (mul_lt_of_lt_one_left hδ (by linarith))
    exact (biInf_le _ hsStar_gt).trans_lt hrate_lt

private lemma tendsto_prob_bestOfNAvgReward_ge
    {π : Y → ℝ} (hπ : IsProbDist π) {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (r : Matrix Y Y ℝ) {δ : ℝ} (hδ : 0 < δ)
    {N : ℕ → ℕ}
    (hN : Tendsto (fun m : ℕ ↦ Real.log ((N m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 δ))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun m : ℕ ↦
        (Measure.pi (fun _ : Fin (N m + 1) ↦
          (isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure)).real
          {ω | optimalFlowReward P r δ + ε ≤ bestOfNAvgReward r (m + 1) (N m) ω})
      atTop (𝓝 0) := by
  classical
  let sδ : ℝ := optimalFlowReward P r δ
  let F : Set ℝ := Set.Ici (sδ + ε)
  have hinf_gt := lt_sInf_avgRewardRate_Ici hP hIrr r hδ hε
  obtain ⟨c, hc_gt, hc_lt⟩ := exists_between hinf_gt
  have hc_pos : 0 < c := lt_of_le_of_lt (ENNReal.ofReal_pos.mpr hδ).le hc_gt
  have hc_ne_top : c ≠ ∞ := hc_lt.ne_top
  let c₀ : ℝ := c.toReal
  have hc₀_eq : ENNReal.ofReal c₀ = c := ENNReal.ofReal_toReal hc_ne_top
  have hc₀_gt_δ : δ < c₀ :=
    (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hc_pos.ne' hc_ne_top)).mp
      (hc₀_eq.symm ▸ hc_gt)
  have hldp := hasLDP_avgReward hπ hP hIrr r
  have hupper := hldp.upper_bound F isClosed_Ici
  have h_ev_S : ∀ᶠ m : ℕ in atTop,
      ((isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure).real
        (avgReward r (m + 1) ⁻¹' F) ≤ Real.exp (-(((m + 1 : ℕ) : ℝ) * c₀)) := by
    have hlt_inf :
        limsup (fun m : ℕ ↦
          ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (((isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure).map
              (avgReward r (m + 1)) F)) atTop < ((-c₀ : ℝ) : EReal) := by
      refine lt_of_le_of_lt hupper ?_
      have hc₀_cast : ((c₀ : ℝ) : EReal) = (c : EReal) := by
        rw [← hc₀_eq, EReal.coe_ennreal_ofReal, max_eq_left (le_of_lt (lt_trans hδ hc₀_gt_δ))]
      rw [EReal.coe_neg, hc₀_cast]
      exact EReal.neg_lt_neg_iff.mpr (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hc_lt)
    filter_upwards [eventually_lt_of_limsup_lt hlt_inf] with m hm
    rw [Measure.map_apply Measurable.of_discrete isClosed_Ici.measurableSet] at hm
    let p_m : ℝ≥0∞ :=
      ((isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure) (avgReward r (m + 1) ⁻¹' F)
    have hp_ne_top : p_m ≠ ∞ := measure_ne_top _ _
    by_cases hp0 : p_m = 0
    · dsimp [p_m, F] at hp0
      rw [measureReal_def, hp0, ENNReal.toReal_zero]
      exact Real.exp_nonneg _
    · rw [measureReal_def]
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog_real : Real.log p_m.toReal < -(((m + 1 : ℕ) : ℝ) * c₀) := by
        change ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log p_m < ((-c₀ : ℝ) : EReal) at hm
        rw [← ENNReal.ofReal_toReal hp_ne_top,
          ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos hp0 hp_ne_top),
          ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hm
        have hmul := mul_lt_mul_of_pos_left hm hm_pos
        rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul, mul_neg] at hmul
      exact (Real.log_le_iff_le_exp (ENNReal.toReal_pos hp0 hp_ne_top)).mp hlog_real.le
  have hunion_le : ∀ m : ℕ,
      (Measure.pi (fun _ : Fin (N m + 1) ↦
        (isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure)).real
        {ω | sδ + ε ≤ bestOfNAvgReward r (m + 1) (N m) ω} ≤
        ((N m + 1 : ℕ) : ℝ) *
          ((isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure).real
            (avgReward r (m + 1) ⁻¹' F) := by
    intro m
    let μ_m := (isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure
    let μπ := Measure.pi (fun _ : Fin (N m + 1) ↦ μ_m)
    have hsub : {ω : Fin (N m + 1) → Fin (m + 2) → Y |
        sδ + ε ≤ bestOfNAvgReward r (m + 1) (N m) ω} ⊆
        ⋃ i : Fin (N m + 1), {ω | avgReward r (m + 1) (ω i) ∈ F} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, bestOfNAvgReward_def, bestOfNSample_def] at hω
      exact Set.mem_iUnion.mpr ⟨bestOfNIndex (decomposedReward r (m + 1)) ω, hω⟩
    have hi_meas : ∀ i : Fin (N m + 1),
        μπ.real {ω | avgReward r (m + 1) (ω i) ∈ F} = μ_m.real (avgReward r (m + 1) ⁻¹' F) := by
      intro i
      have hmp := measurePreserving_eval (fun _ : Fin (N m + 1) ↦ μ_m) i
      have hset : {ω : Fin (N m + 1) → Fin (m + 2) → Y | avgReward r (m + 1) (ω i) ∈ F} =
          (fun ω ↦ ω i) ⁻¹' (avgReward r (m + 1) ⁻¹' F) := rfl
      rw [hset, measureReal_def, hmp.measure_preimage
        (Measurable.of_discrete isClosed_Ici.measurableSet).nullMeasurableSet, ← measureReal_def]
    calc μπ.real {ω | sδ + ε ≤ bestOfNAvgReward r (m + 1) (N m) ω}
        ≤ μπ.real (⋃ i : Fin (N m + 1), {ω | avgReward r (m + 1) (ω i) ∈ F}) :=
          measureReal_mono hsub
      _ ≤ ∑ i : Fin (N m + 1), μπ.real {ω | avgReward r (m + 1) (ω i) ∈ F} :=
          measureReal_iUnion_fintype_le _
      _ = ((N m + 1 : ℕ) : ℝ) * μ_m.real (avgReward r (m + 1) ⁻¹' F) := by
          simp [hi_meas]
  let gap : ℝ := (c₀ - δ) / 2
  have hgap : 0 < gap := half_pos (sub_pos.mpr hc₀_gt_δ)
  have hN_ev : ∀ᶠ m : ℕ in atTop,
      ((N m + 1 : ℕ) : ℝ) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * (δ + gap)) := by
    have hlt : ∀ᶠ m : ℕ in atTop,
        Real.log ((N m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) < δ + gap :=
      hN.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hlt] with m hm
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hN_pos : (0 : ℝ) < ((N m + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hm_pos, mul_comm] at hm
    exact (Real.log_le_iff_le_exp hN_pos).mp hm.le
  have hbound_ev : ∀ᶠ m : ℕ in atTop,
      (Measure.pi (fun _ : Fin (N m + 1) ↦
        (isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure)).real
        {ω | sδ + ε ≤ bestOfNAvgReward r (m + 1) (N m) ω} ≤
        Real.exp (-(((m + 1 : ℕ) : ℝ) * gap)) := by
    filter_upwards [h_ev_S, hN_ev] with m hS hNm
    calc (Measure.pi (fun _ : Fin (N m + 1) ↦
          (isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure)).real
          {ω | sδ + ε ≤ bestOfNAvgReward r (m + 1) (N m) ω}
        ≤ ((N m + 1 : ℕ) : ℝ) *
            ((isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure).real
              (avgReward r (m + 1) ⁻¹' F) := hunion_le m
      _ ≤ Real.exp (((m + 1 : ℕ) : ℝ) * (δ + gap)) *
            Real.exp (-(((m + 1 : ℕ) : ℝ) * c₀)) :=
          mul_le_mul hNm hS measureReal_nonneg (Real.exp_pos _).le
      _ = Real.exp (-(((m + 1 : ℕ) : ℝ) * gap)) := by
          rw [← Real.exp_add]; congr 1; dsimp [gap]; ring
  have hlim_exp : Tendsto (fun m : ℕ ↦ Real.exp (-(((m + 1 : ℕ) : ℝ) * gap))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have h1 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact Filter.tendsto_neg_atTop_atBot.comp (h1.atTop_mul_const hgap)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound_ev

private lemma tendsto_prob_bestOfNAvgReward_le
    {π : Y → ℝ} (hπ : IsProbDist π) {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (r : Matrix Y Y ℝ) {δ : ℝ} (hδ : 0 < δ)
    {N : ℕ → ℕ}
    (hN : Tendsto (fun m : ℕ ↦ Real.log ((N m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 δ))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun m : ℕ ↦
        (Measure.pi (fun _ : Fin (N m + 1) ↦
          (isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure)).real
          {ω | bestOfNAvgReward r (m + 1) (N m) ω ≤ optimalFlowReward P r δ - ε})
      atTop (𝓝 0) := by
  classical
  let sδ : ℝ := optimalFlowReward P r δ
  let G : Set ℝ := Set.Ioi (sδ - ε)
  have hinf_lt := sInf_avgRewardRate_Ioi_lt hP hIrr r hδ hε
  obtain ⟨c, hc_gt, hc_lt⟩ := exists_between hinf_lt
  have hc_pos : 0 < c := lt_of_le_of_lt bot_le hc_gt
  have hc_ne_top : c ≠ ∞ := hc_lt.ne_top
  let c₀ : ℝ := c.toReal
  have hc₀_eq : ENNReal.ofReal c₀ = c := ENNReal.ofReal_toReal hc_ne_top
  have hc₀_pos : 0 < c₀ := ENNReal.toReal_pos hc_pos.ne' hc_ne_top
  have hc₀_lt_δ : c₀ < δ := (ENNReal.ofReal_lt_ofReal_iff hδ).mp (hc₀_eq.symm ▸ hc_lt)
  have hldp := hasLDP_avgReward hπ hP hIrr r
  have hlower := hldp.lower_bound G isOpen_Ioi
  have h_ev_S : ∀ᶠ m : ℕ in atTop,
      Real.exp (-(((m + 1 : ℕ) : ℝ) * c₀)) ≤
        ((isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure).real
          (avgReward r (m + 1) ⁻¹' G) := by
    have hgt_liminf :
        ((-c₀ : ℝ) : EReal) <
          liminf (fun m : ℕ ↦
            ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
              ENNReal.log (((isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure).map
                (avgReward r (m + 1)) G)) atTop := by
      refine lt_of_lt_of_le ?_ hlower
      have hc₀_cast : ((c₀ : ℝ) : EReal) = (c : EReal) := by
        rw [← hc₀_eq, EReal.coe_ennreal_ofReal, max_eq_left hc₀_pos.le]
      rw [EReal.coe_neg, hc₀_cast]
      exact EReal.neg_lt_neg_iff.mpr (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hc_gt)
    filter_upwards [eventually_lt_of_lt_liminf hgt_liminf] with m hm
    rw [Measure.map_apply Measurable.of_discrete isOpen_Ioi.measurableSet] at hm
    let p_m : ℝ≥0∞ :=
      ((isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure) (avgReward r (m + 1) ⁻¹' G)
    have hp_ne_top : p_m ≠ ∞ := measure_ne_top _ _
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hp_pos : 0 < p_m := by
      by_contra hp0
      rw [not_lt, nonpos_iff_eq_zero] at hp0
      dsimp [p_m, G] at hp0
      rw [hp0, ENNReal.log_zero,
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hm_pos))] at hm
      exact not_lt_of_ge bot_le hm
    have hlog_real : -(((m + 1 : ℕ) : ℝ) * c₀) < Real.log p_m.toReal := by
      change ((-c₀ : ℝ) : EReal) <
        ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log p_m at hm
      rw [← ENNReal.ofReal_toReal hp_ne_top,
        ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos hp_pos.ne' hp_ne_top),
        ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hm
      have hmul := mul_lt_mul_of_pos_left hm hm_pos
      rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul, mul_neg] at hmul
    rw [measureReal_def]
    exact (Real.le_log_iff_exp_le (ENNReal.toReal_pos hp_pos.ne' hp_ne_top)).mp hlog_real.le
  have hprod_le : ∀ m : ℕ,
      (Measure.pi (fun _ : Fin (N m + 1) ↦
        (isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure)).real
        {ω | bestOfNAvgReward r (m + 1) (N m) ω ≤ sδ - ε} ≤
        Real.exp (-(((N m + 1 : ℕ) : ℝ) *
          ((isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure).real
            (avgReward r (m + 1) ⁻¹' G))) := by
    intro m
    let μ_m := (isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure
    let μπ := Measure.pi (fun _ : Fin (N m + 1) ↦ μ_m)
    have hprob : IsProbabilityMeasure μ_m := PMF.toMeasure.isProbabilityMeasure _
    have hp_le1 : μ_m.real (avgReward r (m + 1) ⁻¹' G) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hset : {ω : Fin (N m + 1) → Fin (m + 2) → Y |
        bestOfNAvgReward r (m + 1) (N m) ω ≤ sδ - ε} =
        Set.pi Set.univ (fun _ : Fin (N m + 1) ↦ (avgReward r (m + 1) ⁻¹' G)ᶜ) := by
      ext ω
      simp [Set.mem_ofPred_eq, bestOfNAvgReward_succ_eq_sup', G]
    have hcomp_meas : μ_m (avgReward r (m + 1) ⁻¹' G)ᶜ =
        ENNReal.ofReal (1 - μ_m.real (avgReward r (m + 1) ⁻¹' G)) := by
      rw [measure_compl (Measurable.of_discrete isOpen_Ioi.measurableSet) (measure_ne_top _ _),
        measure_univ, measureReal_def,
        ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [measureReal_def, hset, Measure.pi_pi, Finset.prod_const, Finset.card_fin, hcomp_meas,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr hp_le1),
      ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hp_le1) _)]
    calc (1 - μ_m.real (avgReward r (m + 1) ⁻¹' G)) ^ (N m + 1)
        ≤ (Real.exp (-μ_m.real (avgReward r (m + 1) ⁻¹' G))) ^ (N m + 1) :=
          pow_le_pow_left₀ (sub_nonneg.mpr hp_le1)
            (by linarith [Real.add_one_le_exp (-μ_m.real (avgReward r (m + 1) ⁻¹' G))]) _
      _ = Real.exp (-(((N m + 1 : ℕ) : ℝ) * μ_m.real (avgReward r (m + 1) ⁻¹' G))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  let gap : ℝ := (δ - c₀) / 2
  have hgap : 0 < gap := half_pos (sub_pos.mpr hc₀_lt_δ)
  have hN_ev : ∀ᶠ m : ℕ in atTop,
      Real.exp (((m + 1 : ℕ) : ℝ) * (δ - gap)) ≤ ((N m + 1 : ℕ) : ℝ) := by
    have hgt : ∀ᶠ m : ℕ in atTop,
        δ - gap < Real.log ((N m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) :=
      hN.eventually (lt_mem_nhds (by linarith))
    filter_upwards [hgt] with m hm
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hN_pos : (0 : ℝ) < ((N m + 1 : ℕ) : ℝ) := by positivity
    rw [lt_div_iff₀ hm_pos, mul_comm] at hm
    exact (Real.le_log_iff_exp_le hN_pos).mp hm.le
  have hbound_ev : ∀ᶠ m : ℕ in atTop,
      (Measure.pi (fun _ : Fin (N m + 1) ↦
        (isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure)).real
        {ω | bestOfNAvgReward r (m + 1) (N m) ω ≤ sδ - ε} ≤
        Real.exp (-Real.exp (((m + 1 : ℕ) : ℝ) * gap)) := by
    filter_upwards [h_ev_S, hN_ev] with m hS hNm
    have hprod_ge : Real.exp (((m + 1 : ℕ) : ℝ) * gap) ≤
        ((N m + 1 : ℕ) : ℝ) *
          ((isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure).real
            (avgReward r (m + 1) ⁻¹' G) := by
      calc Real.exp (((m + 1 : ℕ) : ℝ) * gap)
          = Real.exp (((m + 1 : ℕ) : ℝ) * (δ - gap)) *
              Real.exp (-(((m + 1 : ℕ) : ℝ) * c₀)) := by
            rw [← Real.exp_add]; congr 1; dsimp [gap]; ring
        _ ≤ ((N m + 1 : ℕ) : ℝ) *
              ((isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure).real
                (avgReward r (m + 1) ⁻¹' G) :=
            mul_le_mul hNm hS (Real.exp_pos _).le (Nat.cast_nonneg _)
    exact (hprod_le m).trans (Real.exp_le_exp.mpr (neg_le_neg hprod_ge))
  have hlim_exp :
      Tendsto (fun m : ℕ ↦ Real.exp (-Real.exp (((m + 1 : ℕ) : ℝ) * gap))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (Real.tendsto_exp_atTop.comp ?_))
    have h1 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact h1.atTop_mul_const hgap
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound_ev

/-- **Lemma 5.1 (`lem:T_m_convergence`, Appendix H)**: for `δ > 0` and any Best-of-`(N m + 1)`
schedule satisfying `(1 / (m + 1)) * log (N m + 1) → δ`, the Best-of-`(N m + 1)` average reward
`T_{m+1, N m + 1}` converges in probability to `s_δ = optimalFlowReward P r δ`. -/
theorem tendsto_bestOfNAvgReward_prob
    {π : Y → ℝ} (hπ : IsProbDist π) {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (r : Matrix Y Y ℝ) {δ : ℝ} (hδ : 0 < δ)
    {N : ℕ → ℕ}
    (hN : Tendsto (fun m : ℕ ↦ Real.log ((N m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 δ))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun m : ℕ ↦
        (Measure.pi (fun _ : Fin (N m + 1) ↦
          (isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure)).real
          {ω | ε ≤ |bestOfNAvgReward r (m + 1) (N m) ω - optimalFlowReward P r δ|})
      atTop (𝓝 0) := by
  classical
  let sδ : ℝ := optimalFlowReward P r δ
  have hsum_lim :
      Tendsto
        (fun m : ℕ ↦
          (Measure.pi (fun _ : Fin (N m + 1) ↦
            (isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure)).real
            {ω | sδ + ε ≤ bestOfNAvgReward r (m + 1) (N m) ω} +
          (Measure.pi (fun _ : Fin (N m + 1) ↦
            (isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure)).real
            {ω | bestOfNAvgReward r (m + 1) (N m) ω ≤ sδ - ε})
        atTop (𝓝 0) := by
    simpa using (tendsto_prob_bestOfNAvgReward_ge hπ hP hIrr r hδ hN hε).add
      (tendsto_prob_bestOfNAvgReward_le hπ hP hIrr r hδ hN hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun m ↦ ?_)
  have hsub : {ω : Fin (N m + 1) → Fin (m + 2) → Y |
      ε ≤ |bestOfNAvgReward r (m + 1) (N m) ω - sδ|} ⊆
      {ω | sδ + ε ≤ bestOfNAvgReward r (m + 1) (N m) ω} ∪
      {ω | bestOfNAvgReward r (m + 1) (N m) ω ≤ sδ - ε} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, le_abs, Set.mem_union] at hω ⊢
    rcases hω with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Corollary 5.2 (expected Best-of-`exp(m δ)` average reward)**: because
`T_{m+1, N m + 1}` is uniformly bounded, convergence in probability implies convergence in
expectation `E[T_{m+1, N m + 1}] → s_δ`. -/
theorem tendsto_integral_bestOfNAvgReward
    {π : Y → ℝ} (hπ : IsProbDist π) {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (r : Matrix Y Y ℝ) {δ : ℝ} (hδ : 0 < δ)
    {N : ℕ → ℕ}
    (hN : Tendsto (fun m : ℕ ↦ Real.log ((N m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 δ)) :
    Tendsto
      (fun m : ℕ ↦
        ∫ ω : Fin (N m + 1) → Fin (m + 2) → Y, bestOfNAvgReward r (m + 1) (N m) ω
          ∂(Measure.pi (fun _ : Fin (N m + 1) ↦
            (isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure)))
      atTop (𝓝 (optimalFlowReward P r δ)) := by
  let sδ : ℝ := optimalFlowReward P r δ
  let rMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun ab : Y × Y ↦ r ab.1 ab.2)
  let rMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun ab : Y × Y ↦ r ab.1 ab.2)
  let M : ℝ := max (rMax - sδ) (sδ - rMin) + 1
  have hM_pos : 0 < M := by
    have hle : rMin ≤ rMax :=
      (Finset.inf'_le (fun ab : Y × Y ↦ r ab.1 ab.2) (Finset.mem_univ (Classical.arbitrary Y,
        Classical.arbitrary Y))).trans
        (Finset.le_sup' (fun ab : Y × Y ↦ r ab.1 ab.2) (Finset.mem_univ _))
    have : 0 ≤ max (rMax - sδ) (sδ - rMin) := le_max_iff.mpr (by
      rcases le_or_gt sδ rMax with h | h
      · exact Or.inl (sub_nonneg.mpr h)
      · exact Or.inr (by linarith))
    dsimp [M]; linarith
  have habs_le_M : ∀ (m : ℕ) (ω : Fin (N m + 1) → Fin (m + 2) → Y),
      |bestOfNAvgReward r (m + 1) (N m) ω - sδ| ≤ M := by
    intro m ω
    obtain ⟨hlo, hhi⟩ := bestOfNAvgReward_succ_mem_Icc r m (N m) ω
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : sδ - rMin ≤ M := (le_max_right _ _).trans (by dsimp [M]; linarith)
      linarith
    · have : rMax - sδ ≤ M := (le_max_left _ _).trans (by dsimp [M]; linarith)
      linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / 2
  have hη : 0 < η := half_pos hε
  have hprob := tendsto_bestOfNAvgReward_prob hπ hP hIrr r hδ hN hη
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hprob (η / M) (div_pos hη hM_pos)
  refine ⟨K, fun m hm ↦ ?_⟩
  let μ_m := (isProbDist_markovSeqDist hπ hP (m + 1)).toPMF.toMeasure
  let μπ := Measure.pi (fun _ : Fin (N m + 1) ↦ μ_m)
  have hprob_pi : IsProbabilityMeasure μπ := Measure.pi.instIsProbabilityMeasure _
  let E : Set (Fin (N m + 1) → Fin (m + 2) → Y) :=
    {ω | η ≤ |bestOfNAvgReward r (m + 1) (N m) ω - sδ|}
  have hE_prob : μπ.real E < η / M := by
    have hdist := hK m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    exact hdist
  have hpt : ∀ ω : Fin (N m + 1) → Fin (m + 2) → Y,
      |bestOfNAvgReward r (m + 1) (N m) ω - sδ| ≤ η + M * E.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ E
    · simp only [E, Set.indicator_of_mem hω, mul_one]
      linarith [habs_le_M m ω]
    · simp only [E, Set.indicator_of_notMem hω, mul_zero, add_zero]
      simp only [E, Set.mem_ofPred_eq, not_le] at hω
      exact hω.le
  rw [Real.dist_eq]
  calc |∫ ω, bestOfNAvgReward r (m + 1) (N m) ω ∂μπ - sδ|
      = |∫ ω, (bestOfNAvgReward r (m + 1) (N m) ω - sδ) ∂μπ| := by
        rw [integral_sub (Integrable.of_finite) (integrable_const _), integral_const,
          probReal_univ, smul_eq_mul, one_mul]
    _ ≤ ∫ ω, |bestOfNAvgReward r (m + 1) (N m) ω - sδ| ∂μπ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, (η + M * E.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μπ :=
        integral_mono (Integrable.of_finite) (Integrable.of_finite) hpt
    _ = η + M * μπ.real E := by
        rw [integral_add (integrable_const _) (Integrable.of_finite),
          integral_const, probReal_univ, smul_eq_mul, one_mul,
          integral_const_mul, integral_indicator (MeasurableSet.of_discrete),
          setIntegral_const, smul_eq_mul, mul_one]
    _ < η + M * (η / M) := by gcongr
    _ = ε := by dsimp [η]; field_simp [hM_pos.ne']; ring

/-- Normalized expected reward under `bestOfNMarkovSeqDist` converges to `s_δ`
(Corollary 5.2). -/
theorem tendsto_div_expectedReward_bestOfNMarkovSeqDist
    {π : Y → ℝ} (hπ : IsProbDist π) {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (r : Matrix Y Y ℝ) {δ : ℝ} (hδ : 0 < δ)
    {N : ℕ → ℕ}
    (hN : Tendsto (fun m : ℕ ↦ Real.log ((N m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 δ)) :
    Tendsto
      (fun m : ℕ ↦
        expectedReward (bestOfNMarkovSeqDist π P r (m + 1) (N m)) (decomposedReward r (m + 1)) /
          ((m + 1 : ℕ) : ℝ))
      atTop (𝓝 (optimalFlowReward P r δ)) := by
  simp_rw [div_expectedReward_bestOfNMarkovSeqDist_eq hπ hP r]
  exact tendsto_integral_bestOfNAvgReward hπ hP hIrr r hδ hN

end BestOfNConvergence

/-! ### 3. Log-Perron Legendre identity and asymptotic KL convergence (Lemma 5.3 & Theorem 2.5) -/

section AsymptoticKLEquivalence

variable {Y : Type*} [Fintype Y] [Nonempty Y]

/-- **Lemma 5.3 (`lem:delta_lambda_relation`, Appendix I)**: when `β` solves
`markovEdgeKL (stationaryTiltedMatrix P r β) P (stationaryTiltedDist P r β) = δ`, the cumulant
`Λ_β = tiltedCumulant P r β` satisfies `δ - β * Λ'_β + Λ_β = 0`. -/
theorem delta_sub_beta_deriv_tiltedCumulant_add_eq_zero
    {P : Matrix Y Y ℝ} (hIrr : P.IsIrreducible) (r : Matrix Y Y ℝ) {β δ : ℝ}
    (hδ : markovEdgeKL (stationaryTiltedMatrix P r β) P (stationaryTiltedDist P r β) = δ) :
    δ - β * deriv (tiltedCumulant P r) β + tiltedCumulant P r β = 0 := by
  rw [← hδ, markovEdgeKL_stationaryTilted_eq hIrr r β, deriv_tiltedCumulant hIrr r β,
    tiltedCumulant_eq_log_perronRoot]
  ring

omit [Nonempty Y] in
/-- Matrix-power expression `∑ y, π(y_0) ∏_{t=1}^m (G_β)_{y_{t-1}, y_t} = π^T G_β^m 1`
(Appendix A, Eq. `eqn:numerator_expression`). -/
theorem sum_markovSeqDist_mul_exp_eq_dotProduct [DecidableEq Y]
    (π : Y → ℝ) (P r : Matrix Y Y ℝ) (β : ℝ) :
    ∀ m : ℕ,
      (∑ y : Fin (m + 1) → Y,
        markovSeqDist π P m y * Real.exp (β * decomposedReward r m y)) =
        π ⬝ᵥ ((tiltedTransitionMatrix P r β ^ m) *ᵥ (1 : Y → ℝ))
  | 0 => by
    have heq := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Y)
      (fun y : Fin 1 → Y ↦ markovSeqDist π P 0 y * Real.exp (β * decomposedReward r 0 y))
      π (fun y ↦ by simp [markovSeqDist_def, decomposedReward_def])
    rw [heq, pow_zero, Matrix.one_mulVec, dotProduct]
    simp
  | m + 1 => by
    have hcons : ∀ (a : Y) (v : Fin (m + 1) → Y),
        markovSeqDist π P (m + 1) (Fin.cons a v) *
          Real.exp (β * decomposedReward r (m + 1) (Fin.cons a v)) =
          π a * (tiltedTransitionMatrix P r β a (v 0) *
            (∏ i : Fin m, P (v i.castSucc) (v i.succ)) *
            Real.exp (β * decomposedReward r m v)) := fun a v ↦ by
      rw [markovSeqDist_def, decomposedReward_def, decomposedReward_def,
        Fin.cons_zero, Fin.prod_univ_succ, Fin.sum_univ_succ,
        mul_add, Real.exp_add, tiltedTransitionMatrix_apply]
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.castSucc_succ, Fin.cons_succ]
      ring
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 2) ↦ Y))
      (fun p : Y × (Fin (m + 1) → Y) ↦
        π p.1 * (tiltedTransitionMatrix P r β p.1 (p.2 0) *
          (∏ i : Fin m, P (p.2 i.castSucc) (p.2 i.succ)) *
          Real.exp (β * decomposedReward r m p.2)))
      (fun y : Fin (m + 2) → Y ↦
        markovSeqDist π P (m + 1) y * Real.exp (β * decomposedReward r (m + 1) y))
      (fun ⟨a, v⟩ ↦ (hcons a v).symm),
      Fintype.sum_prod_type]
    have hrec : ∀ a : Y,
        (∑ v : Fin (m + 1) → Y,
          tiltedTransitionMatrix P r β a (v 0) *
            (∏ i : Fin m, P (v i.castSucc) (v i.succ)) *
            Real.exp (β * decomposedReward r m v)) =
          ((tiltedTransitionMatrix P r β ^ (m + 1)) *ᵥ (1 : Y → ℝ)) a := by
      intro a
      have hsub := sum_markovSeqDist_mul_exp_eq_dotProduct
        (fun b ↦ tiltedTransitionMatrix P r β a b) P r β m
      simp only [markovSeqDist_def, dotProduct] at hsub
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, ← hsub]
    simp_rw [← Finset.mul_sum, hrec, dotProduct]

omit [Nonempty Y] in
/-- Exact finite-horizon KL decomposition (Section 5, Eq. `eq:temp`, with corrected `+ log` sign):
`d_KL(q^{best}_{n+1, m}, q_β) = d_KL(q^{best}_{n+1, m}, Q) - β E_{q^{best}}[r] +`
`log(π^T G_β^m 1)`. -/
theorem discreteKLDiv_bestOfNMarkovSeqDist_tiltedSeqDist_eq [DecidableEq Y]
    {π : Y → ℝ} (hπ : IsProbDist π) {P : Matrix Y Y ℝ} (hP : IsStochasticMatrix P)
    (r : Matrix Y Y ℝ) (β : ℝ) (m n : ℕ) :
    discreteKLDiv (bestOfNMarkovSeqDist π P r m n) (tiltedSeqDist π P r β m) =
      discreteKLDiv (bestOfNMarkovSeqDist π P r m n) (markovSeqDist π P m) -
        β * expectedReward (bestOfNMarkovSeqDist π P r m n) (decomposedReward r m) +
        Real.log (π ⬝ᵥ ((tiltedTransitionMatrix P r β ^ m) *ᵥ (1 : Y → ℝ))) := by
  let Q_m := markovSeqDist π P m
  let q_best := bestOfNMarkovSeqDist π P r m n
  let R_m := decomposedReward r m
  have hQm : IsProbDist Q_m := isProbDist_markovSeqDist hπ hP m
  have hqbest : IsProbDist q_best := isProbDist_bestOfNMarkovSeqDist hπ hP r m n
  have hZ_eq : tiltedPartition Q_m R_m β =
      π ⬝ᵥ ((tiltedTransitionMatrix P r β ^ m) *ᵥ (1 : Y → ℝ)) := by
    rw [tiltedPartition_def, sum_markovSeqDist_mul_exp_eq_dotProduct]
  have hZ_pos : 0 < tiltedPartition Q_m R_m β := tiltedPartition_pos hQm R_m β
  have hsupp : ∀ y : Fin (m + 1) → Y, Q_m y = 0 → q_best y = 0 := fun y hQy ↦ by
    have hle := bestOfNDist_le_succ_mul hQm R_m n y
    rw [hQy, mul_zero] at hle
    exact le_antisymm hle (hqbest.nonneg y)
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, expectedReward_def, Finset.mul_sum, ← hZ_eq]
  simp_rw [tiltedSeqDist_def]
  have hterm : ∀ y : Fin (m + 1) → Y,
      q_best y * Real.log (q_best y / expTiltedDist Q_m R_m β y) =
        q_best y * Real.log (q_best y / Q_m y) - q_best y * (β * R_m y) +
          q_best y * Real.log (tiltedPartition Q_m R_m β) := by
    intro y
    by_cases hQy : Q_m y = 0
    · simp [hQy, hsupp y hQy]
    · by_cases hqy : q_best y = 0
      · simp [hqy]
      · have hratio : q_best y / expTiltedDist Q_m R_m β y =
            (q_best y / Q_m y) * tiltedPartition Q_m R_m β / Real.exp (β * R_m y) := by
          rw [expTiltedDist_def]; field_simp [hQy, hZ_pos.ne', (Real.exp_pos _).ne']
        rw [hratio, Real.log_div
            (mul_ne_zero (div_ne_zero hqy hQy) hZ_pos.ne') (Real.exp_pos _).ne',
          Real.log_mul (div_ne_zero hqy hQy) hZ_pos.ne', Real.log_exp]; ring
  have hsum_eq :
      (∑ y : Fin (m + 1) → Y, q_best y * Real.log (q_best y / expTiltedDist Q_m R_m β y)) =
        ∑ y : Fin (m + 1) → Y,
          (q_best y * Real.log (q_best y / Q_m y) - q_best y * (β * R_m y) +
            q_best y * Real.log (tiltedPartition Q_m R_m β)) :=
    Finset.sum_congr rfl fun y _ ↦ hterm y
  rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hqbest.sum_eq_one, one_mul]
  congr 1; congr 1; exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Asymptotic log-partition limit `(1 / (m + 1)) * log (π^T G_β^{m + 1} 1) → Λ_β`
(Section 5, Eq. (382)). -/
theorem tendsto_div_log_dotProduct_tiltedTransitionMatrix_pow [DecidableEq Y]
    {π : Y → ℝ} (hπ : IsProbDist π) {P : Matrix Y Y ℝ} (hP : P.IsPrimitive)
    (r : Matrix Y Y ℝ) (β : ℝ) :
    Tendsto
      (fun m : ℕ ↦
        Real.log (π ⬝ᵥ ((tiltedTransitionMatrix P r β ^ (m + 1)) *ᵥ (1 : Y → ℝ))) /
          ((m + 1 : ℕ) : ℝ))
      atTop (𝓝 (tiltedCumulant P r β)) := by
  set G := tiltedTransitionMatrix P r β
  have hG : G.IsIrreducible := isIrreducible_tiltedTransitionMatrix hP.isIrreducible r β
  have hlam_pos : 0 < perronRoot G := perronRoot_pos_of_isIrreducible hG
  set c : ℝ := (perronVec Gᵀ ⬝ᵥ perronVec G)⁻¹ * (perronVec Gᵀ ⬝ᵥ (1 : Y → ℝ))
  set L : ℝ := π ⬝ᵥ (c • perronVec G)
  have hc_pos : 0 < c := by
    refine mul_pos (inv_pos.mpr (dotProduct_perronVec_transpose_pos hG)) ?_
    rw [dotProduct]
    exact Finset.sum_pos
      (fun i _ ↦ by simpa using perronVec_pos hG.transpose i) Finset.univ_nonempty
  have hL_pos : 0 < L := by
    dsimp [L]; rw [dotProduct]
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Y, 0 < π a₀ := by
      by_contra! hall
      have hle : ∑ a : Y, π a ≤ 0 := Finset.sum_nonpos fun a _ ↦ hall a
      linarith [hπ.sum_eq_one]
    exact Finset.sum_pos' (fun a _ ↦ mul_nonneg (hπ.nonneg a)
      (mul_nonneg hc_pos.le (perronVec_pos hG a).le))
      ⟨a₀, Finset.mem_univ a₀, mul_pos ha₀ (mul_pos hc_pos (perronVec_pos hG a₀))⟩
  have hvec := (tendsto_inv_perronRoot_pow_smul_pow_mulVec_one hP r β).comp
    (tendsto_add_atTop_nat 1)
  have hdot :
      Tendsto
        (fun m : ℕ ↦ π ⬝ᵥ ((perronRoot G ^ (m + 1))⁻¹ • ((G ^ (m + 1)) *ᵥ (1 : Y → ℝ))))
        atTop (𝓝 L) := by
    simp only [dotProduct]
    exact tendsto_finsetSum Finset.univ fun a _ ↦
      (tendsto_pi_nhds.mp hvec a).const_mul (π a)
  have hlog_dot :
      Tendsto
        (fun m : ℕ ↦
          Real.log (π ⬝ᵥ ((perronRoot G ^ (m + 1))⁻¹ • ((G ^ (m + 1)) *ᵥ (1 : Y → ℝ)))))
        atTop (𝓝 (Real.log L)) :=
    (Real.continuousAt_log hL_pos.ne').tendsto.comp hdot
  have hdiv_zero :
      Tendsto
        (fun m : ℕ ↦
          Real.log (π ⬝ᵥ ((perronRoot G ^ (m + 1))⁻¹ • ((G ^ (m + 1)) *ᵥ (1 : Y → ℝ)))) /
            ((m + 1 : ℕ) : ℝ))
        atTop (𝓝 0) :=
    hlog_dot.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hlim_sum :
      Tendsto
        (fun m : ℕ ↦
          tiltedCumulant P r β +
            Real.log (π ⬝ᵥ ((perronRoot G ^ (m + 1))⁻¹ • ((G ^ (m + 1)) *ᵥ (1 : Y → ℝ)))) /
              ((m + 1 : ℕ) : ℝ))
        atTop (𝓝 (tiltedCumulant P r β)) := by
    simpa using (tendsto_const_nhds (x := tiltedCumulant P r β)).add hdiv_zero
  refine hlim_sum.congr' ?_
  filter_upwards [hdot.eventually (lt_mem_nhds hL_pos)] with m hm_pos
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hlam_pow_pos : 0 < perronRoot G ^ (m + 1) := pow_pos hlam_pos _
  have hscale :
      π ⬝ᵥ ((G ^ (m + 1)) *ᵥ (1 : Y → ℝ)) =
        perronRoot G ^ (m + 1) *
          (π ⬝ᵥ ((perronRoot G ^ (m + 1))⁻¹ • ((G ^ (m + 1)) *ᵥ (1 : Y → ℝ)))) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc π a * ((G ^ (m + 1)) *ᵥ (1 : Y → ℝ)) a
        = (perronRoot G ^ (m + 1) * (perronRoot G ^ (m + 1))⁻¹) *
            (π a * ((G ^ (m + 1)) *ᵥ (1 : Y → ℝ)) a) := by
          rw [mul_inv_cancel₀ hlam_pow_pos.ne', one_mul]
      _ = perronRoot G ^ (m + 1) *
            (π a * ((perronRoot G ^ (m + 1))⁻¹ * ((G ^ (m + 1)) *ᵥ (1 : Y → ℝ)) a)) := by ring
  rw [hscale, Real.log_mul hlam_pow_pos.ne' hm_pos.ne', Real.log_pow,
    tiltedCumulant_eq_log_perronRoot]
  push_cast
  field_simp [hm_ne]
  ring

/-- **Theorem 2.5 (`thm:KL-constrained_best-of-n`, Section 5)**: for primitive `P`, `β ≥ 0`
chosen so that `markovEdgeKL (stationaryTiltedMatrix P r β) P (stationaryTiltedDist P r β) = δ > 0`,
and any Best-of-`(N m + 1)` schedule with `(1 / (m + 1)) * log (N m + 1) → δ`, the normalized KL
divergence `(1 / (m + 1)) * d_KL(q^{best}_{N m + 1, m + 1}, q_β)` converges to `0` as `m → ∞`. -/
theorem tendsto_div_discreteKLDiv_bestOfNMarkovSeqDist_tiltedSeqDist [DecidableEq Y]
    [TopologicalSpace Y] [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : Y → ℝ} (hπ : IsProbDist π) {P : Matrix Y Y ℝ} (hP : P.IsPrimitive)
    (hP_stoch : IsStochasticMatrix P) (r : Matrix Y Y ℝ) {β δ : ℝ} (hβ : 0 ≤ β) (hδ_pos : 0 < δ)
    (hδ_eq : markovEdgeKL (stationaryTiltedMatrix P r β) P (stationaryTiltedDist P r β) = δ)
    {N : ℕ → ℕ}
    (hN : Tendsto (fun m : ℕ ↦ Real.log ((N m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 δ)) :
    Tendsto
      (fun m : ℕ ↦
        (1 / ((m + 1 : ℕ) : ℝ)) *
          discreteKLDiv (bestOfNMarkovSeqDist π P r (m + 1) (N m))
            (tiltedSeqDist π P r β (m + 1)))
      atTop (𝓝 0) := by
  have hrew_lim :
      Tendsto
        (fun m : ℕ ↦
          β * (expectedReward (bestOfNMarkovSeqDist π P r (m + 1) (N m))
            (decomposedReward r (m + 1)) / ((m + 1 : ℕ) : ℝ)))
        atTop (𝓝 (β * deriv (tiltedCumulant P r) β)) := by
    rw [deriv_tiltedCumulant hP.isIrreducible r β,
      ← optimalFlowReward_eq_flowExpectedReward hP_stoch hP.isIrreducible r hβ hδ_pos.le hδ_eq]
    exact (tendsto_div_expectedReward_bestOfNMarkovSeqDist hπ hP_stoch hP.isIrreducible
      r hδ_pos hN).const_mul β
  have hlog_lim := tendsto_div_log_dotProduct_tiltedTransitionMatrix_pow hπ hP r β
  have hupper_lim :
      Tendsto
        (fun m : ℕ ↦
          Real.log ((N m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) -
          β * (expectedReward (bestOfNMarkovSeqDist π P r (m + 1) (N m))
            (decomposedReward r (m + 1)) / ((m + 1 : ℕ) : ℝ)) +
          Real.log (π ⬝ᵥ ((tiltedTransitionMatrix P r β ^ (m + 1)) *ᵥ (1 : Y → ℝ))) /
            ((m + 1 : ℕ) : ℝ))
        atTop (𝓝 0) := by
    have h := (hN.sub hrew_lim).add hlog_lim
    rwa [delta_sub_beta_deriv_tiltedCumulant_add_eq_zero hP.isIrreducible r hδ_eq] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ))) hupper_lim
    (Eventually.of_forall fun m ↦ ?_) (Eventually.of_forall fun m ↦ ?_)
  · have hqbest := isProbDist_bestOfNMarkovSeqDist hπ hP_stoch r (m + 1) (N m)
    have hqtilt := isProbDist_tiltedSeqDist hπ hP_stoch r β (m + 1)
    refine mul_nonneg (by positivity)
      (discreteKLDiv_nonneg hqbest.nonneg hqtilt.nonneg hqbest.sum_eq_one hqtilt.sum_eq_one
        fun y hqy ↦ ?_)
    have hQm : IsProbDist (markovSeqDist π P (m + 1)) :=
      isProbDist_markovSeqDist hπ hP_stoch (m + 1)
    have hZ_pos : 0 < tiltedPartition (markovSeqDist π P (m + 1)) (decomposedReward r (m + 1)) β :=
      tiltedPartition_pos hQm _ β
    have hQy : markovSeqDist π P (m + 1) y = 0 := by
      rw [tiltedSeqDist_def, expTiltedDist_def, div_eq_zero_iff] at hqy
      rcases hqy with hmul | hZ0
      · exact (mul_eq_zero.mp hmul).resolve_right (Real.exp_pos _).ne'
      · exact absurd hZ0 hZ_pos.ne'
    have hle := bestOfNDist_le_succ_mul hQm (decomposedReward r (m + 1)) (N m) y
    rw [hQy, mul_zero] at hle
    exact le_antisymm hle (hqbest.nonneg y)
  · rw [discreteKLDiv_bestOfNMarkovSeqDist_tiltedSeqDist_eq hπ hP_stoch r β (m + 1) (N m)]
    have hkl_le :
        discreteKLDiv (bestOfNMarkovSeqDist π P r (m + 1) (N m)) (markovSeqDist π P (m + 1)) ≤
          Real.log ((N m + 1 : ℕ) : ℝ) := by
      push_cast
      exact discreteKLDiv_bestOfNDist_le_log (isProbDist_markovSeqDist hπ hP_stoch (m + 1))
        (decomposedReward r (m + 1)) (N m)
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    calc (1 / ((m + 1 : ℕ) : ℝ)) *
          (discreteKLDiv (bestOfNMarkovSeqDist π P r (m + 1) (N m))
              (markovSeqDist π P (m + 1)) -
            β * expectedReward (bestOfNMarkovSeqDist π P r (m + 1) (N m))
              (decomposedReward r (m + 1)) +
            Real.log (π ⬝ᵥ ((tiltedTransitionMatrix P r β ^ (m + 1)) *ᵥ (1 : Y → ℝ))))
        = discreteKLDiv (bestOfNMarkovSeqDist π P r (m + 1) (N m)) (markovSeqDist π P (m + 1)) /
            ((m + 1 : ℕ) : ℝ) -
          β * (expectedReward (bestOfNMarkovSeqDist π P r (m + 1) (N m))
            (decomposedReward r (m + 1)) / ((m + 1 : ℕ) : ℝ)) +
          Real.log (π ⬝ᵥ ((tiltedTransitionMatrix P r β ^ (m + 1)) *ᵥ (1 : Y → ℝ))) /
            ((m + 1 : ℕ) : ℝ) := by ring
      _ ≤ Real.log ((N m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) -
          β * (expectedReward (bestOfNMarkovSeqDist π P r (m + 1) (N m))
            (decomposedReward r (m + 1)) / ((m + 1 : ℕ) : ℝ)) +
          Real.log (π ⬝ᵥ ((tiltedTransitionMatrix P r β ^ (m + 1)) *ᵥ (1 : Y → ℝ))) /
            ((m + 1 : ℕ) : ℝ) := by
          gcongr

end AsymptoticKLEquivalence

end Papers.arxiv_2610_01828
