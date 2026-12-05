module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Chen, Jie Bian, Yulian Wu, Vincent Y.
   F. Tan, "Asymptotically Optimal Best Arm Identification with Fixed-Budget under Differential
   Privacy", arXiv:2610.04600 (v1), https://arxiv.org/abs/2610.04600v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04600.SlackDecay

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Asymptotic Error-Exponent Upper Bound for `AO-Pri-BAI`

This module formalizes, under standard Lean axioms, the Borel–Cantelli almost-sure realization of
the good events, the almost-sure convergence $\varepsilon_{6, T}(\delta_T) \to 0$, deterministic
strict-positivity and filter boundedness/coboundedness
guards on the final Gibbs error probability and normalized log-error rate, the pathwise
large-deviation proof in Appendix G, the main asymptotic upper-bound
theorem on both general probability spaces with horizon projections and
the canonical product horizon space `Measure.infinitePi`, and a concrete two-arm intended-domain
benchmark verifying joint satisfiability of pure $\varepsilon$-differential privacy, the almost-sure
asymptotic error-exponent lower bound, and strict positivity $0 < \tau^*(\theta^*)$ from
`arXiv:2610.04600v1`.

## Main declarations

- `Papers.arxiv_2610_04600.ae_eventually_goodEvents`,
  `Papers.arxiv_2610_04600.ae_infinitePi_eventually_goodEvents`,
  `Papers.arxiv_2610_04600.ae_eventually_goodEvent5_and_goodEvent6`,
  `Papers.arxiv_2610_04600.ae_infinitePi_eventually_goodEvent5_and_goodEvent6`:
  Borel–Cantelli realization of Good Events 1–3, 5, and 6 under $\delta_T = 1 / T^3$.
- `Papers.arxiv_2610_04600.ae_tendsto_eps6_zero`,
  `Papers.arxiv_2610_04600.ae_infinitePi_tendsto_eps6_zero`:
  almost-sure decay $\varepsilon_{6, T}(\delta_T) \to 0$.
- `Papers.arxiv_2610_04600.volume_altSet_toReal_mem_Icc`,
  `Papers.arxiv_2610_04600.volume_altSet_toReal_pos`,
  `Papers.arxiv_2610_04600.finalGibbsMeasure_real_altSet_ge`,
  `Papers.arxiv_2610_04600.finalGibbsMeasure_real_altSet_pos`,
  `Papers.arxiv_2610_04600.runFinalGibbs_real_bestArm_ne_pos`,
  `Papers.arxiv_2610_04600.isBoundedUnder_ge_neg_div_log_runFinalGibbs`,
  `Papers.arxiv_2610_04600.isCoboundedUnder_ge_neg_div_log_runFinalGibbs`,
  `Papers.arxiv_2610_04600.isBoundedUnder_le_neg_div_log_runFinalGibbs`,
  `Papers.arxiv_2610_04600.isCoboundedUnder_le_neg_div_log_runFinalGibbs`:
  deterministic positivity and boundedness/coboundedness guards on the final Gibbs error
  probability and normalized log-error rate, eliminating `Real.log 0 = 0` and unbounded `ℝ`
  `liminf` defaults.
- `Papers.arxiv_2610_04600.pathwise_upperBound_altSet`,
  `Papers.arxiv_2610_04600.pathwise_upperBound`:
  pathwise large-deviation bound along any trajectory sequence eventually in `goodEvent5 ∩
  goodEvent6` with vanishing `eps6`.
- `Papers.arxiv_2610_04600.upperBound`,
  `Papers.arxiv_2610_04600.upperBound_altSet`,
  `Papers.arxiv_2610_04600.ae_infinitePi_upperBound`,
  `Papers.arxiv_2610_04600.ae_infinitePi_upperBound_altSet`:
  main asymptotic upper-bound theorem.
- `Papers.arxiv_2610_04600.aoPriTwoArmBenchmark_joint_dp_and_upperBound`:
  concrete non-degenerate $K = 2$ benchmark instantiation on $\theta^* = (3 / 4, 1 / 4)$ with
  $\alpha = 1 / 4$ and $\beta_t = t + 1$.

## Source correspondence

From `arXiv:2610.04600v1`:
- `Appendix/good_events_proof.tex` (Appendix I), Lemma I.8 (`\label{lem:GE6control}`,
  lines 1396–1406): `ae_tendsto_eps6_zero`, `ae_infinitePi_tendsto_eps6_zero`.
- `Appendix/upper_bound_proof.tex` (Appendix G, lines 19–105):
  `ae_eventually_goodEvents`, `ae_eventually_goodEvent5_and_goodEvent6`,
  `pathwise_upperBound_altSet`, `pathwise_upperBound`.
- `Sections/upper_bound.tex`, Theorem 6.1 (`\label{thm:UpperBound}`, lines 5–8):
  `upperBound`, `upperBound_altSet`, `ae_infinitePi_upperBound`, `ae_infinitePi_upperBound_altSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04600

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Borel–Cantelli Good-Event Realization and Almost-Sure Decay of `eps6` -/

private lemma ae_eventually_of_measureReal_ge {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → Set Ω)
    (hmeas : ∀ T, 1 ≤ T → MeasurableSet (E T))
    (hprob : ∀ T, 1 ≤ T → 1 - deltaSchedule T ≤ P.real (E T)) :
    ∀ᵐ ω ∂P, ∀ᶠ T in atTop, ω ∈ E T := by
  let B : ℕ → Set Ω := fun T ↦ if T = 0 then ∅ else (E T)ᶜ
  have hPB : ∀ T : ℕ, P (B T) ≤ ENNReal.ofReal (deltaSchedule T) := fun T ↦ by
    rcases Nat.eq_zero_or_pos T with rfl | hT_pos
    · simp [B]
    · have hne0 : T ≠ 0 := hT_pos.ne'
      simp only [B, hne0, ↓reduceIte]
      have hc : P.real (E T)ᶜ ≤ deltaSchedule T := by
        have h1 := probReal_compl_eq_one_sub (μ := P) (hmeas T hT_pos)
        linarith [hprob T hT_pos]
      rw [measureReal_def] at hc
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (E T)ᶜ)]
      exact ENNReal.ofReal_le_ofReal hc
  have htsum : (∑' T : ℕ, P (B T)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((tsum_le_tsum hPB).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg deltaSchedule_nonneg summable_deltaSchedule).symm)
  filter_upwards [ae_eventually_notMem htsum] with ω hω
  filter_upwards [eventually_ge_atTop 1, hω] with T hT hnotB
  have hne0 : T ≠ 0 := by omega
  simpa [B, hne0] using hnotB

/-- On any probability space $(\Omega, P)$ equipped with measurable horizon projections
`proj T : Ω → AoPriRun K T` having marginal law `aoPriMeasure hK ε α β θ_star T`, Good Events 1,
2, and 3 hold eventually almost surely under $\delta_T = 1 / T^3$ when $K \ge 2$, $\varepsilon > 0$,
and $\theta^* \in \Theta$. -/
theorem ae_eventually_goodEvents {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε α : ℝ} {β : ℕ → ℝ} {θ_star : Fin K → ℝ}
    (proj : (T : ℕ) → Ω → AoPriRun K T)
    (hproj_meas : ∀ T, Measurable (proj T))
    (hproj_map : ∀ T, P.map (proj T) = aoPriMeasure hK ε α β θ_star T)
    (hε : 0 < ε) (hθ : θ_star ∈ paramSpace K) :
    ∀ᵐ ω ∂P, ∀ᶠ T in atTop,
      proj T ω ∈ goodEvent1 K ε θ_star T (deltaSchedule T) ∧
        proj T ω ∈ goodEvent2 K T ∧
        proj T ω ∈ goodEvent3 K ε α T (deltaSchedule T) := by
  have hP_prob : IsProbabilityMeasure P := ⟨by
    have h0 := congrArg (fun μ ↦ μ Set.univ) (hproj_map 0)
    rw [Measure.map_apply (hproj_meas 0) MeasurableSet.univ, Set.preimage_univ] at h0
    exact h0.trans (instIsProbabilityMeasureAoPriMeasure hK ε α β θ_star 0).measure_univ⟩
  have hae1 : ∀ᵐ ω ∂P, ∀ᶠ T in atTop,
      proj T ω ∈ goodEvent1 K ε θ_star T (deltaSchedule T) := by
    refine ae_eventually_of_measureReal_ge P
      (fun T ↦ proj T ⁻¹' goodEvent1 K ε θ_star T (deltaSchedule T))
      (fun T _ ↦
        (measurableSet_goodEvent1 K ε θ_star T (deltaSchedule T)).preimage (hproj_meas T))
      fun T hT ↦ ?_
    rw [measureReal_def, ← Measure.map_apply (hproj_meas T)
      (measurableSet_goodEvent1 K ε θ_star T (deltaSchedule T)), ← measureReal_def, hproj_map T]
    exact aoPriMeasure_goodEvent1 hK hε α β hθ T (deltaSchedule_pos hT)
  have hae2 : ∀ᵐ ω ∂P, ∀ T : ℕ, proj T ω ∈ goodEvent2 K T := by
    rw [ae_all_iff]
    intro T
    have hae_T := ae_aoPriMeasure_goodEvent2 hK ε α β θ_star T
    rw [← hproj_map T, ae_iff] at hae_T
    rw [ae_iff]
    change (P.map (proj T)) (goodEvent2 K T)ᶜ = 0 at hae_T
    rwa [Measure.map_apply (hproj_meas T) (measurableSet_goodEvent2 K T).compl] at hae_T
  have hae3 : ∀ᵐ ω ∂P, ∀ᶠ T in atTop,
      proj T ω ∈ goodEvent3 K ε α T (deltaSchedule T) := by
    refine ae_eventually_of_measureReal_ge P
      (fun T ↦ proj T ⁻¹' goodEvent3 K ε α T (deltaSchedule T))
      (fun T _ ↦ (measurableSet_goodEvent3 K ε α T (deltaSchedule T)).preimage (hproj_meas T))
      fun T hT ↦ ?_
    rw [measureReal_def, ← Measure.map_apply (hproj_meas T)
      (measurableSet_goodEvent3 K ε α T (deltaSchedule T)), ← measureReal_def, hproj_map T]
    exact aoPriMeasure_goodEvent3 hK ε α β θ_star T (deltaSchedule_pos hT)
  filter_upwards [hae1, hae2, hae3] with ω h1 h2 h3
  filter_upwards [h1, h3] with T hT1 hT3
  exact ⟨hT1, h2 T, hT3⟩

/-- Specialization of `ae_eventually_goodEvents` to the canonical product horizon space
`Measure.infinitePi (fun T : ℕ ↦ aoPriMeasure hK ε α β θ_star T)`. -/
theorem ae_infinitePi_eventually_goodEvents {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ}
    (hε : 0 < ε) (α : ℝ) (β : ℕ → ℝ) {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K) :
    ∀ᵐ ω ∂Measure.infinitePi (fun T : ℕ ↦ aoPriMeasure hK ε α β θ_star T),
      ∀ᶠ T in atTop,
        ω T ∈ goodEvent1 K ε θ_star T (deltaSchedule T) ∧
          ω T ∈ goodEvent2 K T ∧
          ω T ∈ goodEvent3 K ε α T (deltaSchedule T) :=
  ae_eventually_goodEvents
    (Measure.infinitePi (fun T : ℕ ↦ aoPriMeasure hK ε α β θ_star T)) hK
    (fun T ω ↦ ω T) (fun T ↦ measurable_pi_apply T)
    (fun T ↦ Measure.infinitePi_map_eval _ T) hε hθ

/-- On any probability space $(\Omega, P)$ equipped with measurable projections `proj T` having
marginal law `aoPriMeasure hK ε α β θ_star T`, both Good Event 5 and Good Event 6 hold eventually
almost surely under $\delta_T = 1 / T^3$ when $K \ge 2$, $\varepsilon > 0$,
$\alpha \in (0, 1 / 2)$, $\theta^* \in \Theta$, and `HasUniqueBestArm θ_star`. -/
theorem ae_eventually_goodEvent5_and_goodEvent6 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε α : ℝ} {β : ℕ → ℝ} {θ_star : Fin K → ℝ}
    (proj : (T : ℕ) → Ω → AoPriRun K T)
    (hproj_meas : ∀ T, Measurable (proj T))
    (hproj_map : ∀ T, P.map (proj T) = aoPriMeasure hK ε α β θ_star T)
    (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hθ : θ_star ∈ paramSpace K)
    (huniq : HasUniqueBestArm θ_star) :
    ∀ᵐ ω ∂P, ∀ᶠ T in atTop,
      proj T ω ∈ goodEvent5 K ε α θ_star T (deltaSchedule T) ∧
        proj T ω ∈ goodEvent6 K ε α θ_star T (deltaSchedule T) := by
  filter_upwards [ae_eventually_goodEvents P hK proj hproj_meas hproj_map hε hθ] with ω hω
  filter_upwards [eventually_ge_atTop 1, eventually_thresholdT5_le hK ε hα θ_star, hω]
    with T hT ht5 ⟨h1, h2, h3⟩
  exact ⟨goodEvent1_inter_goodEvent3_subset_goodEvent5_of_thresholdT5_le hK hε hα hθ
      (deltaSchedule_pos hT) (deltaSchedule_le_one hT) ht5 ⟨h1, h3⟩,
    goodEvent1_inter_goodEvent2_inter_goodEvent3_subset_goodEvent6 hK hε hα hθ huniq hT
      (deltaSchedule_pos hT) (deltaSchedule_le_one hT) ⟨⟨h1, h2⟩, h3⟩⟩

/-- Specialization of `ae_eventually_goodEvent5_and_goodEvent6` to the canonical product horizon
space `Measure.infinitePi (fun T : ℕ ↦ aoPriMeasure hK ε α β θ_star T)`. -/
theorem ae_infinitePi_eventually_goodEvent5_and_goodEvent6 {K : ℕ} [NeZero K] (hK : 2 ≤ K)
    {ε α : ℝ} (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (β : ℕ → ℝ)
    {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K) (huniq : HasUniqueBestArm θ_star) :
    ∀ᵐ ω ∂Measure.infinitePi (fun T : ℕ ↦ aoPriMeasure hK ε α β θ_star T),
      ∀ᶠ T in atTop,
        ω T ∈ goodEvent5 K ε α θ_star T (deltaSchedule T) ∧
          ω T ∈ goodEvent6 K ε α θ_star T (deltaSchedule T) :=
  ae_eventually_goodEvent5_and_goodEvent6
    (Measure.infinitePi (fun T : ℕ ↦ aoPriMeasure hK ε α β θ_star T)) hK
    (fun T ω ↦ ω T) (fun T ↦ measurable_pi_apply T)
    (fun T ↦ Measure.infinitePi_map_eval _ T) hε hα hθ huniq

/-- On any probability space $(\Omega, P)$ equipped with measurable projections `proj T` having
marginal law `aoPriMeasure hK ε α β θ_star T`, if $K \ge 2$, $\varepsilon > 0$,
$\alpha \in (0, 1 / 2)$, $\beta_t \to \infty$, and $\theta^* \in \Theta$, then the empirical
allocation slack $\varepsilon_{6, T}(\delta_T)$ converges to $0$ almost surely as $T \to \infty$. -/
theorem ae_tendsto_eps6_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε α : ℝ} {β : ℕ → ℝ} {θ_star : Fin K → ℝ}
    (proj : (T : ℕ) → Ω → AoPriRun K T)
    (hproj_meas : ∀ T, Measurable (proj T))
    (hproj_map : ∀ T, P.map (proj T) = aoPriMeasure hK ε α β θ_star T)
    (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : Tendsto β atTop atTop)
    (hθ : θ_star ∈ paramSpace K) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ eps6 ε α θ_star (deltaSchedule T) (proj T ω)) atTop (𝓝 0) := by
  have ht_t6 : Tendsto (fun T : ℕ ↦
      2 * ε * ((thresholdT6 K ε α θ_star T (deltaSchedule T) - 1 : ℕ) : ℝ) / (T : ℝ))
      atTop (𝓝 0) := by
    have hsub1 : Tendsto (fun T : ℕ ↦
        ((thresholdT6 K ε α θ_star T (deltaSchedule T) - 1 : ℕ) : ℝ) / (T : ℝ)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_thresholdT6_div_zero hK ε hα θ_star)
        (Filter.Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Filter.Eventually.of_forall fun _ ↦
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ 1)) (Nat.cast_nonneg _))
    simpa using (hsub1.const_mul (2 * ε)).congr fun T ↦ by ring
  have ht_gam : Tendsto (fun T : ℕ ↦
      (2 * ε / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, explorationGamma α t) atTop (𝓝 0) := by
    simpa using ((tendsto_avg_explorationGamma_zero hα).const_mul (2 * ε)).congr fun T ↦ by ring
  have ht_az : Tendsto (fun T : ℕ ↦
      ε * (K : ℝ) *
        Real.sqrt (Real.log (2 * (K : ℝ) * (T : ℝ) / deltaSchedule T) / (2 * (T : ℝ))))
      atTop (𝓝 0) :=
    tendsto_azumaTerm_zero K ε
  filter_upwards [ae_eventually_goodEvents P hK proj hproj_meas hproj_map hε hθ,
    ae_tendsto_minRegret_zero P hK proj hproj_meas hproj_map hε hβ] with ω hge hmin
  have ht_dev : Tendsto (fun T : ℕ ↦
      (2 * lipschitzConst θ_star / (T : ℝ)) *
        ∑ t ∈ Finset.Icc (thresholdT6 K ε α θ_star T (deltaSchedule T)) T,
          meanEstDev θ_star (proj T ω) t) atTop (𝓝 0) := by
    have h1 := tendsto_avg_meanEstDev_zero hK hε hα θ_star (fun T ↦ proj T ω)
      (hge.mono fun T ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩)
    simpa using (h1.const_mul (2 * lipschitzConst θ_star)).congr fun T ↦ by ring
  have ht_max : Tendsto (fun T : ℕ ↦ maxRegret ε (proj T ω)) atTop (𝓝 0) :=
    tendsto_maxRegret_zero hε (fun T ↦ proj T ω) (hge.mono fun T ⟨_, h2, _⟩ ↦ h2)
  have hsum := ((((ht_t6.add ht_dev).add ht_max).add hmin).add ht_gam).add ht_az
  simp only [add_zero] at hsum
  exact hsum.congr fun T ↦ (eps6_def ε α θ_star (deltaSchedule T) (proj T ω)).symm

/-- Specialization of `ae_tendsto_eps6_zero` to the canonical product horizon space
`Measure.infinitePi (fun T : ℕ ↦ aoPriMeasure hK ε α β θ_star T)`. -/
theorem ae_infinitePi_tendsto_eps6_zero {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε α : ℝ}
    (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop)
    {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K) :
    ∀ᵐ ω ∂Measure.infinitePi (fun T : ℕ ↦ aoPriMeasure hK ε α β θ_star T),
      Tendsto (fun T : ℕ ↦ eps6 ε α θ_star (deltaSchedule T) (ω T)) atTop (𝓝 0) :=
  ae_tendsto_eps6_zero
    (Measure.infinitePi (fun T : ℕ ↦ aoPriMeasure hK ε α β θ_star T)) hK
    (fun T ω ↦ ω T) (fun T ↦ measurable_pi_apply T)
    (fun T ↦ Measure.infinitePi_map_eval _ T) hε hα hβ hθ

/-! ### 2. Deterministic Positivity and Boundedness/Coboundedness Guards on Final Gibbs Mass -/

/-- For $K \ge 2$ and any $\theta^* \in \mathbb{R}^K$, the Lebesgue volume of `altSet θ_star`
satisfies $1 / 4 \le \mathrm{vol}(\mathrm{Alt}(\theta^*)) \le 1$. -/
theorem volume_altSet_toReal_mem_Icc {K : ℕ} [NeZero K] (hK : 2 ≤ K) (θ_star : Fin K → ℝ) :
    (volume (altSet θ_star)).toReal ∈ Set.Icc (1 / 4 : ℝ) 1 := by
  have hm := measureReal_restrict_altForArm_mem_Icc hK (bestArm θ_star)
  rwa [measureReal_def, Measure.restrict_apply_univ, ← altSet_def] at hm

/-- For $K \ge 2$ and any $\theta^* \in \mathbb{R}^K$, `0 < (volume (altSet θ_star)).toReal`. -/
theorem volume_altSet_toReal_pos {K : ℕ} [NeZero K] (hK : 2 ≤ K) (θ_star : Fin K → ℝ) :
    0 < (volume (altSet θ_star)).toReal :=
  lt_of_lt_of_le (by norm_num) (volume_altSet_toReal_mem_Icc hK θ_star).1

/-- For $K \ge 2$ and any $\theta^* \in \mathbb{R}^K$, `(volume (altSet θ_star)).toReal ≤ 1`. -/
theorem volume_altSet_toReal_le_one {K : ℕ} [NeZero K] (hK : 2 ≤ K) (θ_star : Fin K → ℝ) :
    (volume (altSet θ_star)).toReal ≤ 1 :=
  (volume_altSet_toReal_mem_Icc hK θ_star).2

private lemma integrableOn_gibbsExp {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (c m : Fin K → ℝ)
    (hm : m ∈ paramSpace K) {S : Set (Fin K → ℝ)} (hS : S ⊆ paramSpace K)
    (hSm : MeasurableSet S) :
    IntegrableOn (fun θ : Fin K → ℝ ↦
      Real.exp (- ∑ a : Fin K, c a * bernoulliDiv ε (θ a) (m a))) S volume := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact ((measure_mono hS).trans_eq (volume_paramSpace K)).trans_lt ENNReal.one_lt_top⟩
  have hcont : Continuous (fun θ : Fin K → ℝ ↦
      Real.exp (- ∑ a : Fin K, c a * bernoulliDiv ε (θ a) (m a))) := by
    have : ∀ a : Fin K, Continuous fun θ : Fin K → ℝ ↦ bernoulliDiv ε (θ a) (m a) := fun a ↦
      (continuous_bernoulliDiv_fst hε (mem_paramSpace_iff.mp hm a)).comp (continuous_apply a)
    fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable (Real.exp (∑ a : Fin K, |c a| * ε))
    (ae_restrict_of_forall_mem hSm fun θ hθ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  calc - ∑ a : Fin K, c a * bernoulliDiv ε (θ a) (m a)
      ≤ |∑ a : Fin K, c a * bernoulliDiv ε (θ a) (m a)| := neg_le_abs _
    _ ≤ ∑ a : Fin K, |c a * bernoulliDiv ε (θ a) (m a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin K, |c a| * ε := Finset.sum_le_sum fun a _ ↦ by
        have hma := mem_paramSpace_iff.mp hm a
        rw [abs_mul, abs_of_nonneg (bernoulliDiv_nonneg hε hma _)]
        exact mul_le_mul_of_nonneg_left
          (bernoulliDiv_le_eps hε (mem_Icc_of_mem_paramSpace (hS hθ) a) hma) (abs_nonneg _)

/-- Deterministic exponential lower bound on the final Gibbs mass of `altSet θ_star`: if
$\varepsilon \ge 0$, $m \in \Theta$, and $\sum_a N_a = T$, then
$\mathrm{vol}(\mathrm{Alt}(\theta^*)) e^{-T \varepsilon} \le q_{\mathrm{Final}}(\mathrm{Alt}
(\theta^*))$. -/
theorem finalGibbsMeasure_real_altSet_ge {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 ≤ ε)
    {N : Fin K → ℕ} {T : ℕ} (hN : ∑ a : Fin K, N a = T) {m : Fin K → ℝ} (hm : m ∈ paramSpace K)
    (θ_star : Fin K → ℝ) :
    (volume (altSet θ_star)).toReal * Real.exp (-(T : ℝ) * ε) ≤
      (finalGibbsMeasure ε N m).real (altSet θ_star) := by
  have halt_meas : MeasurableSet (altSet θ_star) := by
    rw [altSet_def]; exact measurableSet_altForArm K (bestArm θ_star)
  have halt_sub : altSet θ_star ⊆ paramSpace K := fun _ h ↦ (mem_altSet_iff.mp h).1
  have halt_lt_top : volume (altSet θ_star) < ⊤ := by
    rw [altSet_def]; exact volume_altForArm_lt_top K (bestArm θ_star)
  have hZ_pos := finalGibbsPartition_pos hε N hm
  have hZ_le := finalGibbsPartition_le_one hε N hm
  rw [finalGibbsMeasure_real_apply hε N hm halt_meas, Set.inter_eq_self_of_subset_left halt_sub]
  have hint := integrableOn_gibbsExp hε (fun a ↦ (N a : ℝ)) m hm halt_sub halt_meas
  have hpt : ∀ θ ∈ altSet θ_star,
      Real.exp (-(T : ℝ) * ε) ≤
        Real.exp (- ∑ a : Fin K, (N a : ℝ) * bernoulliDiv ε (θ a) (m a)) := fun θ hθ ↦ by
    rw [Real.exp_le_exp]
    have hsum_le : ∑ a : Fin K, (N a : ℝ) * bernoulliDiv ε (θ a) (m a) ≤
        ∑ a : Fin K, (N a : ℝ) * ε :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
        (bernoulliDiv_le_eps hε (mem_Icc_of_mem_paramSpace (halt_sub hθ) a)
          (mem_paramSpace_iff.mp hm a)) (Nat.cast_nonneg _)
    have hN_cast : ∑ a : Fin K, (N a : ℝ) = (T : ℝ) := by exact_mod_cast hN
    rw [← Finset.sum_mul, hN_cast] at hsum_le
    linarith
  have hnum_ge : (volume (altSet θ_star)).toReal * Real.exp (-(T : ℝ) * ε) ≤
      ∫ θ in altSet θ_star, Real.exp (- ∑ a : Fin K, (N a : ℝ) * bernoulliDiv ε (θ a) (m a)) := by
    simpa [setIntegral_const, Measure.real, smul_eq_mul] using
      setIntegral_mono_on (integrableOn_const halt_lt_top.ne) hint halt_meas hpt
  have hnum_nn : 0 ≤ ∫ θ in altSet θ_star,
      Real.exp (- ∑ a : Fin K, (N a : ℝ) * bernoulliDiv ε (θ a) (m a)) :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  exact hnum_ge.trans (le_div_self hnum_nn hZ_pos hZ_le)

/-- Strict positivity $0 < q_{\mathrm{Final}}(\mathrm{Alt}(\theta^*))$ for $K \ge 2$,
$\varepsilon \ge 0$, and $m \in \Theta$. -/
theorem finalGibbsMeasure_real_altSet_pos {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ} (hε : 0 ≤ ε)
    (N : Fin K → ℕ) {m : Fin K → ℝ} (hm : m ∈ paramSpace K) (θ_star : Fin K → ℝ) :
    0 < (finalGibbsMeasure ε N m).real (altSet θ_star) :=
  lt_of_lt_of_le (mul_pos (volume_altSet_toReal_pos hK θ_star) (Real.exp_pos _))
    (finalGibbsMeasure_real_altSet_ge hε (T := ∑ a, N a) rfl hm θ_star)

/-- Upper bound $q_{\mathrm{Final}}(\mathrm{Alt}(\theta^*)) \le 1$ on the final Gibbs alternative
mass. -/
theorem finalGibbsMeasure_real_altSet_le_one {K : ℕ} [NeZero K] (ε : ℝ) (N : Fin K → ℕ)
    (m θ_star : Fin K → ℝ) :
    (finalGibbsMeasure ε N m).real (altSet θ_star) ≤ 1 :=
  measureReal_le_one

/-- Along every horizon-$T$ trajectory $\omega$, the final Gibbs error probability satisfies
$\mathrm{vol}(\mathrm{Alt}(\theta^*)) e^{-T \varepsilon} \le
\mathbb{P}_{\theta \sim q_{\mathrm{Final}}}(\mathrm{bestArm}(\theta) \ne
\mathrm{bestArm}(\theta^*))$. -/
theorem runFinalGibbs_real_bestArm_ne_ge {K T : ℕ} [NeZero K] {ε : ℝ} (hε : 0 ≤ ε)
    (θ_star : Fin K → ℝ) (ω : AoPriRun K T) :
    (volume (altSet θ_star)).toReal * Real.exp (-(T : ℝ) * ε) ≤
      (runFinalGibbs ε ω).real {θ : Fin K → ℝ | bestArm θ ≠ bestArm θ_star} := by
  rw [runFinalGibbs_def, finalGibbsMeasure_real_bestArm_ne_eq_altSet]
  exact finalGibbsMeasure_real_altSet_ge hε (sum_runPullCount_eq ω le_rfl)
    (runPrivMean_mem_paramSpace ω T) θ_star

/-- Along every horizon-$T$ trajectory $\omega$ with $K \ge 2$ and $\varepsilon \ge 0$, the final
Gibbs error probability is strictly positive, guarding `Real.log` away from $0$. -/
theorem runFinalGibbs_real_bestArm_ne_pos {K T : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ} (hε : 0 ≤ ε)
    (θ_star : Fin K → ℝ) (ω : AoPriRun K T) :
    0 < (runFinalGibbs ε ω).real {θ : Fin K → ℝ | bestArm θ ≠ bestArm θ_star} :=
  lt_of_lt_of_le (mul_pos (volume_altSet_toReal_pos hK θ_star) (Real.exp_pos _))
    (runFinalGibbs_real_bestArm_ne_ge hε θ_star ω)

/-- Along every horizon-$T$ trajectory $\omega$, the final Gibbs error probability is at most
$1$. -/
theorem runFinalGibbs_real_bestArm_ne_le_one {K T : ℕ} [NeZero K] (ε : ℝ) (θ_star : Fin K → ℝ)
    (ω : AoPriRun K T) :
    (runFinalGibbs ε ω).real {θ : Fin K → ℝ | bestArm θ ≠ bestArm θ_star} ≤ 1 := by
  rw [runFinalGibbs_def]
  exact measureReal_le_one

/-- Deterministic nonnegativity and explicit upper bound on the normalized log-error rate
$-\frac{1}{T} \log \mathbb{P}_{\theta \sim q_{\mathrm{Final}}}(\mathrm{bestArm}(\theta) \ne
\mathrm{bestArm}(\theta^*))$ for every horizon $T \in \mathbb{N}$ and trajectory $\omega$. -/
theorem neg_div_log_runFinalGibbs_mem_Icc {K T : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ} (hε : 0 ≤ ε)
    (θ_star : Fin K → ℝ) (ω : AoPriRun K T) :
    -(1 / (T : ℝ)) *
        Real.log ((runFinalGibbs ε ω).real {θ : Fin K → ℝ | bestArm θ ≠ bestArm θ_star}) ∈
      Set.Icc (0 : ℝ) (ε - Real.log (volume (altSet θ_star)).toReal) := by
  have hV_pos := volume_altSet_toReal_pos hK θ_star
  have hV_le := volume_altSet_toReal_le_one hK θ_star
  have hlogV_np : Real.log (volume (altSet θ_star)).toReal ≤ 0 := Real.log_nonpos hV_pos.le hV_le
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · simp only [Nat.cast_zero, div_zero, neg_zero, zero_mul, Set.mem_Icc, le_refl, true_and]
    linarith
  · have hT_rpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT_pos
    set p := (runFinalGibbs ε ω).real {θ : Fin K → ℝ | bestArm θ ≠ bestArm θ_star}
    have hp_pos : 0 < p := runFinalGibbs_real_bestArm_ne_pos hK hε θ_star ω
    have hp_le : p ≤ 1 := runFinalGibbs_real_bestArm_ne_le_one ε θ_star ω
    have hp_ge : (volume (altSet θ_star)).toReal * Real.exp (-(T : ℝ) * ε) ≤ p :=
      runFinalGibbs_real_bestArm_ne_ge hε θ_star ω
    refine ⟨?_, ?_⟩
    · have hlog_np : Real.log p ≤ 0 := Real.log_nonpos hp_pos.le hp_le
      nlinarith [one_div_pos.mpr hT_rpos]
    · have hlog_ge : Real.log (volume (altSet θ_star)).toReal - (T : ℝ) * ε ≤ Real.log p := by
        have h1 := Real.log_le_log (mul_pos hV_pos (Real.exp_pos _)) hp_ge
        rw [Real.log_mul hV_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
        linarith
      have hrate_le : -(1 / (T : ℝ)) * Real.log p ≤
          ε + (-Real.log (volume (altSet θ_star)).toReal) / (T : ℝ) := by
        have hmul := mul_le_mul_of_nonpos_left hlog_ge
          (neg_nonpos.mpr (one_div_pos.mpr hT_rpos).le)
        have hrhs : -(1 / (T : ℝ)) * (Real.log (volume (altSet θ_star)).toReal - (T : ℝ) * ε) =
            ε + (-Real.log (volume (altSet θ_star)).toReal) / (T : ℝ) := by
          field_simp [hT_rpos.ne']; ring
        linarith
      have hdiv_le : (-Real.log (volume (altSet θ_star)).toReal) / (T : ℝ) ≤
          -Real.log (volume (altSet θ_star)).toReal :=
        div_le_self (by linarith) hT1
      linarith

/-- Lower boundedness `IsBoundedUnder (· ≥ ·) atTop` of the normalized final Gibbs log-error rate
along every trajectory sequence, guarding `Filter.liminf` on `ℝ` against vacuous defaults. -/
theorem isBoundedUnder_ge_neg_div_log_runFinalGibbs {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ}
    (hε : 0 ≤ ε) (θ_star : Fin K → ℝ) (ω_seq : (T : ℕ) → AoPriRun K T) :
    IsBoundedUnder (· ≥ ·) atTop fun T : ℕ ↦
      -(1 / (T : ℝ)) *
        Real.log ((runFinalGibbs ε (ω_seq T)).real {θ | bestArm θ ≠ bestArm θ_star}) :=
  ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun T ↦
    (neg_div_log_runFinalGibbs_mem_Icc hK hε θ_star (ω_seq T)).1)⟩

/-- Coboundedness `IsCoboundedUnder (· ≥ ·) atTop` of the normalized final Gibbs log-error rate
along every trajectory sequence, ensuring `Filter.liminf` on `ℝ` never hits the unbounded `sSup = 0`
default. -/
theorem isCoboundedUnder_ge_neg_div_log_runFinalGibbs {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ}
    (hε : 0 ≤ ε) (θ_star : Fin K → ℝ) (ω_seq : (T : ℕ) → AoPriRun K T) :
    IsCoboundedUnder (· ≥ ·) atTop fun T : ℕ ↦
      -(1 / (T : ℝ)) *
        Real.log ((runFinalGibbs ε (ω_seq T)).real {θ | bestArm θ ≠ bestArm θ_star}) :=
  isCoboundedUnder_ge_of_le atTop
    (x := ε - Real.log (volume (altSet θ_star)).toReal)
    (fun T ↦ (neg_div_log_runFinalGibbs_mem_Icc hK hε θ_star (ω_seq T)).2)

/-- Upper boundedness `IsBoundedUnder (· ≤ ·) atTop` of the normalized final Gibbs log-error rate
along every trajectory sequence. -/
theorem isBoundedUnder_le_neg_div_log_runFinalGibbs {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ}
    (hε : 0 ≤ ε) (θ_star : Fin K → ℝ) (ω_seq : (T : ℕ) → AoPriRun K T) :
    IsBoundedUnder (· ≤ ·) atTop fun T : ℕ ↦
      -(1 / (T : ℝ)) *
        Real.log ((runFinalGibbs ε (ω_seq T)).real {θ | bestArm θ ≠ bestArm θ_star}) :=
  ⟨ε - Real.log (volume (altSet θ_star)).toReal,
    eventually_map.mpr (Filter.Eventually.of_forall fun T ↦
      (neg_div_log_runFinalGibbs_mem_Icc hK hε θ_star (ω_seq T)).2)⟩

/-- Coboundedness `IsCoboundedUnder (· ≤ ·) atTop` of the normalized final Gibbs log-error rate
along every trajectory sequence. -/
theorem isCoboundedUnder_le_neg_div_log_runFinalGibbs {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ}
    (hε : 0 ≤ ε) (θ_star : Fin K → ℝ) (ω_seq : (T : ℕ) → AoPriRun K T) :
    IsCoboundedUnder (· ≤ ·) atTop fun T : ℕ ↦
      -(1 / (T : ℝ)) *
        Real.log ((runFinalGibbs ε (ω_seq T)).real {θ | bestArm θ ≠ bestArm θ_star}) :=
  isCoboundedUnder_le_of_le atTop (x := 0)
    (fun T ↦ (neg_div_log_runFinalGibbs_mem_Icc hK hε θ_star (ω_seq T)).1)

/-! ### 3. Pathwise Large-Deviation Proof of the Asymptotic Upper Bound -/

private lemma exists_radius_box_bernoulliDiv_le {K : ℕ} [NeZero K] {ε : ℝ} (hε : 0 ≤ ε)
    {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ ρ > 0,
      let B : Set (Fin K → ℝ) :=
        Set.pi Set.univ fun a ↦ Set.Icc (θ_star a - ρ) (θ_star a + ρ)
      B ⊆ paramSpace K ∧
        (volume B).toReal = (2 * ρ) ^ K ∧
        ∀ θ ∈ B, ∀ a : Fin K, bernoulliDiv ε (θ a) (θ_star a) ≤ ζ := by
  have hex : ∀ a : Fin K, ∃ δ > 0, ∀ p : ℝ,
      |p - θ_star a| < δ → bernoulliDiv ε p (θ_star a) ≤ ζ := fun a ↦ by
    have hθa := mem_paramSpace_iff.mp hθ a
    have hcont := (continuous_bernoulliDiv_fst hε hθa).continuousAt (x := θ_star a)
    obtain ⟨δ, hδ, hlt⟩ := Metric.continuousAt_iff.mp hcont ζ hζ
    refine ⟨δ, hδ, fun p hp ↦ ?_⟩
    have h1 := hlt (by simpa [Real.dist_eq] using hp)
    rw [Real.dist_eq, bernoulliDiv_self hε hθa, sub_zero,
      abs_of_nonneg (bernoulliDiv_nonneg hε hθa p)] at h1
    exact h1.le
  choose δ_fn hδ_pos hδ_le using hex
  have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty δ_fn :=
    (Finset.lt_inf'_iff _).mpr fun a _ ↦ hδ_pos a
  have hxi_pos : 0 < marginXi θ_star := marginXi_pos hθ
  set ρ := min (marginXi θ_star) ((Finset.univ.inf' Finset.univ_nonempty δ_fn) / 2)
  have hρ_pos : 0 < ρ := lt_min hxi_pos (half_pos hinf_pos)
  refine ⟨ρ, hρ_pos, ?_, ?_, ?_⟩
  · intro θ hθB
    rw [mem_paramSpace_iff]
    intro a
    have ha := hθB a trivial
    have hρ_xi : ρ ≤ marginXi θ_star := min_le_left _ _
    exact ⟨by linarith [ha.1, four_mul_marginXi_le θ_star a],
      by linarith [ha.2, le_one_sub_four_mul_marginXi θ_star a]⟩
  · have hbox : (Set.pi Set.univ fun a : Fin K ↦ Set.Icc (θ_star a - ρ) (θ_star a + ρ)) =
        Set.Icc (fun a ↦ θ_star a - ρ) (fun a ↦ θ_star a + ρ) := by
      ext θ; simp [Pi.le_def]
    rw [hbox, Real.volume_Icc_pi_toReal (fun a ↦ by linarith)]
    have hdiff : ∀ a : Fin K, (θ_star a + ρ) - (θ_star a - ρ) = 2 * ρ := fun _ ↦ by ring
    simp [hdiff]
  · intro θ hθB a
    have ha := hθB a trivial
    have hρ_lt : ρ < δ_fn a := by
      have h1 : ρ ≤ (Finset.univ.inf' Finset.univ_nonempty δ_fn) / 2 := min_le_right _ _
      have h2 : Finset.univ.inf' Finset.univ_nonempty δ_fn ≤ δ_fn a :=
        Finset.inf'_le δ_fn (Finset.mem_univ a)
      linarith [hδ_pos a]
    exact hδ_le a (θ a) ((abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩).trans_lt hρ_lt)

private lemma runFinalGibbs_real_altSet_le_of_goodEvent5_and_goodEvent6 {K T : ℕ} [NeZero K]
    (hK : 2 ≤ K) {ε α : ℝ} (hε : 0 < ε) {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K)
    (hT : 1 ≤ T) {ω : AoPriRun K T}
    (hω5 : ω ∈ goodEvent5 K ε α θ_star T (deltaSchedule T))
    (hω6 : ω ∈ goodEvent6 K ε α θ_star T (deltaSchedule T))
    {ζ ρ : ℝ} (hρ : 0 < ρ)
    (hB_sub : (Set.pi Set.univ fun a ↦ Set.Icc (θ_star a - ρ) (θ_star a + ρ)) ⊆ paramSpace K)
    (hB_vol : (volume (Set.pi Set.univ fun a ↦
      Set.Icc (θ_star a - ρ) (θ_star a + ρ))).toReal = (2 * ρ) ^ K)
    (hB_div : ∀ θ ∈ (Set.pi Set.univ fun a ↦ Set.Icc (θ_star a - ρ) (θ_star a + ρ)),
      ∀ a : Fin K, bernoulliDiv ε (θ a) (θ_star a) ≤ ζ) :
    optExponent ε θ_star - eps6 ε α θ_star (deltaSchedule T) ω - 2 * eps5 K ε α θ_star T - ζ -
        (1 / (T : ℝ)) * Real.log (((2 * ρ) ^ K)⁻¹) ≤
      -(1 / (T : ℝ)) * Real.log ((runFinalGibbs ε ω).real (altSet θ_star)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  set N : Fin K → ℕ := fun a ↦ runPullCount ω a T
  set m : Fin K → ℝ := runPrivMean ω T
  have hm : m ∈ paramSpace K := runPrivMean_mem_paramSpace ω T
  set B : Set (Fin K → ℝ) := Set.pi Set.univ fun a ↦ Set.Icc (θ_star a - ρ) (θ_star a + ρ)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have halt_meas : MeasurableSet (altSet θ_star) := by
    rw [altSet_def]; exact measurableSet_altForArm K (bestArm θ_star)
  have halt_sub : altSet θ_star ⊆ paramSpace K := fun _ h ↦ (mem_altSet_iff.mp h).1
  -- Density ratio R_T(θ) = q_Final(θ) / q_Final(θ^*)
  set R_T : (Fin K → ℝ) → ℝ := fun θ ↦
    finalGibbsDensity ε N m θ / finalGibbsDensity ε N m θ_star
  set c_star : ℝ := Real.exp (∑ a : Fin K, (N a : ℝ) * bernoulliDiv ε (θ_star a) (m a))
  have hc_star_pos : 0 < c_star := Real.exp_pos _
  have hRT_eq : ∀ θ ∈ paramSpace K,
      R_T θ = Real.exp (- ∑ a : Fin K, (N a : ℝ) * bernoulliDiv ε (θ a) (m a)) * c_star :=
    fun θ hθ_in ↦ by
      dsimp only [R_T, c_star]
      rw [finalGibbsDensity_div_finalGibbsDensity hε.le N hm hθ_in hθ, ← Real.exp_add]
      congr 1; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  have hRT_pos : ∀ θ ∈ paramSpace K, 0 < R_T θ := fun θ hθ_in ↦ by
    rw [hRT_eq θ hθ_in]; exact mul_pos (Real.exp_pos _) hc_star_pos
  have hint_RT : ∀ {S : Set (Fin K → ℝ)}, S ⊆ paramSpace K → MeasurableSet S →
      IntegrableOn R_T S volume := fun {S} hS hSm ↦
    IntegrableOn.congr_fun
      ((integrableOn_gibbsExp hε.le (fun a ↦ (N a : ℝ)) m hm hS hSm).mul_const c_star)
      (fun θ hθS ↦ (hRT_eq θ (hS hθS)).symm) hSm
  -- Express q_Final(Alt(θ^*)) as ratio of integrals of R_T
  have hprob_eq : (runFinalGibbs ε ω).real (altSet θ_star) =
      (∫ θ in altSet θ_star, R_T θ) / (∫ θ in paramSpace K, R_T θ) := by
    rw [runFinalGibbs_def, finalGibbsMeasure_real_apply hε.le N hm halt_meas,
      Set.inter_eq_self_of_subset_left halt_sub]
    have hnum_eq : (∫ θ in altSet θ_star, R_T θ) =
        (∫ θ in altSet θ_star,
          Real.exp (- ∑ a : Fin K, (N a : ℝ) * bernoulliDiv ε (θ a) (m a))) * c_star := by
      rw [← integral_mul_const]
      exact setIntegral_congr_fun halt_meas fun θ hθA ↦ hRT_eq θ (halt_sub hθA)
    have hZ_int : ∫ θ in paramSpace K,
        Real.exp (- ∑ a : Fin K, (N a : ℝ) * bernoulliDiv ε (θ a) (m a)) =
        finalGibbsPartition ε N m := by
      have huniv := finalGibbsMeasure_real_apply hε.le N hm MeasurableSet.univ
      rw [probReal_univ, Set.univ_inter] at huniv
      exact (div_eq_one_iff_eq (finalGibbsPartition_pos hε.le N hm).ne').mp huniv.symm
    have hden_eq : (∫ θ in paramSpace K, R_T θ) = finalGibbsPartition ε N m * c_star := by
      rw [← hZ_int, ← integral_mul_const]
      exact setIntegral_congr_fun (measurableSet_paramSpace K) fun θ hθP ↦ hRT_eq θ hθP
    rw [hnum_eq, hden_eq, mul_div_mul_right _ _ hc_star_pos.ne']
  -- Good Event 5 bounds on log R_T(θ)
  have hGE5 : ∀ θ ∈ paramSpace K,
      |(1 / (T : ℝ)) * Real.log (R_T θ) +
          ∑ a : Fin K, runEmpDesign ω a * bernoulliDiv ε (θ a) (θ_star a)| ≤
        eps5 K ε α θ_star T := fun θ hθP ↦ by
    rw [eps5_def]
    exact mem_goodEvent5_iff.mp hω5 θ hθP
  -- Good Event 6 lower bound on I_T(θ) for θ ∈ Alt(θ^*)
  have hGE6_alt : ∀ θ ∈ altSet θ_star,
      optExponent ε θ_star - eps6 ε α θ_star (deltaSchedule T) ω ≤
        ∑ a : Fin K, runEmpDesign ω a * bernoulliDiv ε (θ a) (θ_star a) := fun θ hθA ↦ by
    have hgap := (mem_goodEvent6_iff.mp hω6).2
    have hprob := isProbDist_runEmpDesign ω hT
    have hbdd : BddBelow
        ((fun θ' : Fin K → ℝ ↦ ∑ a : Fin K, runEmpDesign ω a * bernoulliDiv ε (θ' a) (θ_star a)) ''
          altSet θ_star) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨θ', _, rfl⟩
      exact Finset.sum_nonneg fun a _ ↦
        mul_nonneg (hprob.nonneg a) (bernoulliDiv_nonneg hε.le (mem_paramSpace_iff.mp hθ a) _)
    have hinf_le : empExponent ε θ_star (runEmpDesign ω) ≤
        ∑ a : Fin K, runEmpDesign ω a * bernoulliDiv ε (θ a) (θ_star a) := by
      rw [empExponent_def]
      exact csInf_le hbdd ⟨θ, hθA, rfl⟩
    linarith
  -- Equation (8.4): numerator integral bound
  set E_num := optExponent ε θ_star - eps6 ε α θ_star (deltaSchedule T) ω - eps5 K ε α θ_star T
  have hnum_le : ∫ θ in altSet θ_star, R_T θ ≤ Real.exp (-(T : ℝ) * E_num) := by
    have hpt : ∀ θ ∈ altSet θ_star, R_T θ ≤ Real.exp (-(T : ℝ) * E_num) := fun θ hθA ↦ by
      have h5 := (abs_le.mp (hGE5 θ (halt_sub hθA))).2
      have h6 := hGE6_alt θ hθA
      have hlog_le : (1 / (T : ℝ)) * Real.log (R_T θ) ≤ -E_num := by
        dsimp only [E_num]; linarith
      have hlog_T : Real.log (R_T θ) ≤ -(T : ℝ) * E_num := by
        have hmul := mul_le_mul_of_nonneg_left hlog_le hT_pos.le
        rw [← mul_assoc, mul_one_div_cancel hT_pos.ne', one_mul] at hmul
        linarith
      rw [← Real.exp_log (hRT_pos θ (halt_sub hθA))]
      exact Real.exp_le_exp.mpr hlog_T
    have halt_lt_top : volume (altSet θ_star) < ⊤ := by
      rw [altSet_def]; exact volume_altForArm_lt_top K (bestArm θ_star)
    calc ∫ θ in altSet θ_star, R_T θ
        ≤ ∫ _ in altSet θ_star, Real.exp (-(T : ℝ) * E_num) :=
          setIntegral_mono_on (hint_RT halt_sub halt_meas)
            (integrableOn_const halt_lt_top.ne) halt_meas hpt
      _ = (volume (altSet θ_star)).toReal * Real.exp (-(T : ℝ) * E_num) := by
          simp [Measure.real, smul_eq_mul]
      _ ≤ 1 * Real.exp (-(T : ℝ) * E_num) :=
          mul_le_mul_of_nonneg_right (volume_altSet_toReal_le_one hK θ_star) (Real.exp_pos _).le
      _ = Real.exp (-(T : ℝ) * E_num) := one_mul _
  -- Equation (8.5): denominator integral lower bound via box B
  set E_den := ζ + eps5 K ε α θ_star T
  have hden_ge : (2 * ρ) ^ K * Real.exp (-(T : ℝ) * E_den) ≤ ∫ θ in paramSpace K, R_T θ := by
    have hprob := isProbDist_runEmpDesign ω hT
    have hpt : ∀ θ ∈ B, Real.exp (-(T : ℝ) * E_den) ≤ R_T θ := fun θ hθB ↦ by
      have hIT_le : ∑ a : Fin K, runEmpDesign ω a * bernoulliDiv ε (θ a) (θ_star a) ≤ ζ := by
        calc ∑ a : Fin K, runEmpDesign ω a * bernoulliDiv ε (θ a) (θ_star a)
            ≤ ∑ a : Fin K, runEmpDesign ω a * ζ :=
              Finset.sum_le_sum fun a _ ↦
                mul_le_mul_of_nonneg_left (hB_div θ hθB a) (hprob.nonneg a)
          _ = ζ := by rw [← Finset.sum_mul, hprob.sum_eq_one, one_mul]
      have h5 := (abs_le.mp (hGE5 θ (hB_sub hθB))).1
      have hlog_ge : -E_den ≤ (1 / (T : ℝ)) * Real.log (R_T θ) := by
        dsimp only [E_den]; linarith
      have hlog_T : -(T : ℝ) * E_den ≤ Real.log (R_T θ) := by
        have hmul := mul_le_mul_of_nonneg_left hlog_ge hT_pos.le
        rw [← mul_assoc, mul_one_div_cancel hT_pos.ne', one_mul] at hmul
        linarith
      rw [← Real.exp_log (hRT_pos θ (hB_sub hθB))]
      exact Real.exp_le_exp.mpr hlog_T
    have hB_lt_top : volume B < ⊤ :=
      ((measure_mono hB_sub).trans_eq (volume_paramSpace K)).trans_lt ENNReal.one_lt_top
    have hB_int : (2 * ρ) ^ K * Real.exp (-(T : ℝ) * E_den) ≤ ∫ θ in B, R_T θ := by
      have h1 := setIntegral_mono_on (integrableOn_const hB_lt_top.ne) (hint_RT hB_sub hB_meas)
        hB_meas hpt
      simpa [Measure.real, hB_vol, smul_eq_mul] using h1
    have hsub_int : ∫ θ in B, R_T θ ≤ ∫ θ in paramSpace K, R_T θ :=
      setIntegral_mono_set (hint_RT Subset.rfl (measurableSet_paramSpace K))
        (ae_restrict_of_forall_mem (measurableSet_paramSpace K) fun θ hθP ↦ (hRT_pos θ hθP).le)
        (Filter.Eventually.of_forall hB_sub)
    exact hB_int.trans hsub_int
  -- Combine numerator and denominator bounds and apply -(1 / T) * log
  have hBvol_pos : 0 < (2 * ρ) ^ K := by positivity
  have hden_pos : 0 < (2 * ρ) ^ K * Real.exp (-(T : ℝ) * E_den) :=
    mul_pos hBvol_pos (Real.exp_pos _)
  have hrat_le : (runFinalGibbs ε ω).real (altSet θ_star) ≤
      ((2 * ρ) ^ K)⁻¹ *
        Real.exp (-(T : ℝ) * (optExponent ε θ_star - eps6 ε α θ_star (deltaSchedule T) ω -
          2 * eps5 K ε α θ_star T - ζ)) := by
    rw [hprob_eq]
    have h1 : (∫ θ in altSet θ_star, R_T θ) / (∫ θ in paramSpace K, R_T θ) ≤
        Real.exp (-(T : ℝ) * E_num) / ((2 * ρ) ^ K * Real.exp (-(T : ℝ) * E_den)) := by
      have hnum_nn : 0 ≤ ∫ θ in altSet θ_star, R_T θ :=
        setIntegral_nonneg halt_meas fun θ hθA ↦ (hRT_pos θ (halt_sub hθA)).le
      exact (div_le_div_of_nonneg_left hnum_nn hden_pos hden_ge).trans
        (div_le_div_of_nonneg_right hnum_le hden_pos.le)
    refine h1.trans_eq ?_
    have hexp_eq : Real.exp (-(T : ℝ) * E_num) =
        Real.exp (-(T : ℝ) * (optExponent ε θ_star - eps6 ε α θ_star (deltaSchedule T) ω -
          2 * eps5 K ε α θ_star T - ζ)) * Real.exp (-(T : ℝ) * E_den) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [E_num, E_den]
      ring
    rw [hexp_eq, mul_div_mul_right _ _ (Real.exp_pos _).ne', div_eq_inv_mul]
  have hmass_pos : 0 < (runFinalGibbs ε ω).real (altSet θ_star) := by
    rw [runFinalGibbs_def]
    exact finalGibbsMeasure_real_altSet_pos hK hε.le N hm θ_star
  have hlog_rat : Real.log ((runFinalGibbs ε ω).real (altSet θ_star)) ≤
      Real.log (((2 * ρ) ^ K)⁻¹) -
        (T : ℝ) * (optExponent ε θ_star - eps6 ε α θ_star (deltaSchedule T) ω -
          2 * eps5 K ε α θ_star T - ζ) := by
    have h1 := Real.log_le_log hmass_pos hrat_le
    rw [Real.log_mul (inv_pos.mpr hBvol_pos).ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith
  have hmul := mul_le_mul_of_nonpos_left hlog_rat (neg_nonpos.mpr (one_div_pos.mpr hT_pos).le)
  have hlhs : -(1 / (T : ℝ)) *
      (Real.log (((2 * ρ) ^ K)⁻¹) -
        (T : ℝ) * (optExponent ε θ_star - eps6 ε α θ_star (deltaSchedule T) ω -
          2 * eps5 K ε α θ_star T - ζ)) =
      optExponent ε θ_star - eps6 ε α θ_star (deltaSchedule T) ω - 2 * eps5 K ε α θ_star T - ζ -
        (1 / (T : ℝ)) * Real.log (((2 * ρ) ^ K)⁻¹) := by
    field_simp [hT_pos.ne']; ring
  linarith

/-- Pathwise asymptotic lower bound on $-\frac{1}{T} \log q_{\mathrm{Final}}(\mathrm{Alt}
(\theta^*))$ along any trajectory sequence eventually in `goodEvent5 ∩ goodEvent6` with
$\varepsilon_{6, T}(\delta_T) \to 0$. -/
theorem pathwise_upperBound_altSet {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε α : ℝ} (hε : 0 < ε)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K)
    (ω_seq : (T : ℕ) → AoPriRun K T)
    (hge : ∀ᶠ T in atTop,
      ω_seq T ∈ goodEvent5 K ε α θ_star T (deltaSchedule T) ∧
        ω_seq T ∈ goodEvent6 K ε α θ_star T (deltaSchedule T))
    (heps6 : Tendsto (fun T : ℕ ↦ eps6 ε α θ_star (deltaSchedule T) (ω_seq T)) atTop (𝓝 0)) :
    optExponent ε θ_star ≤
      liminf (fun T : ℕ ↦
        -(1 / (T : ℝ)) * Real.log ((runFinalGibbs ε (ω_seq T)).real (altSet θ_star))) atTop := by
  set v : ℕ → ℝ := fun T ↦
    -(1 / (T : ℝ)) * Real.log ((runFinalGibbs ε (ω_seq T)).real (altSet θ_star))
  have hv_eq : v = fun T : ℕ ↦
      -(1 / (T : ℝ)) *
        Real.log ((runFinalGibbs ε (ω_seq T)).real {θ | bestArm θ ≠ bestArm θ_star}) := by
    ext T
    dsimp only [v]
    rw [runFinalGibbs_def, finalGibbsMeasure_real_bestArm_ne_eq_altSet]
  have hv_cobdd : IsCoboundedUnder (· ≥ ·) atTop v := by
    rw [hv_eq]
    exact isCoboundedUnder_ge_neg_div_log_runFinalGibbs hK hε.le θ_star ω_seq
  suffices hforall : ∀ ζ : ℝ, 0 < ζ → optExponent ε θ_star - ζ ≤ liminf v atTop by
    by_contra! hlt
    have hmid := hforall ((optExponent ε θ_star - liminf v atTop) / 2) (by linarith)
    linarith
  intro ζ hζ
  obtain ⟨ρ, hρ_pos, hB_sub, hB_vol, hB_div⟩ := exists_radius_box_bernoulliDiv_le hε.le hθ hζ
  let u : ℕ → ℝ := fun T ↦
    optExponent ε θ_star - eps6 ε α θ_star (deltaSchedule T) (ω_seq T) -
      2 * eps5 K ε α θ_star T - ζ - (1 / (T : ℝ)) * Real.log (((2 * ρ) ^ K)⁻¹)
  have hu_tendsto : Tendsto u atTop (𝓝 (optExponent ε θ_star - ζ)) := by
    have heps5 : Tendsto (fun T : ℕ ↦ 2 * eps5 K ε α θ_star T) atTop (𝓝 0) := by
      simpa using (tendsto_eps5_zero hK hε hα hθ).const_mul 2
    have hvol_term : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * Real.log (((2 * ρ) ^ K)⁻¹))
        atTop (𝓝 0) := by
      simpa using tendsto_one_div_atTop_nhds_zero_nat.mul_const (Real.log (((2 * ρ) ^ K)⁻¹))
    have h := (((tendsto_const_nhds (x := optExponent ε θ_star)).sub heps6).sub heps5).sub
      (tendsto_const_nhds (x := ζ)) |>.sub hvol_term
    simpa [u] using h
  have huv : ∀ᶠ T in atTop, u T ≤ v T := by
    filter_upwards [eventually_ge_atTop 1, hge] with T hT ⟨hω5, hω6⟩
    exact runFinalGibbs_real_altSet_le_of_goodEvent5_and_goodEvent6 hK hε hθ hT hω5 hω6
      hρ_pos hB_sub hB_vol hB_div
  calc optExponent ε θ_star - ζ
      = liminf u atTop := hu_tendsto.liminf_eq.symm
    _ ≤ liminf v atTop := liminf_le_liminf huv hu_tendsto.isBoundedUnder_ge hv_cobdd

/-- Pathwise asymptotic lower bound on
$-\frac{1}{T} \log \mathbb{P}_{\theta \sim q_{\mathrm{Final}}}(\mathrm{bestArm}(\theta) \ne
\mathrm{bestArm}(\theta^*))$ along any trajectory sequence eventually in `goodEvent5 ∩ goodEvent6`
with $\varepsilon_{6, T}(\delta_T) \to 0$. -/
theorem pathwise_upperBound {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε α : ℝ} (hε : 0 < ε)
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K)
    (ω_seq : (T : ℕ) → AoPriRun K T)
    (hge : ∀ᶠ T in atTop,
      ω_seq T ∈ goodEvent5 K ε α θ_star T (deltaSchedule T) ∧
        ω_seq T ∈ goodEvent6 K ε α θ_star T (deltaSchedule T))
    (heps6 : Tendsto (fun T : ℕ ↦ eps6 ε α θ_star (deltaSchedule T) (ω_seq T)) atTop (𝓝 0)) :
    optExponent ε θ_star ≤
      liminf (fun T : ℕ ↦
        -(1 / (T : ℝ)) *
          Real.log ((runFinalGibbs ε (ω_seq T)).real {θ | bestArm θ ≠ bestArm θ_star})) atTop := by
  have heq : (fun T : ℕ ↦
      -(1 / (T : ℝ)) *
        Real.log ((runFinalGibbs ε (ω_seq T)).real {θ | bestArm θ ≠ bestArm θ_star})) =
      fun T : ℕ ↦
        -(1 / (T : ℝ)) * Real.log ((runFinalGibbs ε (ω_seq T)).real (altSet θ_star)) := by
    ext T
    rw [runFinalGibbs_def, finalGibbsMeasure_real_bestArm_ne_eq_altSet]
  rw [heq]
  exact pathwise_upperBound_altSet hK hε hα hθ ω_seq hge heps6

/-! ### 4. Main Asymptotic Upper-Bound Theorems -/

/-- Asymptotic upper bound (`altSet` form) on any probability space $(\Omega, P)$ equipped with
measurable horizon projections `proj T : Ω → AoPriRun K T` having marginal law
`aoPriMeasure hK ε α β θ_star T`: for $K \ge 2$, $\varepsilon > 0$, $\alpha \in (0, 1 / 2)$,
$\beta_t \to \infty$, and $\theta^* \in \Theta$ with a unique best arm, almost surely
$\liminf_{T \to \infty} -\frac{1}{T} \log q_{\mathrm{Final}}(\mathrm{Alt}(\theta^*)) \ge
\tau^*(\theta^*)$. -/
theorem upperBound_altSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε α : ℝ} {β : ℕ → ℝ} {θ_star : Fin K → ℝ}
    (proj : (T : ℕ) → Ω → AoPriRun K T)
    (hproj_meas : ∀ T, Measurable (proj T))
    (hproj_map : ∀ T, P.map (proj T) = aoPriMeasure hK ε α β θ_star T)
    (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : Tendsto β atTop atTop)
    (hθ : θ_star ∈ paramSpace K) (huniq : HasUniqueBestArm θ_star) :
    ∀ᵐ ω ∂P,
      optExponent ε θ_star ≤
        liminf (fun T : ℕ ↦
          -(1 / (T : ℝ)) * Real.log ((runFinalGibbs ε (proj T ω)).real (altSet θ_star)))
          atTop := by
  filter_upwards [
    ae_eventually_goodEvent5_and_goodEvent6 P hK proj hproj_meas hproj_map hε hα hθ huniq,
    ae_tendsto_eps6_zero P hK proj hproj_meas hproj_map hε hα hβ hθ] with ω hge heps6
  exact pathwise_upperBound_altSet hK hε hα hθ (fun T ↦ proj T ω) hge heps6

/-- Main asymptotic upper bound on the conditional final-recommendation error probability of
`AO-Pri-BAI` on any probability space $(\Omega, P)$ equipped with measurable horizon projections
`proj T : Ω → AoPriRun K T` having marginal law `aoPriMeasure hK ε α β θ_star T`: for $K \ge 2$,
$\varepsilon > 0$, $\alpha \in (0, 1 / 2)$, $\beta_t \to \infty$, and $\theta^* \in \Theta$ with a
unique best arm, almost surely
$\liminf_{T \to \infty} -\frac{1}{T} \log \mathbb{P}_{\theta \sim q_{\mathrm{Final}}}
(\mathrm{bestArm}(\theta) \ne \mathrm{bestArm}(\theta^*)) \ge \tau^*(\theta^*)$. -/
theorem upperBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε α : ℝ} {β : ℕ → ℝ} {θ_star : Fin K → ℝ}
    (proj : (T : ℕ) → Ω → AoPriRun K T)
    (hproj_meas : ∀ T, Measurable (proj T))
    (hproj_map : ∀ T, P.map (proj T) = aoPriMeasure hK ε α β θ_star T)
    (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : Tendsto β atTop atTop)
    (hθ : θ_star ∈ paramSpace K) (huniq : HasUniqueBestArm θ_star) :
    ∀ᵐ ω ∂P,
      optExponent ε θ_star ≤
        liminf (fun T : ℕ ↦
          -(1 / (T : ℝ)) *
            Real.log ((runFinalGibbs ε (proj T ω)).real {θ | bestArm θ ≠ bestArm θ_star}))
          atTop := by
  filter_upwards [
    ae_eventually_goodEvent5_and_goodEvent6 P hK proj hproj_meas hproj_map hε hα hθ huniq,
    ae_tendsto_eps6_zero P hK proj hproj_meas hproj_map hε hα hβ hθ] with ω hge heps6
  exact pathwise_upperBound hK hε hα hθ (fun T ↦ proj T ω) hge heps6

/-- Asymptotic upper bound (`altSet` form) on the canonical product horizon space
`Measure.infinitePi (fun T : ℕ ↦ aoPriMeasure hK ε α β θ_star T)`: for $K \ge 2$, $\varepsilon > 0$,
$\alpha \in (0, 1 / 2)$, $\beta_t \to \infty$, and $\theta^* \in \Theta$ with a unique best arm,
almost surely $\liminf_{T \to \infty} -\frac{1}{T} \log q_{\mathrm{Final}}(\mathrm{Alt}(\theta^*))
\ge \tau^*(\theta^*)$. -/
theorem ae_infinitePi_upperBound_altSet {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε α : ℝ}
    (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop)
    {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K) (huniq : HasUniqueBestArm θ_star) :
    ∀ᵐ ω ∂Measure.infinitePi (fun T : ℕ ↦ aoPriMeasure hK ε α β θ_star T),
      optExponent ε θ_star ≤
        liminf (fun T : ℕ ↦
          -(1 / (T : ℝ)) * Real.log ((runFinalGibbs ε (ω T)).real (altSet θ_star)))
          atTop :=
  upperBound_altSet
    (Measure.infinitePi (fun T : ℕ ↦ aoPriMeasure hK ε α β θ_star T)) hK
    (fun T ω ↦ ω T) (fun T ↦ measurable_pi_apply T)
    (fun T ↦ Measure.infinitePi_map_eval _ T) hε hα hβ hθ huniq

/-- Main asymptotic upper bound on the canonical product horizon space
`Measure.infinitePi (fun T : ℕ ↦ aoPriMeasure hK ε α β θ_star T)`: for $K \ge 2$, $\varepsilon > 0$,
$\alpha \in (0, 1 / 2)$, $\beta_t \to \infty$, and $\theta^* \in \Theta$ with a unique best arm,
almost surely
$\liminf_{T \to \infty} -\frac{1}{T} \log \mathbb{P}_{\theta \sim q_{\mathrm{Final}}}
(\mathrm{bestArm}(\theta) \ne \mathrm{bestArm}(\theta^*)) \ge \tau^*(\theta^*)$. -/
theorem ae_infinitePi_upperBound {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε α : ℝ}
    (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop)
    {θ_star : Fin K → ℝ} (hθ : θ_star ∈ paramSpace K) (huniq : HasUniqueBestArm θ_star) :
    ∀ᵐ ω ∂Measure.infinitePi (fun T : ℕ ↦ aoPriMeasure hK ε α β θ_star T),
      optExponent ε θ_star ≤
        liminf (fun T : ℕ ↦
          -(1 / (T : ℝ)) *
            Real.log ((runFinalGibbs ε (ω T)).real {θ | bestArm θ ≠ bestArm θ_star}))
          atTop :=
  upperBound
    (Measure.infinitePi (fun T : ℕ ↦ aoPriMeasure hK ε α β θ_star T)) hK
    (fun T ω ↦ ω T) (fun T ↦ measurable_pi_apply T)
    (fun T ↦ Measure.infinitePi_map_eval _ T) hε hα hβ hθ huniq

/-! ### 5. Concrete Intended-Domain Joint Non-Vacuity Benchmark (`K = 2`) -/

/-- Concrete intended-domain $K = 2$ instantiation on $\theta^* = (3 / 4, 1 / 4)$ with exploration
exponent $\alpha = 1 / 4$ and inverse-temperature schedule $\beta_t = t + 1$: for every privacy
budget $\varepsilon > 0$, `aoPriPolicy` simultaneously satisfies pure $\varepsilon$-differential
privacy at every horizon $T$, achieves the almost-sure asymptotic error-exponent lower bound
$\tau^*(\varepsilon, (3 / 4, 1 / 4))$, and has strictly positive optimal exponent
$0 < \tau^*(\varepsilon, (3 / 4, 1 / 4))$. -/
theorem aoPriTwoArmBenchmark_joint_dp_and_upperBound {ε : ℝ} (hε : 0 < ε) :
    let hK2 : 2 ≤ 2 := le_rfl
    let α₀ : ℝ := 1 / 4
    let β₀ : ℕ → ℝ := fun t ↦ (t : ℝ) + 1
    let θ₀ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    (∀ T : ℕ, (aoPriPolicy hK2 ε α₀ β₀ T).IsEpsDP ε) ∧
      0 < optExponent ε θ₀ ∧
      (∀ᵐ ω ∂Measure.infinitePi (fun T : ℕ ↦ aoPriMeasure hK2 ε α₀ β₀ θ₀ T),
        optExponent ε θ₀ ≤
          liminf (fun T : ℕ ↦
            -(1 / (T : ℝ)) *
              Real.log ((runFinalGibbs ε (ω T)).real {θ | bestArm θ ≠ bestArm θ₀}))
            atTop) := by
  have hK2 : 2 ≤ 2 := le_rfl
  have hα₀ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by norm_num
  have hβ₀ : Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hθ₀ : (![3 / 4, 1 / 4] : Fin 2 → ℝ) ∈ paramSpace 2 := by
    rw [mem_paramSpace_iff, Fin.forall_fin_two]
    constructor <;> simp <;> norm_num
  have huniq₀ : HasUniqueBestArm (![3 / 4, 1 / 4] : Fin 2 → ℝ) := by
    rw [hasUniqueBestArm_iff]
    refine ⟨0, fun b hb ↦ ?_⟩
    fin_cases b
    · exact absurd rfl hb
    · simp; norm_num
  exact ⟨fun T ↦ isEpsDP_aoPriPolicy hK2 hε (1 / 4) (fun t ↦ (t : ℝ) + 1) T,
    optExponent_pos hK2 hε hθ₀ huniq₀,
    ae_infinitePi_upperBound hK2 hε hα₀ hβ₀ hθ₀ huniq₀⟩

/-- Parameter-free instantiation of `aoPriTwoArmBenchmark_joint_dp_and_upperBound` at privacy
budget $\varepsilon = 1$. -/
theorem aoPriTwoArmBenchmark_eps_one :
    let hK2 : 2 ≤ 2 := le_rfl
    let θ₀ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    (∀ T : ℕ, (aoPriPolicy hK2 1 (1 / 4) (fun t ↦ (t : ℝ) + 1) T).IsEpsDP 1) ∧
      0 < optExponent 1 θ₀ ∧
      (∀ᵐ ω ∂Measure.infinitePi
          (fun T : ℕ ↦ aoPriMeasure hK2 1 (1 / 4) (fun t ↦ (t : ℝ) + 1) θ₀ T),
        optExponent 1 θ₀ ≤
          liminf (fun T : ℕ ↦
            -(1 / (T : ℝ)) *
              Real.log ((runFinalGibbs 1 (ω T)).real {θ | bestArm θ ≠ bestArm θ₀}))
            atTop) :=
  aoPriTwoArmBenchmark_joint_dp_and_upperBound one_pos

end Papers.arxiv_2610_04600
