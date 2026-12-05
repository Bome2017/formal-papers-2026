module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imon Banerjee, Jiaqi Lei, Sanjay Mehrotra,
   "Nonparametric Multi Change Point Detection for Markov Chains via Adaptive Clustering",
   arXiv:2607.12369 (v1), https://arxiv.org/abs/2607.12369. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12369.ConsistencyCore
public import Papers.arxiv_2607_12369.Counterexamples
public import Papers.arxiv_2607_12369.CounterexamplesConsistency
public import Papers.arxiv_2607_12369.RegenerativeDKW

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.Basic

/-!
# Multi-Change-Point Risk Bounds, BIC Consistency, i.i.d. Specialization, and Non-Vacuity

Assembles the main multi-change-point lemmas and theorems of Banerjee, Lei, and Mehrotra,
*"Nonparametric Multi Change Point Detection for Markov Chains via Adaptive Clustering"*
(`arXiv:2607.12369v1`), under standard Lean axioms:

- `lemma_kld_bound`: Lemma 3, sharp `𝒪_p(segmentRateScale K, K)`
  bound on `maxSegmentDeviation` under `IsMultiChangeRegenerative` and `IsConsistentChangeGrid`.
- `lemma_monotne`, `lemma_monotone3`, `lemma_monotone2`: Lemmas 4–6, deterministic nonpositivity and
  `𝒪_p(L * segmentRateScale K, K)` bounds for within-segment refinement and append monotonicity.
- `lemma_bic_minimalRecovery`, `lemma_bic_exactRecovery`: Lemmas 7–8, BIC minimal and exact
  change-point count recovery.
- `theorem_changePoint_localization`, `theorem_changePoint_consistency`: repaired Theorem 2,
  change-point localization and simultaneous exact-count recovery.
- `isMultiChangeRegenerative_of_iIndepFun`, `corollary_changePoint_consistency_iid`: Corollary
  2, specialization to independent piecewise-stationary observations.
- `nonvacuity_theorem_dkw_regenerative`, `nonvacuity_theorem_changePoint_consistency`:
  unconditional joint-hypothesis non-vacuity witnesses on genuine non-i.i.d. Markov and
  2-change-point continuous-CDF models.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_12369

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Segment Deviation and Risk Monotonicity (Lemmas 3–6) -/

private lemma isOrderInProb_of_le_mul {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Measure Ω}
    [∀ n, IsFiniteMeasure (P n)] {Z : ℕ → Ω → ℝ} {a a' b b' : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (ha : ∀ᶠ n in atTop, a n ≤ c * a' n) (hb : ∀ᶠ n in atTop, 0 ≤ b' n ∧ b' n ≤ b n)
    (hZ : IsOrderInProb P Z a b) :
    IsOrderInProb P Z a' b' := by
  intro ε hε
  obtain ⟨κd, hκd, hev⟩ := hZ ε hε
  refine ⟨c * κd, mul_pos hc hκd, ?_⟩
  filter_upwards [hev, ha, hb] with n hPn han ⟨hb'0, hb'le⟩
  have hsub : {ω | (c * κd) * a' n < |Z n ω|} ⊆ {ω | κd * a n < |Z n ω|} := by
    intro ω hω
    have hmul : κd * a n ≤ κd * (c * a' n) := mul_le_mul_of_nonneg_left han hκd.le
    exact (hmul.trans_eq (by ring)).trans_lt hω
  exact (mul_le_mul hb'le (measureReal_mono hsub) measureReal_nonneg (hb'0.trans hb'le)).trans hPn

/-- **Lemma 3** (`\label{lemma:KLD-bound}`, `preprint.tex:848–858`): under
`IsMultiChangeRegenerative` and `IsConsistentChangeGrid`, the maximum within-segment `L²` empirical
deviation `maxSegmentDeviation` is `𝒪_p(segmentRateScale K, K)`. -/
theorem lemma_kld_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : ℕ → ℕ}
    {τ : ∀ n, Fin (K n) → ℕ} {X : ∀ n, Fin n → Ω → ℝ} {κ : ∀ n, Fin (K n + 1) → Kernel ℝ ℝ}
    {π : ∀ n, Fin (K n + 1) → Measure ℝ} {F : Measure ℝ} {lamMin M : ℝ}
    (hreg : IsMultiChangeRegenerative P K τ X κ π lamMin M)
    (hcons : IsConsistentChangeGrid P K τ X π F) :
    IsOrderInProb (fun _ ↦ P)
      (fun n ω ↦ maxSegmentDeviation (fun i ↦ X n i ω) (τ n) (fun m ↦ cdf (π n m)))
      (segmentRateScale K) (fun n ↦ (K n : ℝ)) := by
  have _ : IsProbabilityMeasure P := hreg.1
  obtain ⟨C₁, C₂, hC₁, hC₂, htail⟩ := subblockTail_of_isMultiChangeRegenerative hreg
  have hop := isOrderInProb_maxSegmentDeviation_of_subblockTail hC₁ hC₂ htail hcons.2.1
  exact isOrderInProb_of_le_mul one_pos (Eventually.of_forall fun n ↦ by rw [one_mul])
    (Eventually.of_forall fun n ↦ ⟨Nat.cast_nonneg _, by linarith⟩) hop

/-- **Lemma 4** (`\label{lemma:monotne}`, `preprint.tex:865–872`): inserting `L ≥ 1` monotone points
`τ' n` inside segment `s n` of `τ n` never increases `clusterVarRisk` deterministically and yields a
risk difference that is `𝒪_p(L * segmentRateScale K, K)`. -/
theorem lemma_monotne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : ℕ → ℕ}
    {τ : ∀ n, Fin (K n) → ℕ} {X : ∀ n, Fin n → Ω → ℝ} {κ : ∀ n, Fin (K n + 1) → Kernel ℝ ℝ}
    {π : ∀ n, Fin (K n + 1) → Measure ℝ} {F : Measure ℝ} {lamMin M : ℝ}
    (hreg : IsMultiChangeRegenerative P K τ X κ π lamMin M)
    (hcons : IsConsistentChangeGrid P K τ X π F)
    {L : ℕ} (hL : 1 ≤ L) (s : ∀ n, Fin (K n + 1)) (τ' : ℕ → Fin L → ℕ)
    (hmono' : ∀ n, Monotone (τ' n))
    (hmem' : ∀ n j, extendEndpoints n (τ n) (s n).castSucc ≤ τ' n j ∧
      τ' n j ≤ extendEndpoints n (τ n) (s n).succ) :
    (∀ n, 1 ≤ minSegmentGap n (τ n) → ∀ ω : Ω,
      clusterVarRisk (fun i ↦ X n i ω) (insertSegmentPoints (τ n) (s n) (τ' n)) -
        clusterVarRisk (fun i ↦ X n i ω) (τ n) ≤ 0) ∧
    IsOrderInProb (fun _ ↦ P)
      (fun n ω ↦ clusterVarRisk (fun i ↦ X n i ω) (insertSegmentPoints (τ n) (s n) (τ' n)) -
        clusterVarRisk (fun i ↦ X n i ω) (τ n))
      (fun n ↦ (L : ℝ) * segmentRateScale K n) (fun n ↦ (K n : ℝ)) := by
  have _ : IsProbabilityMeasure P := hreg.1
  refine ⟨fun n _ ω ↦ ?_, ?_⟩
  · have hab : extendEndpoints n (τ n) (s n).castSucc ≤ extendEndpoints n (τ n) (s n).succ :=
      (hmem' n ⟨0, hL⟩).1.trans (hmem' n ⟨0, hL⟩).2
    exact clusterVarRisk_insertSegmentPoints_sub_nonpos (fun i ↦ X n i ω) (τ n) (s n) hab
      (hmono' n) (hmem' n)
  · obtain ⟨C₁, C₂, hC₁, hC₂, htail⟩ := subblockTail_of_isMultiChangeRegenerative hreg
    have hop := isOrderInProb_insertSegmentPoints_sub_of_subblockTail hC₁ hC₂ htail hcons.2.1 s τ'
      hmono' hmem'
    have ha : ∀ᶠ n in atTop,
        ((L + 1 : ℕ) : ℝ) * segmentRateScale K n ≤ 2 * ((L : ℝ) * segmentRateScale K n) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
      have hscale : 0 ≤ segmentRateScale K n := segmentRateScale_nonneg K hn2
      have hL_le : ((L + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
        exact_mod_cast (by omega : L + 1 ≤ 2 * L)
      nlinarith
    exact isOrderInProb_of_le_mul two_pos ha
      (Eventually.of_forall fun n ↦ ⟨Nat.cast_nonneg _, by linarith⟩) hop

/-- **Lemma 5** (`\label{lemma:monotone3}`, `preprint.tex:875–881`): appending extra candidate
change points never increases clustering-variance risk. -/
theorem lemma_monotone3 {n s p : ℕ} (x : Fin n → ℝ)
    {τ_coarse : Fin s → ℕ} (hmono : Monotone τ_coarse) (hc : ∀ i, τ_coarse i ≤ n)
    {τ_extra : Fin p → ℕ} (he : ∀ j, τ_extra j ≤ n) :
    unorderedClusterVarRisk x (Fin.append τ_coarse τ_extra) ≤ clusterVarRisk x τ_coarse :=
  unorderedClusterVarRisk_append_le_clusterVarRisk x hmono hc he

/-- **Lemma 6** (`\label{lemma:monotone2}`, `preprint.tex:889–905`): subdividing segment `s n` of
`τ n` by `L ≥ 1` monotone interior points `τ' n` never increases `betweenClusterVar`
deterministically and yields a variance difference that is `𝒪_p(L * segmentRateScale K, K)`. -/
theorem lemma_monotone2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : ℕ → ℕ}
    {τ : ∀ n, Fin (K n) → ℕ} {X : ∀ n, Fin n → Ω → ℝ} {κ : ∀ n, Fin (K n + 1) → Kernel ℝ ℝ}
    {π : ∀ n, Fin (K n + 1) → Measure ℝ} {F : Measure ℝ} {lamMin M : ℝ}
    (hreg : IsMultiChangeRegenerative P K τ X κ π lamMin M)
    (hcons : IsConsistentChangeGrid P K τ X π F)
    {L : ℕ} (hL : 1 ≤ L) (s : ∀ n, Fin (K n + 1)) (τ' : ℕ → Fin L → ℕ)
    (hmono' : ∀ n, Monotone (τ' n))
    (hmem' : ∀ n j, extendEndpoints n (τ n) (s n).castSucc ≤ τ' n j ∧
      τ' n j ≤ extendEndpoints n (τ n) (s n).succ) :
    (∀ n, 1 ≤ minSegmentGap n (τ n) → ∀ ω : Ω,
      betweenClusterVar (fun i ↦ X n i ω)
          (extendSegmentEndpoints (extendEndpoints n (τ n) (s n).castSucc)
            (extendEndpoints n (τ n) (s n).succ) (τ' n)) -
        singleSegmentVar (fun i ↦ X n i ω)
          (extendEndpoints n (τ n) (s n).castSucc) (extendEndpoints n (τ n) (s n).succ) ≤ 0) ∧
    IsOrderInProb (fun _ ↦ P)
      (fun n ω ↦
        betweenClusterVar (fun i ↦ X n i ω)
            (extendSegmentEndpoints (extendEndpoints n (τ n) (s n).castSucc)
              (extendEndpoints n (τ n) (s n).succ) (τ' n)) -
          singleSegmentVar (fun i ↦ X n i ω)
            (extendEndpoints n (τ n) (s n).castSucc) (extendEndpoints n (τ n) (s n).succ))
      (fun n ↦ (L : ℝ) * segmentRateScale K n) (fun n ↦ (K n : ℝ)) := by
  have _ : IsProbabilityMeasure P := hreg.1
  refine ⟨fun n _ ω ↦ ?_, ?_⟩
  · have hab : extendEndpoints n (τ n) (s n).castSucc ≤ extendEndpoints n (τ n) (s n).succ :=
      (hmem' n ⟨0, hL⟩).1.trans (hmem' n ⟨0, hL⟩).2
    exact betweenClusterVar_extendSegmentEndpoints_sub_nonpos (fun i ↦ X n i ω) (τ n) (s n) hab
      (hmono' n) (hmem' n)
  · obtain ⟨C₁, C₂, hC₁, hC₂, htail⟩ := subblockTail_of_isMultiChangeRegenerative hreg
    have hop := isOrderInProb_betweenClusterVar_sub_of_subblockTail hC₁ hC₂ htail hcons.2.1 s τ'
      hmono' hmem'
    have ha : ∀ᶠ n in atTop,
        ((L + 1 : ℕ) : ℝ) * segmentRateScale K n ≤ 2 * ((L : ℝ) * segmentRateScale K n) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
      have hscale : 0 ≤ segmentRateScale K n := segmentRateScale_nonneg K hn2
      have hL_le : ((L + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
        exact_mod_cast (by omega : L + 1 ≤ 2 * L)
      nlinarith
    exact isOrderInProb_of_le_mul two_pos ha
      (Eventually.of_forall fun n ↦ ⟨Nat.cast_nonneg _, by linarith⟩) hop

/-! ### 2. Cutoff Bridge for `ConsistencyCore` Theorems -/

private lemma extendEndpoints_congr_idx {n K₁ K₂ : ℕ} (hK : K₁ = K₂)
    (τ₁ : Fin K₁ → ℕ) (τ₂ : Fin K₂ → ℕ)
    (hτ : ∀ j : Fin K₁, τ₁ j = τ₂ ⟨j.1, hK ▸ j.2⟩) (i : Fin (K₁ + 2)) :
    extendEndpoints n τ₁ i = extendEndpoints n τ₂ ⟨i.1, hK ▸ i.2⟩ := by
  subst hK
  have heq : τ₁ = τ₂ := funext hτ
  subst heq
  rfl

private lemma minSegmentGap_congr_idx {n K₁ K₂ : ℕ} (hK : K₁ = K₂)
    (τ₁ : Fin K₁ → ℕ) (τ₂ : Fin K₂ → ℕ)
    (hτ : ∀ j : Fin K₁, τ₁ j = τ₂ ⟨j.1, hK ▸ j.2⟩) :
    minSegmentGap n τ₁ = minSegmentGap n τ₂ := by
  subst hK
  have heq : τ₁ = τ₂ := funext hτ
  subst heq
  rfl

private lemma changePointBall_congr_idx {n K₁ K₂ : ℕ} (hK : K₁ = K₂)
    (x : Fin n → ℝ) (τ₁ : Fin K₁ → ℕ) (τ₂ : Fin K₂ → ℕ)
    (hτ : ∀ j : Fin K₁, τ₁ j = τ₂ ⟨j.1, hK ▸ j.2⟩) (δ : ℝ) :
    (optimalChangePoints x K₁ ∈ changePointBall n τ₁ δ) ↔
      (optimalChangePoints x K₂ ∈ changePointBall n τ₂ δ) := by
  subst hK
  have heq : τ₁ = τ₂ := funext hτ
  subst heq
  rfl

private lemma segmentRateScale_eq_of_eq {K₁ K₂ : ℕ → ℕ} {n : ℕ} (h : K₁ n = K₂ n) :
    segmentRateScale K₁ n = segmentRateScale K₂ n := by
  simp only [segmentRateScale_def, h]

private lemma exists_cutoff_changeModel_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ} {X : ∀ n, Fin n → Ω → ℝ}
    {π : ∀ n, Fin (K n + 1) → Measure ℝ} {F : Measure ℝ} {ηMin : ℝ}
    (hcons : IsConsistentChangeGrid P K τ X π F)
    (hident : IsIdentifiableChangeDist K π F ηMin)
    (N₁ : ℕ) (hπ_ge : ∀ n, N₁ ≤ n → ∀ m : Fin (K n + 1), IsProbabilityMeasure (π n m))
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (htail : ∀ (n : ℕ), 2 ≤ n → τ n ∈ strictChangePointFinset n (K n) →
      ∀ (m : Fin (K n + 1)) (k l : ℕ),
        extendEndpoints n (τ n) m.castSucc ≤ k → k < l → l ≤ extendEndpoints n (τ n) m.succ →
        ∀ {t : ℝ}, 0 < t →
          P.real {ω | t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π n m)) k l} ≤
            C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ))) :
    ∃ (N₀ : ℕ) (K' : ℕ → ℕ) (τ' : ∀ n, Fin (K' n) → ℕ)
      (π' : ∀ n, Fin (K' n + 1) → Measure ℝ) (C₁' C₂' : ℝ)
      (hK' : ∀ n, N₀ ≤ n → K' n = K n),
      0 < C₁' ∧ 0 < C₂' ∧
      (∀ n (h : N₀ ≤ n) (j : Fin (K' n)),
        τ' n j = τ n ⟨j.1, (hK' n h) ▸ j.2⟩) ∧
      (∀ n (m : Fin (K' n + 1)), IsProbabilityMeasure (π' n m)) ∧
      IsConsistentChangeGrid P K' τ' X π' F ∧
      IsIdentifiableChangeDist K' π' F ηMin ∧
      (∀ (n : ℕ), 2 ≤ n → τ' n ∈ strictChangePointFinset n (K' n) →
        ∀ (m : Fin (K' n + 1)) (k l : ℕ),
          extendEndpoints n (τ' n) m.castSucc ≤ k → k < l →
          l ≤ extendEndpoints n (τ' n) m.succ → ∀ {t : ℝ}, 0 < t →
            P.real {ω | t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π' n m)) k l} ≤
              C₁' * Real.exp (-C₂' * t / Real.log (n : ℝ))) := by
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hcons.2.1.eventually (Filter.eventually_ge_atTop 1))
  obtain ⟨N₃, hN₃⟩ := hcons.2.2.2
  let N₀ : ℕ := max N₁ (max N₂ N₃)
  let K' : ℕ → ℕ := fun n ↦ if N₀ ≤ n then K n else 0
  have hK' (n : ℕ) (h : N₀ ≤ n) : K' n = K n := by simp only [K', h, ↓reduceIte]
  have hK'_neg (n : ℕ) (h : ¬ N₀ ≤ n) : K' n = 0 := by simp only [K', h, ↓reduceIte]
  let τ' : ∀ n, Fin (K' n) → ℕ := fun n j ↦
    if h : N₀ ≤ n then τ n ⟨j.1, (hK' n h) ▸ j.2⟩ else ((hK'_neg n h) ▸ j).elim0
  let π' : ∀ n, Fin (K' n + 1) → Measure ℝ := fun n m ↦
    if h : N₀ ≤ n then π n ⟨m.1, congrArg (· + 1) (hK' n h) ▸ m.2⟩ else unitUniformMeasure
  let C₁' : ℝ := max C₁ (Real.exp (C₂ * (N₀ : ℝ) / Real.log 2))
  have hC₁' : 0 < C₁' := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hτ' (n : ℕ) (h : N₀ ≤ n) (j : Fin (K' n)) :
      τ' n j = τ n ⟨j.1, (hK' n h) ▸ j.2⟩ := by
    simp only [τ', h, ↓reduceDIte]
  have hgap_ge (n : ℕ) (h : N₀ ≤ n) : τ n ∈ strictChangePointFinset n (K n) :=
    (mem_strictChangePointFinset_of_one_le_minSegmentGap
      (hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h))).2.2
  have hminGap_eq (n : ℕ) (h : N₀ ≤ n) : minSegmentGap n (τ' n) = minSegmentGap n (τ n) :=
    minSegmentGap_congr_idx (hK' n h) (τ' n) (τ n) (hτ' n h)
  refine ⟨N₀, K', τ', π', C₁', C₂, hK', hC₁', hC₂, fun n h j ↦ hτ' n h j, ?_, ?_, ?_, ?_⟩
  · intro n m
    by_cases h : N₀ ≤ n
    · simp only [π', h, ↓reduceDIte]
      exact hπ_ge n (le_trans (le_max_left _ _) h)
        ⟨m.1, congrArg (· + 1) (hK' n h) ▸ m.2⟩
    · simp only [π', h, ↓reduceDIte]
      infer_instance
  · refine ⟨hcons.1, ?_, hcons.2.2.1, N₀, fun n hn ↦ ?_⟩
    · refine hcons.2.1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      exact (hminGap_eq n hn).symm
    · have hmem := hN₃ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
      have hrange : (Set.range fun m : Fin (K n + 1) ↦ (cdf (π n m) : ℝ → ℝ)) =
          Set.range fun m : Fin (K' n + 1) ↦ (cdf (π' n m) : ℝ → ℝ) := by
        ext f
        simp only [Set.mem_range]
        constructor
        · rintro ⟨m, rfl⟩
          refine ⟨⟨m.1, congrArg (· + 1) (hK' n hn).symm ▸ m.2⟩, ?_⟩
          simp only [π', hn, ↓reduceDIte]
        · rintro ⟨m, rfl⟩
          refine ⟨⟨m.1, congrArg (· + 1) (hK' n hn) ▸ m.2⟩, ?_⟩
          simp only [π', hn, ↓reduceDIte]
      rwa [← hrange]
  · refine ⟨hident.1, hident.2.1, fun n m ↦ ?_, fun n r ↦ ?_, fun n r ↦ ?_⟩
    · by_cases h : N₀ ≤ n
      · simp only [π', h, ↓reduceDIte]
        exact hident.2.2.1 n ⟨m.1, congrArg (· + 1) (hK' n h) ▸ m.2⟩
      · simp only [π', h, ↓reduceDIte]
        have hEq : unitUniformMeasure = intervalUniform 0 1 := by
          rw [unitUniformMeasure_def, intervalUniform_def]; norm_num
        exact ⟨hEq ▸ continuous_cdf_intervalUniform zero_lt_one,
          hEq ▸ intervalUniform_Icc_unit le_rfl zero_lt_one le_rfl⟩
    · by_cases h : N₀ ≤ n
      · simp only [π', h, ↓reduceDIte]
        exact hident.2.2.2.1 n ⟨r.1, (hK' n h) ▸ r.2⟩
      · exfalso
        have hr : r.1 < 0 := (hK'_neg n h) ▸ r.2
        omega
    · by_cases h : N₀ ≤ n
      · simp only [π', h, ↓reduceDIte]
        exact hident.2.2.2.2 n ⟨r.1, (hK' n h) ▸ r.2⟩
      · exfalso
        have hr : r.1 < 0 := (hK'_neg n h) ▸ r.2
        omega
  · intro n hn2 hτ'_mem m k l hk hkl hl t ht
    by_cases h : N₀ ≤ n
    · simp only [π', h, ↓reduceDIte]
      let m' : Fin (K n + 1) := ⟨m.1, congrArg (· + 1) (hK' n h) ▸ m.2⟩
      have hEc := extendEndpoints_congr_idx (n := n) (hK' n h) (τ' n) (τ n) (hτ' n h) m.castSucc
      have hEs := extendEndpoints_congr_idx (n := n) (hK' n h) (τ' n) (τ n) (hτ' n h) m.succ
      have hk' : extendEndpoints n (τ n) m'.castSucc ≤ k := by
        have hm1 : m'.castSucc = ⟨m.castSucc.1, congrArg (· + 2) (hK' n h) ▸ m.castSucc.2⟩ := rfl
        rw [hm1, ← hEc]
        exact hk
      have hl' : l ≤ extendEndpoints n (τ n) m'.succ := by
        have hm2 : m'.succ = ⟨m.succ.1, congrArg (· + 2) (hK' n h) ▸ m.succ.2⟩ := rfl
        rw [hm2, ← hEs]
        exact hl
      have hbnd := htail n hn2 (hgap_ge n h) m' k l hk' hkl hl' ht
      exact hbnd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
    · have hn_lt : n < N₀ := lt_of_not_ge h
      have hτ_le_n : extendEndpoints n (τ' n) m.succ ≤ n :=
        extendEndpoints_le_of_mem_strictChangePointFinset hτ'_mem m.succ
      have hl_le_n : l ≤ n := hl.trans hτ_le_n
      have hdev_le (ω : Ω) :
          segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π' n m)) k l ≤ (N₀ : ℝ) := by
        rw [segmentCdfDeviation_def]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hterm (j : Fin n) :
            (segmentEmpiricalCdf (fun i ↦ X n i ω) k l (X n j ω) - cdf (π' n m) (X n j ω)) ^ 2 ≤
              1 := by
          have h0 := segmentEmpiricalCdf_nonneg (fun i ↦ X n i ω) k l (X n j ω)
          have h1 := segmentEmpiricalCdf_le_one (fun i ↦ X n i ω) (k := k) hl_le_n (X n j ω)
          have h2 := cdf_nonneg (π' n m) (X n j ω)
          have h3 := cdf_le_one (π' n m) (X n j ω)
          nlinarith
        have havg : (n : ℝ)⁻¹ * ∑ j : Fin n,
            (segmentEmpiricalCdf (fun i ↦ X n i ω) k l (X n j ω) -
              cdf (π' n m) (X n j ω)) ^ 2 ≤ 1 := by
          rw [inv_mul_le_iff₀ hn_pos, mul_one]
          exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp)
        have hlk : ((l - k : ℕ) : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : l - k ≤ N₀)
        calc ((l - k : ℕ) : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, _)
            ≤ ((l - k : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg _)
          _ ≤ (N₀ : ℝ) := by linarith
      rcases le_or_gt (N₀ : ℝ) t with ht_ge | ht_lt
      · have hemp : {ω | t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π' n m)) k l} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          exact (hdev_le ω).trans ht_ge
        rw [hemp, measureReal_empty]
        positivity
      · have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hlog_le : Real.log 2 ≤ Real.log (n : ℝ) :=
          Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
        have hfrac : C₂ * t / Real.log (n : ℝ) ≤ C₂ * (N₀ : ℝ) / Real.log 2 :=
          (div_le_div_of_nonneg_left (by positivity) hlog2_pos hlog_le).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_lt.le hC₂.le) hlog2_pos.le)
        have hexp_ge1 : 1 ≤ C₁' * Real.exp (-C₂ * t / Real.log (n : ℝ)) := by
          calc (1 : ℝ) = Real.exp (C₂ * (N₀ : ℝ) / Real.log 2) *
                Real.exp (-(C₂ * (N₀ : ℝ) / Real.log 2)) := by
                  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            _ ≤ C₁' * Real.exp (-C₂ * t / Real.log (n : ℝ)) :=
                mul_le_mul (le_max_right _ _)
                  (Real.exp_le_exp.mpr (by
                    rw [show -C₂ * t / Real.log (n : ℝ) = -(C₂ * t / Real.log (n : ℝ)) by ring]
                    linarith))
                  (Real.exp_nonneg _) hC₁'.le
        exact measureReal_le_one.trans hexp_ge1

private lemma exists_cutoff_changeModel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ} {X : ∀ n, Fin n → Ω → ℝ}
    {κ : ∀ n, Fin (K n + 1) → Kernel ℝ ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ}
    {F : Measure ℝ} {lamMin M ηMin : ℝ}
    (hreg : IsMultiChangeRegenerative P K τ X κ π lamMin M)
    (hcons : IsConsistentChangeGrid P K τ X π F)
    (hident : IsIdentifiableChangeDist K π F ηMin) :
    ∃ (N₀ : ℕ) (K' : ℕ → ℕ) (τ' : ∀ n, Fin (K' n) → ℕ)
      (π' : ∀ n, Fin (K' n + 1) → Measure ℝ) (C₁' C₂' : ℝ)
      (hK' : ∀ n, N₀ ≤ n → K' n = K n),
      0 < C₁' ∧ 0 < C₂' ∧
      (∀ n (h : N₀ ≤ n) (j : Fin (K' n)),
        τ' n j = τ n ⟨j.1, (hK' n h) ▸ j.2⟩) ∧
      (∀ n (m : Fin (K' n + 1)), IsProbabilityMeasure (π' n m)) ∧
      IsConsistentChangeGrid P K' τ' X π' F ∧
      IsIdentifiableChangeDist K' π' F ηMin ∧
      (∀ (n : ℕ), 2 ≤ n → τ' n ∈ strictChangePointFinset n (K' n) →
        ∀ (m : Fin (K' n + 1)) (k l : ℕ),
          extendEndpoints n (τ' n) m.castSucc ≤ k → k < l →
          l ≤ extendEndpoints n (τ' n) m.succ → ∀ {t : ℝ}, 0 < t →
            P.real {ω | t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π' n m)) k l} ≤
              C₁' * Real.exp (-C₂' * t / Real.log (n : ℝ))) := by
  have _ : IsProbabilityMeasure P := hreg.1
  obtain ⟨C₁, C₂, hC₁, hC₂, htail⟩ := subblockTail_of_isMultiChangeRegenerative hreg
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hcons.2.1.eventually (Filter.eventually_ge_atTop 1))
  have hπ_ge : ∀ n, N₁ ≤ n → ∀ m : Fin (K n + 1), IsProbabilityMeasure (π n m) := fun n hn m ↦ by
    have hτ_mem := (mem_strictChangePointFinset_of_one_le_minSegmentGap (hN₁ n hn)).2.2
    obtain ⟨_, hπ_prob, _⟩ := hreg.2.2.2.2 n hτ_mem m
    exact hπ_prob
  exact exists_cutoff_changeModel_of_tail hcons hident N₁ hπ_ge hC₁ hC₂ htail

/-! ### 3. BIC Recovery and Theorem 2 (Lemmas 7–8, Theorem 2) -/

private lemma tendsto_cutoff_scale_div_gap {K K' : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ}
    {τ' : ∀ n, Fin (K' n) → ℕ} {N₀ : ℕ} (hK' : ∀ n, N₀ ≤ n → K' n = K n)
    (hgap' : ∀ n, N₀ ≤ n → minSegmentGap n (τ' n) = minSegmentGap n (τ n))
    (h : Tendsto (fun n ↦ ((K n : ℝ) + 1) * segmentRateScale K n / (minSegmentGap n (τ n) : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((K' n : ℝ) + 1) * segmentRateScale K' n / (minSegmentGap n (τ' n) : ℝ))
      atTop (𝓝 0) :=
  h.congr' <| by
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    rw [hgap' n hn, segmentRateScale_eq_of_eq (hK' n hn), hK' n hn]

private lemma tendsto_cutoff_mul_div_gap {K K' : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ}
    {τ' : ∀ n, Fin (K' n) → ℕ} {N₀ : ℕ} (hK' : ∀ n, N₀ ≤ n → K' n = K n)
    (hgap' : ∀ n, N₀ ≤ n → minSegmentGap n (τ' n) = minSegmentGap n (τ n))
    {f : ℕ → ℝ} (h : Tendsto (fun n ↦ (K n : ℝ) * f n / (minSegmentGap n (τ n) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (K' n : ℝ) * f n / (minSegmentGap n (τ' n) : ℝ)) atTop (𝓝 0) :=
  h.congr' <| by
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    rw [hgap' n hn, hK' n hn]

/-- **Lemma 7** (`\label{lemma:BIC-minimalrecovery}`, `preprint.tex:909–911`): under
`IsMultiChangeRegenerative`, `IsConsistentChangeGrid`, `IsIdentifiableChangeDist`, `K n ≤ Kbar`,
`((K n + 1) * segmentRateScale K n) / β_n → 0`, and `(K n * max (ζ n) 0) / β_n → 0`, the BIC
selector satisfies `P(K̂_n ≥ K_n) → 1`. -/
theorem lemma_bic_minimalRecovery {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ} {X : ∀ n, Fin n → Ω → ℝ}
    {κ : ∀ n, Fin (K n + 1) → Kernel ℝ ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ}
    {F : Measure ℝ} {lamMin M ηMin : ℝ}
    (hreg : IsMultiChangeRegenerative P K τ X κ π lamMin M)
    (hcons : IsConsistentChangeGrid P K τ X π F)
    (hident : IsIdentifiableChangeDist K π F ηMin)
    {Kbar : ℕ} (hK_le : ∀ᶠ n in atTop, K n ≤ Kbar)
    {ζ : ℕ → ℝ}
    (hζ_lower : Tendsto (fun n ↦ ((K n : ℝ) + 1) * segmentRateScale K n /
      (minSegmentGap n (τ n) : ℝ)) atTop (𝓝 0))
    (hζ_upper : Tendsto (fun n ↦ (K n : ℝ) * max (ζ n) 0 /
      (minSegmentGap n (τ n) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real {ω | K n ≤ optimalChangeCount (fun i ↦ X n i ω) (ζ n) Kbar})
      atTop (𝓝 1) := by
  have _ : IsProbabilityMeasure P := hreg.1
  obtain ⟨N₀, K', τ', π', C₁', C₂', hK', hC₁', hC₂', hτ', hπ', hcons', hident', htail'⟩ :=
    exists_cutoff_changeModel hreg hcons hident
  have hgap' (n : ℕ) (hn : N₀ ≤ n) :=
    minSegmentGap_congr_idx (n := n) (hK' n hn) (τ' n) (τ n) fun j ↦ hτ' n hn j
  have hK'_le : ∀ᶠ n in atTop, K' n ≤ Kbar := by
    filter_upwards [hK_le, Filter.eventually_ge_atTop N₀] with n hn hN; rwa [hK' n hN]
  have hres := tendsto_prob_minimalRecovery_of_subblockTail hreg.2.2.1 hπ' hcons' hident'
    hC₁' hC₂' htail' hK'_le (tendsto_cutoff_scale_div_gap hK' hgap' hζ_lower)
    (tendsto_cutoff_mul_div_gap hK' hgap' hζ_upper)
  refine hres.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  simp only [hK' n hn]

/-- **Lemma 8** (`\label{lemma:BIC-exactrecovery}`, `preprint.tex:1107–1109`): adding `0 < ζ_n`
eventually and `((K_n + Kbar + 1) * segmentRateScale K n) / ζ_n → 0` yields exact change-point
count recovery `P(K̂_n = K_n) → 1`. -/
theorem lemma_bic_exactRecovery {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ} {X : ∀ n, Fin n → Ω → ℝ}
    {κ : ∀ n, Fin (K n + 1) → Kernel ℝ ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ}
    {F : Measure ℝ} {lamMin M ηMin : ℝ}
    (hreg : IsMultiChangeRegenerative P K τ X κ π lamMin M)
    (hcons : IsConsistentChangeGrid P K τ X π F)
    (hident : IsIdentifiableChangeDist K π F ηMin)
    {Kbar : ℕ} (hK_le : ∀ᶠ n in atTop, K n ≤ Kbar)
    {ζ : ℕ → ℝ} (hζ_pos : ∀ᶠ n in atTop, 0 < ζ n)
    (hζ_lower : Tendsto (fun n ↦ ((K n : ℝ) + 1) * segmentRateScale K n /
      (minSegmentGap n (τ n) : ℝ)) atTop (𝓝 0))
    (hζ_upper : Tendsto (fun n ↦ (K n : ℝ) * max (ζ n) 0 /
      (minSegmentGap n (τ n) : ℝ)) atTop (𝓝 0))
    (hζ_over : Tendsto (fun n ↦ ((K n : ℝ) + (Kbar : ℝ) + 1) * segmentRateScale K n / ζ n)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real {ω | optimalChangeCount (fun i ↦ X n i ω) (ζ n) Kbar = K n})
      atTop (𝓝 1) := by
  have _ : IsProbabilityMeasure P := hreg.1
  obtain ⟨N₀, K', τ', π', C₁', C₂', hK', hC₁', hC₂', hτ', hπ', hcons', hident', htail'⟩ :=
    exists_cutoff_changeModel hreg hcons hident
  have hgap' (n : ℕ) (hn : N₀ ≤ n) :=
    minSegmentGap_congr_idx (n := n) (hK' n hn) (τ' n) (τ n) fun j ↦ hτ' n hn j
  have hK'_le : ∀ᶠ n in atTop, K' n ≤ Kbar := by
    filter_upwards [hK_le, Filter.eventually_ge_atTop N₀] with n hn hN; rwa [hK' n hN]
  have hζ'_over : Tendsto (fun n ↦ ((K' n : ℝ) + (Kbar : ℝ) + 1) * segmentRateScale K' n / ζ n)
      atTop (𝓝 0) := hζ_over.congr' <| by
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    rw [segmentRateScale_eq_of_eq (hK' n hn), hK' n hn]
  have hres := tendsto_prob_exactRecovery_of_subblockTail hreg.2.2.1 hπ' hcons' hident'
    hC₁' hC₂' htail' hK'_le hζ_pos (tendsto_cutoff_scale_div_gap hK' hgap' hζ_lower)
    (tendsto_cutoff_mul_div_gap hK' hgap' hζ_upper) hζ'_over
  refine hres.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  simp only [hK' n hn]

/-- **Theorem 2 (Localization)** (`\label{thm:marginal}`, `preprint.tex:458–468`, sharp repaired
form): if `0 < δ_n` eventually, `((K_n + 1) * segmentRateScale K n) / δ_n → 0`, and
`δ_n / β_n → 0`, then `P(𝒢_n(K_n) ∈ 𝒞_{K_n}(δ_n)) → 1`. -/
theorem theorem_changePoint_localization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ} {X : ∀ n, Fin n → Ω → ℝ}
    {κ : ∀ n, Fin (K n + 1) → Kernel ℝ ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ}
    {F : Measure ℝ} {lamMin M ηMin : ℝ}
    (hreg : IsMultiChangeRegenerative P K τ X κ π lamMin M)
    (hcons : IsConsistentChangeGrid P K τ X π F)
    (hident : IsIdentifiableChangeDist K π F ηMin)
    {δ : ℕ → ℝ} (hδ_pos : ∀ᶠ n in atTop, 0 < δ n)
    (hδ_lower : Tendsto (fun n ↦ ((K n : ℝ) + 1) * segmentRateScale K n / δ n) atTop (𝓝 0))
    (hδ_upper : Tendsto (fun n ↦ δ n / (minSegmentGap n (τ n) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real {ω | optimalChangePoints (fun i ↦ X n i ω) (K n) ∈
        changePointBall n (τ n) (δ n)})
      atTop (𝓝 1) := by
  have _ : IsProbabilityMeasure P := hreg.1
  obtain ⟨N₀, K', τ', π', C₁', C₂', hK', hC₁', hC₂', hτ', hπ', hcons', hident', htail'⟩ :=
    exists_cutoff_changeModel hreg hcons hident
  have hδ'_lower : Tendsto (fun n ↦ ((K' n : ℝ) + 1) * segmentRateScale K' n / δ n)
      atTop (𝓝 0) := hδ_lower.congr' <| by
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    rw [segmentRateScale_eq_of_eq (hK' n hn), hK' n hn]
  have hδ'_upper : Tendsto (fun n ↦ δ n / (minSegmentGap n (τ' n) : ℝ)) atTop (𝓝 0) :=
    hδ_upper.congr' <| by
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      rw [minSegmentGap_congr_idx (hK' n hn) (τ' n) (τ n) fun j ↦ hτ' n hn j]
  have hres := tendsto_prob_localization_of_subblockTail hreg.2.2.1 hπ' hcons' hident'
    hC₁' hC₂' htail' hδ_pos hδ'_lower hδ'_upper
  refine hres.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  congr 1; ext ω
  exact changePointBall_congr_idx (hK' n hn) (fun i ↦ X n i ω) (τ' n) (τ n) (hτ' n hn) (δ n)

/-- **Theorem 2 (Combined Localization and Exact Recovery)** (`\label{thm:marginal}`,
`preprint.tex:458–468`, sharp repaired form): under `IsMultiChangeRegenerative`,
`IsConsistentChangeGrid`, `IsIdentifiableChangeDist`, localization scale `δ_n`, upper bound
`K_n ≤ Kbar`, and BIC penalty `ζ_n`, both change-point localization `P(𝒢_n(K_n) ∈ 𝒞_{K_n}(δ_n)) → 1`
and exact count recovery `P(K̂_n = K_n) → 1` hold. -/
theorem theorem_changePoint_consistency {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ} {X : ∀ n, Fin n → Ω → ℝ}
    {κ : ∀ n, Fin (K n + 1) → Kernel ℝ ℝ} {π : ∀ n, Fin (K n + 1) → Measure ℝ}
    {F : Measure ℝ} {lamMin M ηMin : ℝ}
    (hreg : IsMultiChangeRegenerative P K τ X κ π lamMin M)
    (hcons : IsConsistentChangeGrid P K τ X π F)
    (hident : IsIdentifiableChangeDist K π F ηMin)
    {δ : ℕ → ℝ} (hδ_pos : ∀ᶠ n in atTop, 0 < δ n)
    (hδ_lower : Tendsto (fun n ↦ ((K n : ℝ) + 1) * segmentRateScale K n / δ n) atTop (𝓝 0))
    (hδ_upper : Tendsto (fun n ↦ δ n / (minSegmentGap n (τ n) : ℝ)) atTop (𝓝 0))
    {Kbar : ℕ} (hK_le : ∀ᶠ n in atTop, K n ≤ Kbar)
    {ζ : ℕ → ℝ} (hζ_pos : ∀ᶠ n in atTop, 0 < ζ n)
    (hζ_upper : Tendsto (fun n ↦ (K n : ℝ) * ζ n / (minSegmentGap n (τ n) : ℝ)) atTop (𝓝 0))
    (hζ_over : Tendsto (fun n ↦ ((K n : ℝ) + (Kbar : ℝ) + 1) * segmentRateScale K n / ζ n)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real {ω | optimalChangePoints (fun i ↦ X n i ω) (K n) ∈
        changePointBall n (τ n) (δ n)}) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ P.real {ω | optimalChangeCount (fun i ↦ X n i ω) (ζ n) Kbar = K n})
      atTop (𝓝 1) := by
  have hβ_lower : Tendsto (fun n ↦ ((K n : ℝ) + 1) * segmentRateScale K n /
      (minSegmentGap n (τ n) : ℝ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ (((K n : ℝ) + 1) * segmentRateScale K n / δ n) *
        (δ n / (minSegmentGap n (τ n) : ℝ))) atTop (𝓝 (0 * 0)) := hδ_lower.mul hδ_upper
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hδ_pos] with n hδn
    field_simp [hδn.ne']
  have hζ_max : Tendsto (fun n ↦ (K n : ℝ) * max (ζ n) 0 /
      (minSegmentGap n (τ n) : ℝ)) atTop (𝓝 0) := by
    refine hζ_upper.congr' ?_
    filter_upwards [hζ_pos] with n hζn
    rw [max_eq_left hζn.le]
  exact ⟨theorem_changePoint_localization hreg hcons hident hδ_pos hδ_lower hδ_upper,
    lemma_bic_exactRecovery hreg hcons hident hK_le hζ_pos hβ_lower hζ_max hζ_over⟩

/-! ### 4. Specialization to Independent Piecewise-Stationary Observations (Corollary 2) -/

private lemma infinitePi_map_fin_eq_pi {k : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun (y : ℕ → ℝ) (j : Fin k) ↦ y j.1) =
      Measure.pi (fun _ : Fin k ↦ μ) := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hmeas : Measurable (fun (y : ℕ → ℝ) (j : Fin k) ↦ y j.1) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply j.1
  have hpre : (fun (y : ℕ → ℝ) (j : Fin k) ↦ y j.1) ⁻¹' Set.univ.pi s =
      ((Finset.range k : Finset ℕ) : Set ℕ).pi
        (fun i ↦ if hi : i < k then s ⟨i, hi⟩ else Set.univ) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe,
      Finset.mem_range]
    exact ⟨fun h i hi ↦ by simp only [hi, ↓reduceDIte]; exact h ⟨i, hi⟩,
      fun h j ↦ by have hj := h j.1 j.2; simp only [j.2, ↓reduceDIte] at hj; exact hj⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs), hpre, Measure.infinitePi_pi _
    (fun i hi ↦ by
      simp only [Finset.mem_range] at hi; simp only [hi, ↓reduceDIte]; exact hs ⟨i, hi⟩)]
  calc ∏ i ∈ Finset.range k, μ (if hi : i < k then s ⟨i, hi⟩ else Set.univ)
      = ∏ i ∈ Finset.range k, if hi : i < k then μ (s ⟨i, hi⟩) else 1 :=
        Finset.prod_congr rfl fun i hi ↦ by
          simp only [Finset.mem_range] at hi; simp only [hi, ↓reduceDIte]
    _ = ∏ j : Fin k, μ (s j) := by
        rw [← Fin.prod_univ_eq_prod_range]
        exact Finset.prod_congr rfl fun j _ ↦ by simp only [j.2, ↓reduceDIte]

private lemma lt_of_mem_strictChangePointFinset_of_pos {n K : ℕ} {τ : Fin K → ℕ}
    (hτ : τ ∈ strictChangePointFinset n K) (hn : 0 < n) : K < n := by
  cases K with
  | zero => exact hn
  | succ k' =>
    have h := mem_strictChangePointFinset_iff.mp hτ
    have hge (i : Fin (k' + 1)) : i.1 + 1 ≤ τ i := by
      induction i using Fin.induction with
      | zero => exact (h.2 0).1
      | succ j ih =>
        have hlt : τ j.castSucc < τ j.succ := h.1 (Fin.castSucc_lt_succ)
        simp only [Fin.val_castSucc] at ih
        change j.1 + 1 + 1 ≤ τ j.succ
        omega
    have hlast := hge (Fin.last k')
    have hlt := (h.2 (Fin.last k')).2
    dsimp at hlast
    omega

private lemma extendEndpoints_lt_succ_of_mem {n K : ℕ} {τ : Fin K → ℕ}
    (hτ : τ ∈ strictChangePointFinset n K) (hn : 0 < n) (m : Fin (K + 1)) :
    extendEndpoints n τ m.castSucc < extendEndpoints n τ m.succ := by
  have hτ' := mem_strictChangePointFinset_iff.mp hτ
  have hval (i : Fin (K + 2)) :
      extendEndpoints n τ i =
        if h0 : i.1 = 0 then 0
        else if hlt : i.1 - 1 < K then τ ⟨i.1 - 1, hlt⟩
        else n := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun r ↦ ?_) j
      · have hlast : (Fin.last K).succ = Fin.last (K + 1) := by ext; simp
        rw [hlast, extendEndpoints_last]
        have h1 : (Fin.last (K + 1)).1 ≠ 0 := by simp
        have h2 : ¬ ((Fin.last (K + 1)).1 - 1 < K) := by simp
        simp only [h1, h2, ↓reduceDIte]
      · rw [extendEndpoints_castSucc_succ]
        have h1 : r.castSucc.succ.1 ≠ 0 := by simp
        have h2 : r.castSucc.succ.1 - 1 < K := by simp
        simp only [h1, h2, ↓reduceDIte]
        congr 1
  rw [hval m.castSucc, hval m.succ]
  have hm_succ_ne : m.succ.1 ≠ 0 := by simp
  simp only [hm_succ_ne, ↓reduceDIte]
  by_cases hm0 : m.castSucc.1 = 0
  · simp only [hm0, ↓reduceDIte]
    by_cases hK : m.succ.1 - 1 < K
    · simp only [hK, ↓reduceDIte]
      exact (hτ'.2 ⟨m.succ.1 - 1, hK⟩).1
    · simp only [hK, ↓reduceDIte]
      exact hn
  · have hm_lt : m.castSucc.1 - 1 < K := by
      have := m.2; simp only [Fin.val_castSucc] at hm0 ⊢; omega
    simp only [hm0, hm_lt, ↓reduceDIte]
    by_cases hK : m.succ.1 - 1 < K
    · simp only [hK, ↓reduceDIte]
      refine hτ'.1 ?_
      change m.castSucc.1 - 1 < m.succ.1 - 1
      simp only [Fin.val_castSucc, Fin.val_succ] at hm0 ⊢
      omega
    · simp only [hK, ↓reduceDIte]
      exact (hτ'.2 ⟨m.castSucc.1 - 1, hm_lt⟩).2

private lemma subblockSample_map_eq_infinitePi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n K : ℕ} {τ : Fin K → ℕ} {X : Fin n → Ω → ℝ}
    {π : Fin (K + 1) → Measure ℝ}
    (hX : ∀ i : Fin n, Measurable (X i)) (hτ : τ ∈ strictChangePointFinset n K)
    (h_indep : K < n → iIndepFun X P)
    (h_law : ∀ (m : Fin (K + 1)) (i : Fin n),
      extendEndpoints n τ m.castSucc ≤ i.1 → i.1 < extendEndpoints n τ m.succ → P.map (X i) = π m)
    (m : Fin (K + 1)) (k l : ℕ)
    (hk : extendEndpoints n τ m.castSucc ≤ k) (hkl : k < l)
    (hl : l ≤ extendEndpoints n τ m.succ) :
    let hl_n : l ≤ n := hl.trans (extendEndpoints_le_of_mem_strictChangePointFinset hτ m.succ)
    IsProbabilityMeasure (π m) ∧
      P.map (fun ω ↦ subblockSample (fun i ↦ X i ω) k l hl_n) =
        (Measure.infinitePi fun _ : ℕ ↦ π m).map (fun (y : ℕ → ℝ) (j : Fin (l - k)) ↦ y j.1) := by
  have hb_n : extendEndpoints n τ m.succ ≤ n :=
    extendEndpoints_le_of_mem_strictChangePointFinset hτ m.succ
  have hl_n : l ≤ n := hl.trans hb_n
  have hn_pos : 0 < n := by omega
  have hKn : K < n := lt_of_mem_strictChangePointFinset_of_pos hτ hn_pos
  have hk_n : k < n := by omega
  have hπ_eq : P.map (X ⟨k, hk_n⟩) = π m := h_law m ⟨k, hk_n⟩ hk (by dsimp only; omega)
  have _ : IsProbabilityMeasure (π m) := by
    rw [← hπ_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hX ⟨k, hk_n⟩).aemeasurable).mpr inferInstance
  refine ⟨inferInstance, ?_⟩
  let g : Fin (l - k) → Fin n := fun j ↦ ⟨k + j.1, by omega⟩
  have hg_inj : Function.Injective g := fun j₁ j₂ h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp [g] at this; omega)
  have h_sub_indep : iIndepFun (fun j : Fin (l - k) ↦ X (g j)) P := (h_indep hKn).precomp hg_inj
  have hmap := h_sub_indep.map_fun_eq_pi_map (fun j ↦ (hX (g j)).aemeasurable)
  have hfun_eq : (fun ω (j : Fin (l - k)) ↦ X (g j) ω) =
      fun ω ↦ subblockSample (fun i ↦ X i ω) k l hl_n := rfl
  have hpi_eq : (fun j : Fin (l - k) ↦ P.map (X (g j))) = fun _ ↦ π m := by
    funext j
    exact h_law m (g j) (by dsimp [g]; omega) (by dsimp [g]; omega)
  rw [hfun_eq, hpi_eq] at hmap
  rw [hmap, infinitePi_map_fin_eq_pi (π m)]

private lemma const_kernel_exp_moment_unit (π : Measure ℝ) [IsProbabilityMeasure π] :
    ∃ (hmin : IsSmallSetDoeblinMinorized (Kernel.const ℝ π) Set.univ 1 π),
      (Kernel.const ℝ π).Invariant π ∧
      IsRegenerativeExpMoment (Kernel.const ℝ π) MeasurableSet.univ 1 le_rfl π hmin 1 ∧
      ∫ ω, Real.exp (1 * regenCycleReal ω)
        ∂splitAtomLaw (Kernel.const ℝ π) MeasurableSet.univ 1 le_rfl π hmin ≤ Real.exp 1 := by
  have hmin : IsSmallSetDoeblinMinorized (Kernel.const ℝ π) Set.univ 1 π :=
    isSmallSetDoeblinMinorized_iff.mpr ⟨zero_le_one, inferInstance, fun _ _ _ _ ↦ by simp⟩
  have hacc : IsAccessibleSmallSetMinorized (Kernel.const ℝ π) 1 Set.univ 1 π :=
    isAccessibleSmallSetMinorized_iff.mpr ⟨zero_lt_one, zero_lt_one, MeasurableSet.univ,
      by simpa only [pow_one] using hmin, fun _ ↦ ⟨1, by simp⟩⟩
  have _ := isMarkovKernel_nummelinSplitKernel (Kernel.const ℝ π) MeasurableSet.univ hmin le_rfl
  have _ := isProbabilityMeasure_nummelinLiftMeasure π MeasurableSet.univ zero_le_one le_rfl
  let Patom := splitAtomLaw (Kernel.const ℝ π) MeasurableSet.univ 1 le_rfl π hmin
  have _ : IsProbabilityMeasure Patom := by
    change IsProbabilityMeasure (markovChainLaw _ _); infer_instance
  have hatom : Patom {ω | (ω 0).2 = true} = 1 := by
    rw [show {ω : ℕ → ℝ × Bool | (ω 0).2 = true} =
          (fun ω : ℕ → ℝ × Bool ↦ ω 0) ⁻¹' (Set.univ ×ˢ ({true} : Set Bool)) by ext ω; simp,
      show Patom = markovChainLaw (nummelinLiftMeasure π MeasurableSet.univ 1) _ from rfl,
      ← Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ ↦ ℝ × Bool) 0)
        (MeasurableSet.univ.prod (measurableSet_singleton true)),
      markovChainLaw_map_eval_zero, nummelinLiftMeasure_atom, ENNReal.ofReal_one, measure_univ,
      mul_one]
  have hhit0 (ω : ℕ → ℝ × Bool) (hω : (ω 0).2 = true) : splitRegenTime ω = 1 := by
    have hh : hittingAfter (fun m (w : ℕ → ℝ × Bool) ↦ (w m).2) {true} 0 ω = 0 :=
      le_antisymm (hittingAfter_le_iff.mpr ⟨0, ⟨le_rfl, le_rfl⟩, hω⟩) bot_le
    rw [splitRegenTime_def, hh, zero_add]
  have hae : (fun ω ↦ Real.exp (1 * regenCycleReal ω)) =ᵐ[Patom] fun _ ↦ Real.exp 1 :=
    (ae_iff.mpr ((prob_compl_eq_zero_iff (((measurableSet_singleton true).preimage
      measurable_snd).preimage (measurable_pi_apply 0))).mpr hatom)).mono fun ω hω ↦ by
      dsimp only
      rw [regenCycleReal_def, hhit0 ω hω]
      change Real.exp (1 * (ENat.toENNReal (1 : ℕ∞)).toReal) = Real.exp 1
      simp
  have hint : ∫ ω, Real.exp (1 * regenCycleReal ω) ∂Patom = Real.exp 1 := by
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  refine ⟨hmin, by ext B hB; rw [Measure.bind_apply hB (Kernel.const ℝ π).aemeasurable]; simp,
    ⟨hacc, zero_lt_one, le_antisymm prob_le_one (hatom.symm.trans_le (measure_mono fun ω hω ↦ by
      rw [Set.mem_ofPred_eq, hhit0 ω hω]; exact WithTop.one_ne_top)),
      (integrable_const _).congr hae.symm,
      by rw [regenKappaLambda_def, div_one, hint]; linarith [Real.add_one_le_exp 1]⟩, hint.le⟩

/-- Independent piecewise-stationary observations satisfy `IsMultiChangeRegenerative` with constant
kernels `Kernel.const ℝ (π n m)` and universal regeneration parameters `(1, exp 1)`. -/
theorem isMultiChangeRegenerative_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ} {X : ∀ n, Fin n → Ω → ℝ}
    {π : ∀ n, Fin (K n + 1) → Measure ℝ}
    (hX_meas : ∀ n (i : Fin n), Measurable (X n i))
    (hτ_mem : ∀ n, K n < n → τ n ∈ strictChangePointFinset n (K n))
    (h_indep : ∀ n, K n < n → iIndepFun (X n) P)
    (h_law : ∀ n, τ n ∈ strictChangePointFinset n (K n) → ∀ (m : Fin (K n + 1)) (i : Fin n),
      extendEndpoints n (τ n) m.castSucc ≤ i.1 → i.1 < extendEndpoints n (τ n) m.succ →
        P.map (X n i) = π n m)
    (hπ_prob : ∀ n, τ n ∈ strictChangePointFinset n (K n) → ∀ m : Fin (K n + 1),
      IsProbabilityMeasure (π n m)) :
    IsMultiChangeRegenerative P K τ X (fun n m ↦ Kernel.const ℝ (π n m)) π 1 (Real.exp 1) := by
  refine ⟨inferInstance, zero_lt_one, hX_meas, hτ_mem, fun n hτ m ↦ ?_⟩
  let a := extendEndpoints n (τ n) m.castSucc
  let b := extendEndpoints n (τ n) m.succ
  have hb : b ≤ n := extendEndpoints_le_of_mem_strictChangePointFinset hτ m.succ
  have _ : IsProbabilityMeasure (π n m) := hπ_prob n hτ m
  obtain ⟨hmin, hinv, hreg_m, hM⟩ := const_kernel_exp_moment_unit (π n m)
  refine ⟨inferInstance, inferInstance, Set.univ, MeasurableSet.univ, 1, le_rfl, π n m, hmin, 1,
    ?_, hinv, hreg_m, le_rfl, hM⟩
  rw [markovChainLaw_const_eq_infinitePi (π n m)]
  by_cases hab : a < b
  · exact (subblockSample_map_eq_infinitePi (hX_meas n) hτ (h_indep n) (h_law n hτ) m a b le_rfl
      hab le_rfl).2
  · have hba0 : b - a = 0 := by omega
    have _ : Subsingleton (Fin (b - a) → ℝ) := by
      refine ⟨fun f g ↦ funext fun j ↦ False.elim (by have := j.2; omega)⟩
    have hmeas1 : Measurable (fun ω ↦ subblockSample (fun i ↦ X n i ω) a b hb) :=
      Measurable.of_eval fun j ↦ False.elim (by have := j.2; omega)
    have hmeas2 : Measurable (fun (y : ℕ → ℝ) (j : Fin (b - a)) ↦ y j.1) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply j.1
    have _ := (Measure.isProbabilityMeasure_map_iff (μ := P) hmeas1.aemeasurable).mpr inferInstance
    have _ := (Measure.isProbabilityMeasure_map_iff
      (μ := Measure.infinitePi fun _ : ℕ ↦ π n m) hmeas2.aemeasurable).mpr inferInstance
    ext s _
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
      rw [hs, measure_univ, measure_univ]

/-- **Corollary 2** (`\label{corollary:iid}`, `preprint.tex:476–486`, sharp repaired form):
specialization of Theorem 2 to independent piecewise-stationary observations. -/
theorem corollary_changePoint_consistency_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ → ℕ} {τ : ∀ n, Fin (K n) → ℕ} {X : ∀ n, Fin n → Ω → ℝ}
    {π : ∀ n, Fin (K n + 1) → Measure ℝ} {F : Measure ℝ} {ηMin : ℝ}
    (hX_meas : ∀ n (i : Fin n), Measurable (X n i))
    (hτ_mem : ∀ n, K n < n → τ n ∈ strictChangePointFinset n (K n))
    (h_indep : ∀ n, K n < n → iIndepFun (X n) P)
    (h_law : ∀ n, τ n ∈ strictChangePointFinset n (K n) → ∀ (m : Fin (K n + 1)) (i : Fin n),
      extendEndpoints n (τ n) m.castSucc ≤ i.1 → i.1 < extendEndpoints n (τ n) m.succ →
        P.map (X n i) = π n m)
    (hcons : IsConsistentChangeGrid P K τ X π F)
    (hident : IsIdentifiableChangeDist K π F ηMin)
    {δ : ℕ → ℝ} (hδ_pos : ∀ᶠ n in atTop, 0 < δ n)
    (hδ_lower : Tendsto (fun n ↦ ((K n : ℝ) + 1) * segmentRateScale K n / δ n) atTop (𝓝 0))
    (hδ_upper : Tendsto (fun n ↦ δ n / (minSegmentGap n (τ n) : ℝ)) atTop (𝓝 0))
    {Kbar : ℕ} (hK_le : ∀ᶠ n in atTop, K n ≤ Kbar)
    {ζ : ℕ → ℝ} (hζ_pos : ∀ᶠ n in atTop, 0 < ζ n)
    (hζ_upper : Tendsto (fun n ↦ (K n : ℝ) * ζ n / (minSegmentGap n (τ n) : ℝ)) atTop (𝓝 0))
    (hζ_over : Tendsto (fun n ↦ ((K n : ℝ) + (Kbar : ℝ) + 1) * segmentRateScale K n / ζ n)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real {ω | optimalChangePoints (fun i ↦ X n i ω) (K n) ∈
        changePointBall n (τ n) (δ n)}) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ P.real {ω | optimalChangeCount (fun i ↦ X n i ω) (ζ n) Kbar = K n})
      atTop (𝓝 1) := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hcons.2.1.eventually (Filter.eventually_ge_atTop 1))
  have hπ_ge : ∀ n, N₁ ≤ n → ∀ m : Fin (K n + 1), IsProbabilityMeasure (π n m) := fun n hn m ↦ by
    obtain ⟨hKn, hExt, hτ⟩ := mem_strictChangePointFinset_of_one_le_minSegmentGap (hN₁ n hn)
    have hlt : extendEndpoints n (τ n) m.castSucc < extendEndpoints n (τ n) m.succ :=
      hExt (Fin.castSucc_lt_succ)
    have hb : extendEndpoints n (τ n) m.succ ≤ n :=
      extendEndpoints_le_of_mem_strictChangePointFinset hτ m.succ
    let i : Fin n := ⟨extendEndpoints n (τ n) m.castSucc, by omega⟩
    rw [← h_law n hτ m i le_rfl (by dsimp [i]; exact hlt)]
    exact (Measure.isProbabilityMeasure_map_iff (hX_meas n i).aemeasurable).mpr inferInstance
  let π_fix : ∀ n, Fin (K n + 1) → Measure ℝ := fun n m ↦
    if 0 < n then π n m else unitUniformMeasure
  have h_law_fix : ∀ n (hτ : τ n ∈ strictChangePointFinset n (K n)) (m : Fin (K n + 1)) (i : Fin n),
      extendEndpoints n (τ n) m.castSucc ≤ i.1 → i.1 < extendEndpoints n (τ n) m.succ →
        P.map (X n i) = π_fix n m := fun n hτ m i h1 h2 ↦ by
    have hn : 0 < n := Nat.zero_lt_of_lt i.2
    simpa [π_fix, hn] using h_law n hτ m i h1 h2
  have hπ_prob_fix : ∀ n, τ n ∈ strictChangePointFinset n (K n) → ∀ m : Fin (K n + 1),
      IsProbabilityMeasure (π_fix n m) := fun n hτ m ↦ by
    by_cases hn : 0 < n
    · simp only [π_fix, hn, ↓reduceIte]
      have hlt := extendEndpoints_lt_succ_of_mem hτ hn m
      have hb : extendEndpoints n (τ n) m.succ ≤ n :=
        extendEndpoints_le_of_mem_strictChangePointFinset hτ m.succ
      let i : Fin n := ⟨extendEndpoints n (τ n) m.castSucc, by omega⟩
      rw [← h_law n hτ m i le_rfl (by dsimp [i]; exact hlt)]
      exact (Measure.isProbabilityMeasure_map_iff (hX_meas n i).aemeasurable).mpr inferInstance
    · simp only [π_fix, hn, ↓reduceIte]
      infer_instance
  have hreg_fix :=
    isMultiChangeRegenerative_of_iIndepFun hX_meas hτ_mem h_indep h_law_fix hπ_prob_fix
  obtain ⟨C₁, C₂, hC₁, hC₂, htail_fix⟩ := subblockTail_of_isMultiChangeRegenerative hreg_fix
  have htail : ∀ (n : ℕ), 2 ≤ n → τ n ∈ strictChangePointFinset n (K n) →
      ∀ (m : Fin (K n + 1)) (k l : ℕ),
        extendEndpoints n (τ n) m.castSucc ≤ k → k < l → l ≤ extendEndpoints n (τ n) m.succ →
        ∀ {t : ℝ}, 0 < t →
          P.real {ω | t < segmentCdfDeviation (fun i ↦ X n i ω) (cdf (π n m)) k l} ≤
            C₁ * Real.exp (-C₂ * t / Real.log (n : ℝ)) := by
    intro n hn2 hτ m k l hk hkl hl t ht
    have hn_pos : 0 < n := by omega
    simpa [π_fix, hn_pos] using htail_fix n hn2 hτ m k l hk hkl hl ht
  obtain ⟨N₀, K', τ', π', C₁', C₂', hK', hC₁', hC₂', hτ', hπ', hcons', hident', htail'⟩ :=
    exists_cutoff_changeModel_of_tail hcons hident N₁ hπ_ge hC₁ hC₂ htail
  have hgap' (n : ℕ) (hn : N₀ ≤ n) : minSegmentGap n (τ' n) = minSegmentGap n (τ n) :=
    minSegmentGap_congr_idx (hK' n hn) (τ' n) (τ n) fun j ↦ hτ' n hn j
  have hδ'_lower : Tendsto (fun n ↦ ((K' n : ℝ) + 1) * segmentRateScale K' n / δ n)
      atTop (𝓝 0) := by
    refine hδ_lower.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    rw [segmentRateScale_eq_of_eq (hK' n hn), hK' n hn]
  have hδ'_upper : Tendsto (fun n ↦ δ n / (minSegmentGap n (τ' n) : ℝ)) atTop (𝓝 0) := by
    refine hδ_upper.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    rw [hgap' n hn]
  have hβ'_lower : Tendsto (fun n ↦ ((K' n : ℝ) + 1) * segmentRateScale K' n /
      (minSegmentGap n (τ' n) : ℝ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ (((K' n : ℝ) + 1) * segmentRateScale K' n / δ n) *
        (δ n / (minSegmentGap n (τ' n) : ℝ))) atTop (𝓝 (0 * 0)) := hδ'_lower.mul hδ'_upper
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hδ_pos] with n hδn
    field_simp [hδn.ne']
  have hK'_le : ∀ᶠ n in atTop, K' n ≤ Kbar := by
    filter_upwards [hK_le, Filter.eventually_ge_atTop N₀] with n hn hN
    rwa [hK' n hN]
  have hζ'_upper : Tendsto (fun n ↦ (K' n : ℝ) * max (ζ n) 0 /
      (minSegmentGap n (τ' n) : ℝ)) atTop (𝓝 0) := by
    refine hζ_upper.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N₀, hζ_pos] with n hn hζn
    rw [hgap' n hn, hK' n hn, max_eq_left hζn.le]
  have hζ'_over : Tendsto (fun n ↦ ((K' n : ℝ) + (Kbar : ℝ) + 1) * segmentRateScale K' n / ζ n)
      atTop (𝓝 0) := by
    refine hζ_over.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    rw [segmentRateScale_eq_of_eq (hK' n hn), hK' n hn]
  have hloc := tendsto_prob_localization_of_subblockTail hX_meas hπ' hcons' hident'
    hC₁' hC₂' htail' hδ_pos hδ'_lower hδ'_upper
  have hexact := tendsto_prob_exactRecovery_of_subblockTail hX_meas hπ' hcons' hident'
    hC₁' hC₂' htail' hK'_le hζ_pos hβ'_lower hζ'_upper hζ'_over
  refine ⟨hloc.congr' ?_, hexact.congr' ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    congr 1; ext ω
    exact changePointBall_congr_idx (hK' n hn) (fun i ↦ X n i ω) (τ' n) (τ n) (hτ' n hn) (δ n)
  · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    simp only [hK' n hn]

/-! ### 5. Unconditional Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Unconditional non-degenerate non-vacuity witness for `theorem_dkw_regenerative`: the
stationary lazy-redraw Markov kernel `κ = resetMixtureKernel (1 / 1000000) unitUniformMeasure`
(nonzero Dobrushin contraction coefficient `1 - 1 / 1000000 > 0`, hence genuinely non-i.i.d.)
satisfies all hypotheses of `theorem_dkw_regenerative`, and instantiates its conclusion. -/
theorem nonvacuity_theorem_dkw_regenerative :
    let ε : ℝ := 1 / 1000000
    let κ : Kernel ℝ ℝ := resetMixtureKernel ε unitUniformMeasure
    have _ : IsMarkovKernel κ :=
      isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) unitUniformMeasure
    let hmin : IsSmallSetDoeblinMinorized κ Set.univ ε unitUniformMeasure :=
      isSmallSetDoeblinMinorized_resetMixtureKernel (by norm_num) Set.univ unitUniformMeasure
    IsMarkovKernel κ ∧
    IsProbabilityMeasure unitUniformMeasure ∧
    κ.Invariant unitUniformMeasure ∧
    IsRegenerativeExpMoment κ MeasurableSet.univ ε (by norm_num) unitUniformMeasure hmin (ε / 2) ∧
    0 < dobrushinCoeff κ ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, 0 < t →
      (markovChainLaw unitUniformMeasure κ).real {Y | t < halfIntervalDiscrepancy n Y
        unitUniformMeasure} ≤ C₁ * Real.exp (-C₂ * (n : ℝ) * t ^ 2 / Real.log (n : ℝ))) := by
  dsimp only
  set ε : ℝ := 1 / 1000000
  set κ : Kernel ℝ ℝ := resetMixtureKernel ε unitUniformMeasure
  let _ : IsMarkovKernel κ :=
    isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) unitUniformMeasure
  obtain ⟨hinv, _, _, hreg, _⟩ := counterexample_single_constant_dkw
  have hdob : 0 < dobrushinCoeff κ := by
    rw [dobrushinCoeff_resetMixtureKernel (by norm_num) (by norm_num) unitUniformMeasure]
    norm_num [ε]
  exact ⟨inferInstance, inferInstance, hinv, hreg, hdob, theorem_dkw_regenerative hinv hreg⟩

/-- Unconditional non-degenerate joint-hypothesis witness for BOTH `theorem_changePoint_consistency`
and `corollary_changePoint_consistency_iid` on the 2-change-point continuous-CDF model
`(twoChangeMeasure, twoChangeObs, twoChangePoints, twoChangeMu, twoChangeF)` with
`δ n = (Real.log n) ^ 3`, `ζ n = (Real.log n) ^ 3`, and `Kbar = 4`. -/
theorem nonvacuity_theorem_changePoint_consistency :
    let δ : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) ^ 3
    let ζ : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) ^ 3
    let Kbar : ℕ := 4
    (∀ n, 2 < n → iIndepFun (fun i : Fin n ↦ twoChangeObs n i) twoChangeMeasure) ∧
    IsMultiChangeRegenerative twoChangeMeasure (fun _ ↦ 2) twoChangePoints twoChangeObs
      (fun _ m ↦ Kernel.const ℝ (twoChangeMu m)) (fun _ m ↦ twoChangeMu m) 1 (Real.exp 1) ∧
    IsConsistentChangeGrid twoChangeMeasure (fun _ ↦ 2) twoChangePoints twoChangeObs
      (fun _ m ↦ twoChangeMu m) twoChangeF ∧
    IsIdentifiableChangeDist (fun _ ↦ 2) (fun _ m ↦ twoChangeMu m) twoChangeF (1 / 64) ∧
    (cdf (twoChangeMu 0) ≠ cdf (twoChangeMu 1) ∧ cdf (twoChangeMu 1) ≠ cdf (twoChangeMu 2)) ∧
    (∀ᶠ n in atTop, 0 < δ n) ∧
    Tendsto (fun n ↦ ((2 : ℝ) + 1) * segmentRateScale (fun _ ↦ 2) n / δ n) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ δ n / (minSegmentGap n (twoChangePoints n) : ℝ)) atTop (𝓝 0) ∧
    (∀ᶠ _ : ℕ in atTop, (2 : ℕ) ≤ Kbar) ∧
    (∀ᶠ n in atTop, 0 < ζ n) ∧
    Tendsto (fun n ↦ (2 : ℝ) * ζ n / (minSegmentGap n (twoChangePoints n) : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ((2 : ℝ) + (Kbar : ℝ) + 1) * segmentRateScale (fun _ ↦ 2) n / ζ n)
      atTop (𝓝 0) ∧
    Tendsto (fun n ↦ twoChangeMeasure.real {ω | optimalChangePoints (fun i ↦ twoChangeObs n i ω) 2 ∈
        changePointBall n (twoChangePoints n) (δ n)}) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ twoChangeMeasure.real {ω | optimalChangeCount (fun i ↦ twoChangeObs n i ω)
        (ζ n) Kbar = 2}) atTop (𝓝 1) := by
  dsimp only
  obtain ⟨hind, hreg, hcons, hident⟩ := twoChangeModel_assumptions
  let δ : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) ^ 3
  have hδ_pos : ∀ᶠ n in atTop, 0 < δ n := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn2
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact pow_pos (Real.log_pos hn1) 3
  have hδ_lower : Tendsto (fun n ↦ ((2 : ℝ) + 1) * segmentRateScale (fun _ ↦ 2) n / δ n)
      atTop (𝓝 0) := by
    have hlog_inv : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    have hterm1 : Tendsto (fun n : ℕ ↦ 24 * Real.log 3 * ((Real.log (n : ℝ))⁻¹) ^ 2)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 24 * Real.log 3)).mul
        ((hlog_inv.comp tendsto_natCast_atTop_atTop).pow 2)
    have hterm2 : Tendsto (fun n : ℕ ↦ 48 * (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (48 : ℝ))).mul
        (hlog_inv.comp tendsto_natCast_atTop_atTop)
    have hsum := hterm1.add hterm2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn1).ne'
    rw [segmentRateScale_def]
    push_cast
    rw [show (2 : ℝ) + 1 = 3 by norm_num, Real.log_mul (by norm_num) (pow_ne_zero 2 hn_pos.ne'),
      Real.log_pow]
    dsimp only [δ]
    field_simp
    ring
  have hδ_upper : Tendsto (fun n ↦ δ n / (minSegmentGap n (twoChangePoints n) : ℝ))
      atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ 3 / (n : ℝ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ Real.log x ^ 3 / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
      exact h0.comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun n : ℕ ↦ 4 * (Real.log (n : ℝ) ^ 3 / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul hlog_div
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
      (Eventually.of_forall fun n ↦ div_nonneg (pow_nonneg (by
        rcases n with _ | n
        · simp
        · exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)) 3) (Nat.cast_nonneg _)) ?_
    filter_upwards [Filter.eventually_ge_atTop (12 : ℕ)] with n hn12
    have hgap_ge : n / 3 ≤ minSegmentGap n (twoChangePoints n) := by
      rw [minSegmentGap_def, Finset.le_inf'_iff]
      intro m _
      fin_cases m <;> [change n / 3 ≤ n / 3 - 0;
        change n / 3 ≤ 2 * (n / 3) - n / 3;
        (change n / 3 ≤ extendEndpoints n (twoChangePoints n) (Fin.last 3) - 2 * (n / 3);
         rw [extendEndpoints_last])] <;> omega
    have hdiv_ge : (n : ℝ) / 4 ≤ (minSegmentGap n (twoChangePoints n) : ℝ) := by
      have hnat : n ≤ 4 * (n / 3) := by omega
      have hcast1 : (n : ℝ) ≤ 4 * ((n / 3 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcast2 : ((n / 3 : ℕ) : ℝ) ≤ (minSegmentGap n (twoChangePoints n) : ℝ) := by
        exact_mod_cast hgap_ge
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hgap_pos : (0 : ℝ) < (minSegmentGap n (twoChangePoints n) : ℝ) := by linarith
    have hlog_nn : 0 ≤ δ n := pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) 3
    calc δ n / (minSegmentGap n (twoChangePoints n) : ℝ)
        ≤ δ n / ((n : ℝ) / 4) := div_le_div_of_nonneg_left hlog_nn (by positivity) hdiv_ge
      _ = 4 * (Real.log (n : ℝ) ^ 3 / (n : ℝ)) := by dsimp only [δ]; ring
  have hK_le : ∀ᶠ _ : ℕ in atTop, (2 : ℕ) ≤ 4 := Eventually.of_forall fun _ ↦ by norm_num
  have hζ_upper : Tendsto (fun n ↦ (2 : ℝ) * δ n / (minSegmentGap n (twoChangePoints n) : ℝ))
      atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (tendsto_const_nhds (x := (2 : ℝ))).mul hδ_upper
  have hζ_over : Tendsto (fun n ↦ ((2 : ℝ) + (4 : ℕ) + 1) * segmentRateScale (fun _ ↦ 2) n / δ n)
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ (7 / 3 : ℝ) * (((2 : ℝ) + 1) * segmentRateScale (fun _ ↦ 2) n /
        δ n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (7 / 3 : ℝ))).mul hδ_lower
    refine hmul.congr fun n ↦ by ring
  have hconsis := theorem_changePoint_consistency hreg hcons hident hδ_pos hδ_lower hδ_upper
    hK_le hδ_pos hζ_upper hζ_over
  refine ⟨hind, hreg, hcons, hident, ⟨hident.2.2.2.1 0 0, hident.2.2.2.1 0 1⟩, hδ_pos,
    hδ_lower, hδ_upper, hK_le, hδ_pos, hζ_upper, hζ_over, hconsis.1, hconsis.2⟩

end Papers.arxiv_2607_12369
