module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boao Kong, Weichen Jia, Engao Zhang,
   Guohong Li, Yonghan Dong, Yao Wang, Yaoyuan Wang, Yunke Peng, Kun Yuan, "GNMR: Runtime
   Stability Control for Low-Precision Large Language Model Training", arXiv:2606.00539 (v1),
   https://arxiv.org/abs/2606.00539v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00539.Defs

/-!
# Online Controller Invariants, Oracle Budget Optimality, and Peak Memory Bounds

This module formalizes the online running-statistic identities, budgeted top-`maxO` selection
invariants, modular oracle-budget optimality characterization, and peak saved-activation memory
bounds from Kong et al., *GNMR: Runtime Stability Control for Low-Precision Large Language Model
Training* (`arXiv:2606.00539v1`).

## Main declarations

- `Papers.arxiv_2606_00539.onlineMeanStep_eq_historicalMean`,
  `Papers.arxiv_2606_00539.onlineMeanTrace_eq_historicalMean`,
  `Papers.arxiv_2606_00539.onlineGnmrStep_zero_eps`,
  `Papers.arxiv_2606_00539.onlineQueueTrace_eq_map_range`,
  `Papers.arxiv_2606_00539.length_onlineQueueTrace`,
  `Papers.arxiv_2606_00539.onlineDeltaGnmrStep_trace_of_le`,
  `Papers.arxiv_2606_00539.onlineDeltaGnmrStep_zero_eps`,
  `Papers.arxiv_2606_00539.onlineDeltaGnmrStep_trace_zero_eps`: equivalence of online
  running-mean, multi-step running-mean and bounded-queue traces, GNMR, and $\Delta$-GNMR updates
  (both during warm-up `t ≤ δ` and at zero stabilizer for `δ < t`) with their batch definitions.
- `Papers.arxiv_2606_00539.topBudgetSet_subset`, `Papers.arxiv_2606_00539.card_topBudgetSet`,
  `Papers.arxiv_2606_00539.card_topBudgetSet_le`,
  `Papers.arxiv_2606_00539.score_le_score_of_mem_topBudgetSet`,
  `Papers.arxiv_2606_00539.sum_le_sum_topBudgetSet_of_card_eq`,
  `Papers.arxiv_2606_00539.sum_le_sum_topBudgetSet`,
  `Papers.arxiv_2606_00539.candidatePool_subset`,
  `Papers.arxiv_2606_00539.active_card_le_budget`, `Papers.arxiv_2606_00539.lockUpdate_le_max`:
  structural, cardinality, dominance, sum-optimality, and lock invariants for budgeted selection.
- `Papers.arxiv_2606_00539.oracle_budget_exchange_property`,
  `Papers.arxiv_2606_00539.corollary_oracle_budget`,
  `Papers.arxiv_2606_00539.corollary_oracle_budget_nonneg`: modular exchange characterization and
  oracle recovery-set optimality under an active `maxO` cap.
- `Papers.arxiv_2606_00539.generic_memory_bound`,
  `Papers.arxiv_2606_00539.extraActivationMemory_bitwidth_eq`,
  `Papers.arxiv_2606_00539.peak_activation_memory_upper`,
  `Papers.arxiv_2606_00539.exists_nontrivial_budget_memory_witness`: generic and bitwidth peak
  saved-activation memory bounds and concrete `Fin 4` non-vacuity witness.

## Source correspondence

- `main.tex` (`arXiv:2606.00539v1`): Section 3 (`sec:gnmr`,
  `sec:delta_gnmr`, `sec:budgeted_recovery`, `sec:controller_budget_calibration`, `alg:get_gnmr`,
  `alg:budgeted_recovery`, `eq:generic-memory-bound`), Section 4 and Appendix C.3
  (`cor:oracle_budget`, `eq:oracle-budget-optimization`), and Appendix D (`app:memory`,
  `eq:mem-delta`, `eq:mem-upper`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_00539

open Finset

section OnlineControllerInvariants

/-- Incremental running-mean update `A_t = A_{t-1} + (n_t - A_{t-1}) / t` recovers the exact
historical mean `(∑ τ ∈ Icc 1 t, n τ) / t` for every step `t ≥ 1`. -/
theorem onlineMeanStep_eq_historicalMean (n : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    onlineMeanStep (historicalMean n (t - 1)) (n t) t = historicalMean n t := by
  cases t with
  | zero => omega
  | succ m =>
    cases m with
    | zero => simp [onlineMeanStep_def]
    | succ k =>
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hIcc : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 2 ∉ Finset.Icc 1 (k + 1) := by simp only [Finset.mem_Icc]; omega
      have hsum : ∑ τ ∈ Finset.Icc 1 (k + 2), n τ =
          (∑ τ ∈ Finset.Icc 1 (k + 1), n τ) + n (k + 2) := by
        rw [hIcc, Finset.sum_insert hnotmem, add_comm]
      change onlineMeanStep (historicalMean n (k + 1)) (n (k + 2)) (k + 2) =
        historicalMean n (k + 2)
      rw [onlineMeanStep_def, historicalMean_def n (k + 1), historicalMean_def n (k + 2), hsum]
      push_cast at hk1 hk2 ⊢
      field_simp [hk1, hk2]
      ring

/-- Iterating `onlineMeanStep` from `0` at `t = 0` matches `historicalMean n t` for all `t`. -/
theorem onlineMeanTrace_eq_historicalMean (n : ℕ → ℝ) (t : ℕ) :
    onlineMeanTrace n t = historicalMean n t := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [onlineMeanTrace_succ, ih]
    simpa using onlineMeanStep_eq_historicalMean n (Nat.succ_pos m)

/-- With zero stabilizer `ε = 0`, the online GNMR update rule agrees with `gnmr n t` whenever
`t ≥ 2` and the preceding historical mean is nonzero. -/
theorem onlineGnmrStep_zero_eps (n : ℕ → ℝ) {t : ℕ} (ht : 2 ≤ t)
    (hmean : historicalMean n (t - 1) ≠ 0) :
    onlineGnmrStep (n t) (historicalMean n (t - 1)) 0 t = gnmr n t := by
  rw [onlineGnmrStep_def, gnmr_of_two_le n ht]
  have ht1 : t ≠ 1 := by omega
  simp [ht1, hmean]

/-- Closed-form window contents of `onlineQueueTrace`: after `k` completed steps, the bounded
recent-GNMR queue equals `[gnmr n k, gnmr n (k - 1), ..., gnmr n (k + 1 - min k δ)]`. -/
theorem onlineQueueTrace_eq_map_range (n : ℕ → ℝ) (δ k : ℕ) :
    onlineQueueTrace n δ k = (List.range (min k δ)).map fun i ↦ gnmr n (k - i) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [onlineQueueTrace_succ, ih, onlineQueuePush_def]
    cases δ with
    | zero => simp
    | succ d =>
      have hmin : min (m + 1) (d + 1) = min m d + 1 := Nat.succ_min_succ m d
      have htake : min d (min m (d + 1)) = min m d := by omega
      rw [hmin, List.range_succ_eq_map, List.map_cons, List.map_map, List.take_succ_cons,
        ← List.map_take, List.take_range, htake]
      simp [Function.comp_def]

/-- After `k` completed steps, `onlineQueueTrace n δ k` has length `min k δ`. -/
@[simp]
theorem length_onlineQueueTrace (n : ℕ → ℝ) (δ k : ℕ) :
    (onlineQueueTrace n δ k).length = min k δ := by
  rw [onlineQueueTrace_eq_map_range, List.length_map, List.length_range]

/-- During the initial warm-up phase `t ≤ δ` (with `0 < δ`), the queue before step `t` has length
strictly less than `δ`, so `onlineDeltaGnmrStep` outputs `1`. -/
theorem onlineDeltaGnmrStep_trace_of_le (n : ℕ → ℝ) (g ε : ℝ) {δ t : ℕ} (hδ : 0 < δ)
    (ht : t ≤ δ) :
    onlineDeltaGnmrStep g ε δ (onlineQueueTrace n δ (t - 1)) = 1 := by
  rw [onlineDeltaGnmrStep_def, length_onlineQueueTrace]
  have hne : min (t - 1) δ ≠ δ := by omega
  simp [hne]

private lemma sum_map_range_gnmr (n : ℕ → ℝ) (δ t : ℕ) :
    ((List.range δ).map fun i ↦ gnmr n (t - (i + 1))).sum =
      ∑ τ ∈ Finset.Icc 1 δ, gnmr n (t - τ) := by
  induction δ with
  | zero => simp
  | succ d ih =>
    have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : d + 1 ∉ Finset.Icc 1 d := by simp only [Finset.mem_Icc]; omega
    rw [List.range_succ, List.map_append, List.sum_append, ih, hIcc, Finset.sum_insert hnotmem]
    simp [add_comm]

/-- With zero stabilizer `ε = 0`, positive window length `0 < δ`, full history `δ < t`, and
nonzero recent-window GNMR sum, `onlineDeltaGnmrStep` evaluated on the `δ`-step window
`[gnmr n (t - 1), ..., gnmr n (t - δ)]` coincides with `deltaGnmr n δ t` and has nonzero window
denominator. -/
theorem onlineDeltaGnmrStep_zero_eps (n : ℕ → ℝ) {δ t : ℕ} (hδ : 0 < δ) (ht : δ < t)
    (hwin : ∑ τ ∈ Finset.Icc 1 δ, gnmr n (t - τ) ≠ 0) :
    onlineDeltaGnmrStep (gnmr n t) 0 δ ((List.range δ).map fun i ↦ gnmr n (t - (i + 1))) =
        deltaGnmr n δ t ∧
      (∑ τ ∈ Finset.Icc 1 δ, gnmr n (t - τ)) / (δ : ℝ) ≠ 0 ∧
      (∀ τ ∈ Finset.Icc 1 δ, 1 ≤ t - τ) := by
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr hδ
  refine ⟨?_, div_ne_zero hwin hδ_pos.ne', fun τ hτ ↦ ?_⟩
  · rw [onlineDeltaGnmrStep_def, deltaGnmr_def, sum_map_range_gnmr]
    simp
  · have hτ_le : τ ≤ δ := (Finset.mem_Icc.mp hτ).2
    omega

/-- Once `δ < t` (with `0 < δ` and nonzero recent-window GNMR sum), evaluating
`onlineDeltaGnmrStep` at zero stabilizer `ε = 0` on the iterated queue trace
`onlineQueueTrace n δ (t - 1)` recovers `deltaGnmr n δ t` with nonzero window denominator. -/
theorem onlineDeltaGnmrStep_trace_zero_eps (n : ℕ → ℝ) {δ t : ℕ} (hδ : 0 < δ) (ht : δ < t)
    (hwin : ∑ τ ∈ Finset.Icc 1 δ, gnmr n (t - τ) ≠ 0) :
    onlineDeltaGnmrStep (gnmr n t) 0 δ (onlineQueueTrace n δ (t - 1)) = deltaGnmr n δ t ∧
      (∑ τ ∈ Finset.Icc 1 δ, gnmr n (t - τ)) / (δ : ℝ) ≠ 0 := by
  have hmin : min (t - 1) δ = δ := by omega
  have htrace : onlineQueueTrace n δ (t - 1) =
      (List.range δ).map fun i ↦ gnmr n (t - (i + 1)) := by
    rw [onlineQueueTrace_eq_map_range, hmin]
    refine List.map_congr_left fun i _ ↦ ?_
    have hsub : t - 1 - i = t - (i + 1) := by omega
    rw [hsub]
  rw [htrace]
  have h := onlineDeltaGnmrStep_zero_eps n hδ ht hwin
  exact ⟨h.1, h.2.1⟩

private def scoreBeats {ι : Type*} [LinearOrder ι] (score : ι → ℝ) (a b : ι) : Prop :=
  score b < score a ∨ (score a = score b ∧ a < b)

private lemma scoreBeats_irrefl {ι : Type*} [LinearOrder ι] (score : ι → ℝ) (b : ι) :
    ¬ scoreBeats score b b := by
  simp [scoreBeats]

private lemma scoreBeats_trans {ι : Type*} [LinearOrder ι] (score : ι → ℝ) {a b c : ι}
    (hab : scoreBeats score a b) (hbc : scoreBeats score b c) :
    scoreBeats score a c := by
  rcases hab with hab_lt | ⟨hab_eq, hab_idx⟩
  · rcases hbc with hbc_lt | ⟨hbc_eq, _⟩
    · exact Or.inl (hbc_lt.trans hab_lt)
    · exact Or.inl (hbc_eq ▸ hab_lt)
  · rcases hbc with hbc_lt | ⟨hbc_eq, hbc_idx⟩
    · exact Or.inl (hab_eq.symm ▸ hbc_lt)
    · exact Or.inr ⟨hab_eq.trans hbc_eq, hab_idx.trans hbc_idx⟩

private lemma scoreBeats_trichotomy {ι : Type*} [LinearOrder ι] (score : ι → ℝ) {a b : ι}
    (hne : a ≠ b) :
    scoreBeats score a b ∨ scoreBeats score b a := by
  rcases lt_trichotomy (score a) (score b) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases lt_trichotomy a b with hab | rfl | hba
    · exact Or.inl (Or.inr ⟨heq, hab⟩)
    · exact False.elim (hne rfl)
    · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
  · exact Or.inl (Or.inl hgt)

private lemma topBudgetRank_lt_of_beats {ι : Type*} [LinearOrder ι] {C : Finset ι}
    {score : ι → ℝ} {a b : ι} (ha : a ∈ C) (hab : scoreBeats score a b) :
    topBudgetRank C score a < topBudgetRank C score b := by
  classical
  rw [topBudgetRank_def, topBudgetRank_def]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨a, ?_, ?_⟩)
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, scoreBeats_trans score hx.2 hab⟩
  · exact Finset.mem_filter.mpr ⟨ha, hab⟩
  · exact fun h ↦ scoreBeats_irrefl score a (Finset.mem_filter.mp h).2

private lemma topBudgetRank_lt_card {ι : Type*} [LinearOrder ι] {C : Finset ι}
    {score : ι → ℝ} {b : ι} (hb : b ∈ C) :
    topBudgetRank C score b < C.card := by
  classical
  rw [topBudgetRank_def]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ C)).mpr ?_)
  exact ⟨b, hb, fun h ↦ scoreBeats_irrefl score b (Finset.mem_filter.mp h).2⟩

private lemma injOn_topBudgetRank {ι : Type*} [LinearOrder ι] (C : Finset ι) (score : ι → ℝ) :
    Set.InjOn (topBudgetRank C score) C := by
  intro a ha b hb heq
  by_contra hne
  rcases scoreBeats_trichotomy score hne with hab | hba
  · exact (topBudgetRank_lt_of_beats ha hab).ne heq
  · exact (topBudgetRank_lt_of_beats hb hba).ne heq.symm

private lemma image_topBudgetRank {ι : Type*} [LinearOrder ι] (C : Finset ι) (score : ι → ℝ) :
    C.image (topBudgetRank C score) = Finset.range C.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨b, hb, rfl⟩
    exact Finset.mem_range.mpr (topBudgetRank_lt_card hb)
  · rw [Finset.card_range, Finset.card_image_of_injOn (injOn_topBudgetRank C score)]

/-- The deterministic top-`k` selection `topBudgetSet C k score` is always a subset of `C`. -/
theorem topBudgetSet_subset {ι : Type*} [LinearOrder ι] (C : Finset ι) (k : ℕ) (score : ι → ℝ) :
    topBudgetSet C k score ⊆ C := by
  rw [topBudgetSet_def]
  exact Finset.filter_subset _ C

/-- The cardinality of `topBudgetSet C k score` equals `min k C.card`. -/
theorem card_topBudgetSet {ι : Type*} [LinearOrder ι] (C : Finset ι) (k : ℕ) (score : ι → ℝ) :
    (topBudgetSet C k score).card = min k C.card := by
  have himg : (topBudgetSet C k score).image (topBudgetRank C score) =
      Finset.range (min k C.card) := by
    ext r
    simp only [Finset.mem_image, mem_topBudgetSet, Finset.mem_range, lt_min_iff]
    refine ⟨fun ⟨b, ⟨hbC, hbk⟩, hrb⟩ ↦ ⟨hrb ▸ hbk, hrb ▸ topBudgetRank_lt_card hbC⟩, ?_⟩
    rintro ⟨hrk, hrC⟩
    have hr_mem : r ∈ C.image (topBudgetRank C score) := by
      rw [image_topBudgetRank]; exact Finset.mem_range.mpr hrC
    rcases Finset.mem_image.mp hr_mem with ⟨b, hbC, rfl⟩
    exact ⟨b, ⟨hbC, hrk⟩, rfl⟩
  have hinj : Set.InjOn (topBudgetRank C score) (topBudgetSet C k score) :=
    (injOn_topBudgetRank C score).mono (topBudgetSet_subset C k score)
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]

/-- The cardinality of `topBudgetSet C k score` never exceeds the budget `k`. -/
theorem card_topBudgetSet_le {ι : Type*} [LinearOrder ι] (C : Finset ι) (k : ℕ) (score : ι → ℝ) :
    (topBudgetSet C k score).card ≤ k := by
  rw [card_topBudgetSet]
  exact Nat.min_le_left k C.card

/-- Every element selected in `topBudgetSet C k score` has score at least as large as every
unselected element of `C`. -/
theorem score_le_score_of_mem_topBudgetSet {ι : Type*} [LinearOrder ι] {C : Finset ι} {k : ℕ}
    {score : ι → ℝ} {a b : ι} (ha : a ∈ topBudgetSet C k score) (hb : b ∈ C)
    (hb_not : b ∉ topBudgetSet C k score) :
    score b ≤ score a := by
  rw [mem_topBudgetSet] at ha hb_not
  have hbk : k ≤ topBudgetRank C score b :=
    Nat.le_of_not_lt fun hlt ↦ hb_not ⟨hb, hlt⟩
  have hrank : topBudgetRank C score a < topBudgetRank C score b := lt_of_lt_of_le ha.2 hbk
  by_contra hlt
  exact lt_asymm hrank (topBudgetRank_lt_of_beats hb (Or.inl (lt_of_not_ge hlt)))

private lemma sum_inter_add_sum_sdiff_eq {ι : Type*} [DecidableEq ι] (A T : Finset ι)
    (f : ι → ℝ) :
    ∑ b ∈ A ∩ T, f b + ∑ b ∈ A \ T, f b = ∑ b ∈ A, f b := by
  rw [add_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter A T), Finset.sdiff_union_inter]

/-- Among all subsets `A ⊆ C` of exact cardinality `min k C.card`, `topBudgetSet C k score`
maximizes `∑ b ∈ A, score b` without any sign condition on `score`. -/
theorem sum_le_sum_topBudgetSet_of_card_eq {ι : Type*} [LinearOrder ι] {C A : Finset ι} {k : ℕ}
    {score : ι → ℝ} (hAC : A ⊆ C) (hcard : A.card = min k C.card) :
    ∑ b ∈ A, score b ≤ ∑ b ∈ topBudgetSet C k score, score b := by
  let T := topBudgetSet C k score
  have hcard_eq : A.card = T.card := hcard.trans (card_topBudgetSet C k score).symm
  have hdiff_card : (A \ T).card = (T \ A).card := by
    have hA := Finset.card_inter_add_card_sdiff A T
    have hT := Finset.card_inter_add_card_sdiff T A
    rw [Finset.inter_comm] at hT; omega
  rw [← sum_inter_add_sum_sdiff_eq A T score, ← sum_inter_add_sum_sdiff_eq T A score,
    Finset.inter_comm T A]
  refine add_le_add le_rfl ?_
  by_cases hAT : (A \ T).Nonempty
  · have hTA : (T \ A).Nonempty := Finset.card_pos.mp (hdiff_card ▸ Finset.card_pos.mpr hAT)
    let m := (T \ A).inf' hTA score
    have hle_m : ∀ b ∈ A \ T, score b ≤ m := fun b hb ↦
      (Finset.le_inf'_iff hTA score).mpr fun a ha ↦ score_le_score_of_mem_topBudgetSet
        (Finset.mem_sdiff.mp ha).1 (hAC (Finset.mem_sdiff.mp hb).1) (Finset.mem_sdiff.mp hb).2
    calc
      ∑ b ∈ A \ T, score b ≤ ∑ _b ∈ A \ T, m := Finset.sum_le_sum hle_m
      _ = ((T \ A).card : ℝ) * m := by simp [hdiff_card]
      _ = ∑ _a ∈ T \ A, m := by simp
      _ ≤ ∑ a ∈ T \ A, score a := Finset.sum_le_sum fun a ha ↦ Finset.inf'_le score ha
  · rw [Finset.not_nonempty_iff_eq_empty] at hAT
    have hTA : T \ A = ∅ := Finset.card_eq_zero.mp (by simpa [hAT] using hdiff_card.symm)
    simp [hAT, hTA]

/-- When all scores on `C` are nonnegative, `topBudgetSet C k score` maximizes `∑ b ∈ A, score b`
over all subsets `A ⊆ C` satisfying `A.card ≤ k`. -/
theorem sum_le_sum_topBudgetSet {ι : Type*} [LinearOrder ι] {C A : Finset ι} {k : ℕ}
    {score : ι → ℝ} (hAC : A ⊆ C) (hcard : A.card ≤ k) (hnonneg : ∀ b ∈ C, 0 ≤ score b) :
    ∑ b ∈ A, score b ≤ ∑ b ∈ topBudgetSet C k score, score b := by
  let T := topBudgetSet C k score
  rw [← sum_inter_add_sum_sdiff_eq A T score, ← sum_inter_add_sum_sdiff_eq T A score,
    Finset.inter_comm T A]
  refine add_le_add le_rfl ?_
  by_cases hAT : (A \ T).Nonempty
  · rcases hAT with ⟨b₀, hb₀⟩
    have hb₀' := Finset.mem_sdiff.mp hb₀
    have hkC : k ≤ C.card := by
      have hge : k ≤ topBudgetRank C score b₀ :=
        Nat.le_of_not_lt fun hlt ↦ hb₀'.2 (mem_topBudgetSet.mpr ⟨hAC hb₀'.1, hlt⟩)
      exact le_of_lt (lt_of_le_of_lt hge (topBudgetRank_lt_card (hAC hb₀'.1)))
    have hTcard : T.card = k := by
      change (topBudgetSet C k score).card = k; rw [card_topBudgetSet, Nat.min_eq_left hkC]
    have hdiff_le : (A \ T).card ≤ (T \ A).card := by
      have hA := Finset.card_inter_add_card_sdiff A T
      have hT := Finset.card_inter_add_card_sdiff T A
      rw [Finset.inter_comm] at hT; omega
    have hTA : (T \ A).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr ⟨b₀, hb₀⟩) hdiff_le)
    let m := (T \ A).inf' hTA score
    have hm_nonneg : 0 ≤ m := (Finset.le_inf'_iff hTA score).mpr fun a ha ↦
      hnonneg a (topBudgetSet_subset C k score (Finset.mem_sdiff.mp ha).1)
    have hle_m : ∀ b ∈ A \ T, score b ≤ m := fun b hb ↦
      (Finset.le_inf'_iff hTA score).mpr fun a ha ↦ score_le_score_of_mem_topBudgetSet
        (Finset.mem_sdiff.mp ha).1 (hAC (Finset.mem_sdiff.mp hb).1) (Finset.mem_sdiff.mp hb).2
    calc
      ∑ b ∈ A \ T, score b ≤ ∑ _b ∈ A \ T, m := Finset.sum_le_sum hle_m
      _ = ((A \ T).card : ℝ) * m := by simp
      _ ≤ ((T \ A).card : ℝ) * m :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiff_le) hm_nonneg
      _ = ∑ _a ∈ T \ A, m := by simp
      _ ≤ ∑ a ∈ T \ A, score a := Finset.sum_le_sum fun a ha ↦ Finset.inf'_le score ha
  · rw [Finset.not_nonempty_iff_eq_empty] at hAT
    rw [hAT, Finset.sum_empty]
    exact Finset.sum_nonneg fun a ha ↦
      hnonneg a (topBudgetSet_subset C k score (Finset.mem_sdiff.mp ha).1)

/-- The candidate recovery pool `candidatePool B R lock` is contained in `B`. -/
theorem candidatePool_subset {ι : Type*} (B : Finset ι) (R : ι → ℝ) (lock : ι → ℕ) :
    candidatePool B R lock ⊆ B :=
  fun _ hb ↦ (mem_candidatePool.mp hb).1

/-- Selecting the active recovery set via `topBudgetSet` on `candidatePool B R lock` enforces the
hard budget cap `maxO` regardless of lock retention. -/
theorem active_card_le_budget {ι : Type*} [LinearOrder ι] (B : Finset ι) (R : ι → ℝ)
    (lock : ι → ℕ) (maxO : ℕ) :
    (topBudgetSet (candidatePool B R lock) maxO R).card ≤ maxO :=
  card_topBudgetSet_le (candidatePool B R lock) maxO R

/-- Each step of `lockUpdate` is bounded above by `max Tlock lock`. -/
theorem lockUpdate_le_max (inActive : Bool) (R : ℝ) (lock Tlock : ℕ) :
    lockUpdate inActive R lock Tlock ≤ max Tlock lock := by
  cases inActive
  · rw [lockUpdate_false]; exact Nat.zero_le _
  · by_cases hR : 1 < R
    · rw [lockUpdate_true_of_one_lt hR]; exact Nat.le_max_left Tlock lock
    · rw [lockUpdate_true_of_le_one (le_of_not_gt hR)]
      exact (Nat.sub_le lock 1).trans (Nat.le_max_right Tlock lock)

end OnlineControllerInvariants

section OracleBudgetOptimality

private lemma surrogateGain_eq_sum_recoveryGap {ι α : Type*} {B A : Finset ι} (hAB : A ⊆ B)
    (u0 : ℝ) (eLow eRec : ι → α → ℝ) (ρ : ι → α) :
    surrogateGain u0 B A eLow eRec ρ = ∑ b ∈ A, recoveryGap eLow eRec b (ρ b) := by
  classical
  rw [surrogateGain_def, surrogateAlwaysLow_def, surrogateUpperBound_def,
    surrogatePathPenalty_def]
  have hdiff :
      (u0 + ∑ b ∈ B, eLow b (ρ b)) -
        (u0 + ∑ b ∈ B, ((A : Set ι).indicator (fun b' ↦ eRec b' (ρ b')) b +
          (A : Set ι)ᶜ.indicator (fun b' ↦ eLow b' (ρ b')) b)) =
      ∑ b ∈ B, (eLow b (ρ b) -
        ((A : Set ι).indicator (fun b' ↦ eRec b' (ρ b')) b +
          (A : Set ι)ᶜ.indicator (fun b' ↦ eLow b' (ρ b')) b)) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  have hterm :
      ∀ b ∈ B,
        eLow b (ρ b) -
          ((A : Set ι).indicator (fun b' ↦ eRec b' (ρ b')) b +
            (A : Set ι)ᶜ.indicator (fun b' ↦ eLow b' (ρ b')) b) =
        if b ∈ A then recoveryGap eLow eRec b (ρ b) else 0 := by
    intro b _
    by_cases hbA : b ∈ A
    · simp [hbA, recoveryGap_def]
    · simp [hbA]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : B.filter (fun b ↦ b ∈ A) = A := by
    ext b; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hb ↦ hAB hb
  rw [hfilt]

/-- Modular exchange characterization for budgeted gap maximization: any subset `A ⊆ B` with
`A.card ≤ maxO` maximizing `∑ b ∈ A', Δ b` over budgeted subsets of `B` dominates every excluded
unit `j ∈ B \ A`, excludes strictly negative gaps (`0 ≤ Δ i` for `i ∈ A`), and saturates the budget
`A.card = maxO` whenever a strictly positive gap remains unselected. -/
theorem oracle_budget_exchange_property {ι : Type*} {B A : Finset ι} {maxO : ℕ} {Δ : ι → ℝ}
    (hAB : A ⊆ B) (hcard : A.card ≤ maxO)
    (hopt : ∀ A' : Finset ι, A' ⊆ B → A'.card ≤ maxO → ∑ b ∈ A', Δ b ≤ ∑ b ∈ A, Δ b) :
    (∀ i ∈ A, ∀ j ∈ B, j ∉ A → Δ j ≤ Δ i) ∧
      (∀ i ∈ A, 0 ≤ Δ i) ∧
      (∀ j ∈ B, j ∉ A → 0 < Δ j → A.card = maxO) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hjB hjA
    let A' := insert j (A.erase i)
    have hA'B : A' ⊆ B := Finset.insert_subset hjB ((Finset.erase_subset i A).trans hAB)
    have hj_not_er : j ∉ A.erase i := fun h ↦ hjA (Finset.mem_of_mem_erase h)
    have hA'card : A'.card ≤ maxO := by
      rw [Finset.card_insert_of_notMem hj_not_er, Finset.card_erase_of_mem hi,
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩)]
      exact hcard
    have hsumA' : ∑ b ∈ A', Δ b = Δ j + (∑ b ∈ A, Δ b - Δ i) := by
      rw [Finset.sum_insert hj_not_er, ← Finset.sum_erase_add _ _ hi]; ring
    linarith [hopt A' hA'B hA'card]
  · intro i hi
    have hle := hopt (A.erase i) ((Finset.erase_subset i A).trans hAB)
      (Finset.card_erase_le.trans hcard)
    linarith [Finset.sum_erase_add A Δ hi]
  · intro j hjB hjA hj_pos
    by_contra hne
    have hA'card : (insert j A).card ≤ maxO := by
      rw [Finset.card_insert_of_notMem hjA]
      exact Nat.succ_le_of_lt (lt_of_le_of_ne hcard hne)
    have hle := hopt (insert j A) (Finset.insert_subset hjB hAB) hA'card
    linarith [Finset.sum_insert (f := Δ) hjA]

private lemma sum_le_topBudgetSet_filter_pos {ι : Type*} [LinearOrder ι] {B A : Finset ι}
    {maxO : ℕ} {Δ : ι → ℝ} (hAB : A ⊆ B) (hcard : A.card ≤ maxO) :
    ∑ b ∈ A, Δ b ≤ ∑ b ∈ topBudgetSet (B.filter fun b ↦ 0 < Δ b) maxO Δ, Δ b := by
  classical
  let Bpos := B.filter fun b ↦ 0 < Δ b
  let Apos := A.filter fun b ↦ 0 < Δ b
  have hsplit := (Finset.sum_filter_add_sum_filter_not A (fun b ↦ 0 < Δ b) Δ).symm
  have hneg : ∑ b ∈ A.filter (fun b ↦ ¬ 0 < Δ b), Δ b ≤ 0 :=
    Finset.sum_nonpos fun b hb ↦ le_of_not_gt (Finset.mem_filter.mp hb).2
  have hle_pos : ∑ b ∈ A, Δ b ≤ ∑ b ∈ Apos, Δ b := by linarith
  exact hle_pos.trans (sum_le_sum_topBudgetSet (Finset.filter_subset_filter _ hAB)
    ((Finset.card_filter_le A _).trans hcard)
    (fun b hb ↦ le_of_lt (Finset.mem_filter.mp hb).2))

/-- Oracle target under an active budget `maxO`: selecting the `maxO` largest strictly positive
recovery gaps `AStar = topBudgetSet (B.filter fun b ↦ 0 < Δ b) maxO Δ` produces a valid budgeted
subset of `B` that maximizes both `∑ b ∈ A, Δ b` and `surrogateGain u0 B A eLow eRec ρ` over all
`A ⊆ B` with `A.card ≤ maxO`, selects only positive gaps, and dominates every excluded unit. -/
theorem corollary_oracle_budget {ι α : Type*} [LinearOrder ι] (u0 : ℝ) (B : Finset ι)
    (maxO : ℕ) (eLow eRec : ι → α → ℝ) (ρ : ι → α) :
    let Δ : ι → ℝ := fun b ↦ recoveryGap eLow eRec b (ρ b)
    let AStar : Finset ι := topBudgetSet (B.filter fun b ↦ 0 < Δ b) maxO Δ
    AStar ⊆ B ∧
      AStar.card ≤ maxO ∧
      (∀ A : Finset ι, A ⊆ B → A.card ≤ maxO →
        ∑ b ∈ A, Δ b ≤ ∑ b ∈ AStar, Δ b ∧
          surrogateGain u0 B A eLow eRec ρ ≤ surrogateGain u0 B AStar eLow eRec ρ) ∧
      (∀ b ∈ AStar, 0 < Δ b) ∧
      (∀ i ∈ AStar, ∀ j ∈ B, j ∉ AStar → Δ j ≤ Δ i) := by
  classical
  dsimp only
  set Δ : ι → ℝ := fun b ↦ recoveryGap eLow eRec b (ρ b)
  set Bpos : Finset ι := B.filter fun b ↦ 0 < Δ b
  set AStar : Finset ι := topBudgetSet Bpos maxO Δ
  have hAStarB : AStar ⊆ B := (topBudgetSet_subset Bpos maxO Δ).trans (Finset.filter_subset _ B)
  have hAStar_card : AStar.card ≤ maxO := card_topBudgetSet_le Bpos maxO Δ
  have hopt_sum : ∀ A : Finset ι, A ⊆ B → A.card ≤ maxO → ∑ b ∈ A, Δ b ≤ ∑ b ∈ AStar, Δ b :=
    fun _ hAB hcard ↦ sum_le_topBudgetSet_filter_pos hAB hcard
  have hexch := oracle_budget_exchange_property hAStarB hAStar_card hopt_sum
  refine ⟨hAStarB, hAStar_card, fun A hAB hcard ↦ ⟨hopt_sum A hAB hcard, ?_⟩,
    fun b hb ↦ (Finset.mem_filter.mp (topBudgetSet_subset Bpos maxO Δ hb)).2, hexch.1⟩
  rw [surrogateGain_eq_sum_recoveryGap hAB, surrogateGain_eq_sum_recoveryGap hAStarB]
  exact hopt_sum A hAB hcard

/-- When all recovery gaps on `B` are nonnegative, the unfiltered top-`maxO` set
`topBudgetSet B maxO Δ` achieves the maximum gap sum and bound-level `surrogateGain` over all
budgeted subsets `A ⊆ B` with `A.card ≤ maxO`. -/
theorem corollary_oracle_budget_nonneg {ι α : Type*} [LinearOrder ι] (u0 : ℝ) (B : Finset ι)
    (maxO : ℕ) (eLow eRec : ι → α → ℝ) (ρ : ι → α)
    (hnonneg : ∀ b ∈ B, 0 ≤ recoveryGap eLow eRec b (ρ b)) :
    let Δ : ι → ℝ := fun b ↦ recoveryGap eLow eRec b (ρ b)
    let AStar : Finset ι := topBudgetSet B maxO Δ
    AStar ⊆ B ∧
      AStar.card ≤ maxO ∧
      ∀ A : Finset ι, A ⊆ B → A.card ≤ maxO →
        ∑ b ∈ A, Δ b ≤ ∑ b ∈ AStar, Δ b ∧
          surrogateGain u0 B A eLow eRec ρ ≤ surrogateGain u0 B AStar eLow eRec ρ := by
  dsimp only
  set Δ : ι → ℝ := fun b ↦ recoveryGap eLow eRec b (ρ b)
  set AStar : Finset ι := topBudgetSet B maxO Δ
  have hAStarB : AStar ⊆ B := topBudgetSet_subset B maxO Δ
  refine ⟨hAStarB, card_topBudgetSet_le B maxO Δ, fun A hAB hcard ↦ ?_⟩
  have hsum : ∑ b ∈ A, Δ b ≤ ∑ b ∈ AStar, Δ b := sum_le_sum_topBudgetSet hAB hcard hnonneg
  refine ⟨hsum, ?_⟩
  rw [surrogateGain_eq_sum_recoveryGap hAB, surrogateGain_eq_sum_recoveryGap hAStarB]
  exact hsum

end OracleBudgetOptimality

section PeakMemoryBounds

/-- Generic active-budget saved-activation memory bound: for any nonempty recoverable pool `B`
with nonnegative per-unit costs `cost` and any active set `A ⊆ B` satisfying `A.card ≤ maxO`,
`extraActivationMemory A cost ≤ maxO * B.sup' hB cost`. -/
theorem generic_memory_bound {ι : Type*} {B A : Finset ι} (hB : B.Nonempty) (hAB : A ⊆ B)
    {maxO : ℕ} (hcard : A.card ≤ maxO) {cost : ι → ℝ} (hcost : ∀ b ∈ B, 0 ≤ cost b) :
    extraActivationMemory A cost ≤ (maxO : ℝ) * B.sup' hB cost := by
  rw [extraActivationMemory_def]
  obtain ⟨b₀, hb₀⟩ := hB
  have hsup_nonneg : 0 ≤ B.sup' ⟨b₀, hb₀⟩ cost :=
    (hcost b₀ hb₀).trans (Finset.le_sup' cost hb₀)
  calc
    ∑ b ∈ A, cost b ≤ ∑ _b ∈ A, B.sup' ⟨b₀, hb₀⟩ cost :=
      Finset.sum_le_sum fun b hb ↦ Finset.le_sup' cost (hAB hb)
    _ = (A.card : ℝ) * B.sup' ⟨b₀, hb₀⟩ cost := by simp
    _ ≤ (maxO : ℝ) * B.sup' ⟨b₀, hb₀⟩ cost :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hsup_nonneg

/-- Additional saved-activation memory in bytes when promoting operators in `S` from `pLow` to
`pHigh` bits per element factors as `((pHigh - pLow) / 8) * ∑ b ∈ S, actElems b`. -/
theorem extraActivationMemory_bitwidth_eq {ι : Type*} (S : Finset ι) (pLow pHigh : ℝ)
    (actElems : ι → ℝ) :
    extraActivationMemory S (fun b ↦ bitwidthActivationCost pLow pHigh (actElems b)) =
      ((pHigh - pLow) / 8) * ∑ b ∈ S, actElems b := by
  rw [extraActivationMemory_def]
  simp_rw [bitwidthActivationCost_def]
  rw [← Finset.mul_sum]

/-- Peak additional activation-memory upper bounds under the `maxO` budget: for `S ⊆ B` with
`S.card ≤ maxO`, `pLow ≤ pHigh`, and nonnegative activation footprints `actElems`, the extra bytes
are bounded first by the top-`maxO` footprint sum and second by
`((pHigh - pLow) / 8) * maxO * B.sup' hB actElems`. -/
theorem peak_activation_memory_upper {ι : Type*} [LinearOrder ι] {B S : Finset ι}
    (hB : B.Nonempty) (hSB : S ⊆ B) {maxO : ℕ} (hcard : S.card ≤ maxO)
    {pLow pHigh : ℝ} (hp : pLow ≤ pHigh) {actElems : ι → ℝ}
    (hact : ∀ b ∈ B, 0 ≤ actElems b) :
    extraActivationMemory S (fun b ↦ bitwidthActivationCost pLow pHigh (actElems b)) ≤
        ((pHigh - pLow) / 8) * ∑ b ∈ topBudgetSet B maxO actElems, actElems b ∧
      ((pHigh - pLow) / 8) * ∑ b ∈ topBudgetSet B maxO actElems, actElems b ≤
        ((pHigh - pLow) / 8) * (maxO : ℝ) * B.sup' hB actElems := by
  have hfactor : 0 ≤ (pHigh - pLow) / 8 := div_nonneg (sub_nonneg.mpr hp) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [extraActivationMemory_bitwidth_eq]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_topBudgetSet hSB hcard hact) hfactor
  · have htop : ∑ b ∈ topBudgetSet B maxO actElems, actElems b ≤
        (maxO : ℝ) * B.sup' hB actElems := by
      rw [← extraActivationMemory_def]
      exact generic_memory_bound hB (topBudgetSet_subset B maxO actElems)
        (card_topBudgetSet_le B maxO actElems) hact
    calc
      ((pHigh - pLow) / 8) * ∑ b ∈ topBudgetSet B maxO actElems, actElems b ≤
          ((pHigh - pLow) / 8) * ((maxO : ℝ) * B.sup' hB actElems) :=
        mul_le_mul_of_nonneg_left htop hfactor
      _ = ((pHigh - pLow) / 8) * (maxO : ℝ) * B.sup' hB actElems := by ring

/-- Concrete non-vacuity witness on `Fin 4` with active budget `maxO = 2`, mixed positive and
negative recovery gaps, and 4-bit to 8-bit activation promotion: the oracle active set selects the
two largest positive gaps with strictly larger `surrogateGain` than both suboptimal positive-gap
and full-set recovery, and satisfies strict two-stage peak activation-memory bounds. -/
theorem exists_nontrivial_budget_memory_witness :
    ∃ (u0 : ℝ) (eLow eRec : Fin 4 → ℝ → ℝ) (ρ : Fin 4 → ℝ) (actElems : Fin 4 → ℝ),
      let B : Finset (Fin 4) := Finset.univ
      let Δ : Fin 4 → ℝ := fun b ↦ recoveryGap eLow eRec b (ρ b)
      let AStar : Finset (Fin 4) := topBudgetSet (B.filter fun b ↦ 0 < Δ b) 2 Δ
      (∃ b ∈ B, Δ b < 0) ∧
        AStar.card = 2 ∧
        surrogateGain u0 B ({0, 2} : Finset (Fin 4)) eLow eRec ρ <
          surrogateGain u0 B AStar eLow eRec ρ ∧
        surrogateGain u0 B B eLow eRec ρ < surrogateGain u0 B AStar eLow eRec ρ ∧
        extraActivationMemory AStar (fun b ↦ bitwidthActivationCost 4 8 (actElems b)) <
          ((8 - 4 : ℝ) / 8) * ∑ b ∈ topBudgetSet B 2 actElems, actElems b ∧
        ((8 - 4 : ℝ) / 8) * ∑ b ∈ topBudgetSet B 2 actElems, actElems b <
          ((8 - 4 : ℝ) / 8) * (2 : ℝ) * B.sup' Finset.univ_nonempty actElems := by
  refine ⟨10, fun b _ ↦ ![6, 1, 4, 9] b, fun b _ ↦ ![1, 5, 2, 2] b, ![2.5, 0.8, 1.7, 3.2],
    ![100, 200, 300, 400], ?_⟩
  dsimp only
  set B : Finset (Fin 4) := Finset.univ
  set eLow : Fin 4 → ℝ → ℝ := fun b _ ↦ ![6, 1, 4, 9] b
  set eRec : Fin 4 → ℝ → ℝ := fun b _ ↦ ![1, 5, 2, 2] b
  set ρ : Fin 4 → ℝ := ![2.5, 0.8, 1.7, 3.2]
  set actElems : Fin 4 → ℝ := ![100, 200, 300, 400]
  set Δ : Fin 4 → ℝ := fun b ↦ recoveryGap eLow eRec b (ρ b)
  set Bpos : Finset (Fin 4) := B.filter fun b ↦ 0 < Δ b
  set AStar : Finset (Fin 4) := topBudgetSet Bpos 2 Δ
  have hΔ : Δ 0 = 5 ∧ Δ 1 = -4 ∧ Δ 2 = 2 ∧ Δ 3 = 7 := by
    norm_num [Δ, eLow, eRec, recoveryGap_def]
  have hBpos : Bpos = {0, 2, 3} := by
    ext x; fin_cases x <;> simp [Bpos, B, hΔ.1, hΔ.2.1, hΔ.2.2.1, hΔ.2.2.2]
  have hAStar : AStar = {0, 3} := by
    ext x
    fin_cases x <;>
      · simp only [AStar, mem_topBudgetSet, topBudgetRank_def, hBpos, Finset.card_filter,
          Finset.mem_insert, Finset.mem_singleton]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num [hΔ.1, hΔ.2.2.1, hΔ.2.2.2]
  have hTopAct : topBudgetSet B 2 actElems = {2, 3} := by
    ext x
    fin_cases x <;>
      · simp only [B, mem_topBudgetSet, topBudgetRank_def, Finset.card_filter, Fin.sum_univ_four]
        norm_num [actElems]
  have hsup : B.sup' Finset.univ_nonempty actElems = 400 := by
    apply le_antisymm
    · refine (Finset.sup'_le_iff Finset.univ_nonempty actElems).mpr fun b _ ↦ ?_
      fin_cases b <;> norm_num [actElems]
    · exact Finset.le_sup' actElems (Finset.mem_univ (3 : Fin 4))
  refine ⟨⟨1, Finset.mem_univ 1, by linarith [hΔ.2.1]⟩, by rw [hAStar]; decide, ?_, ?_, ?_, ?_⟩
  · rw [surrogateGain_eq_sum_recoveryGap (Finset.subset_univ _),
      surrogateGain_eq_sum_recoveryGap (Finset.subset_univ _), hAStar]
    norm_num [eLow, eRec, recoveryGap_def]
  · rw [surrogateGain_eq_sum_recoveryGap (Finset.subset_univ _),
      surrogateGain_eq_sum_recoveryGap (Finset.subset_univ _), hAStar]
    norm_num [B, Fin.sum_univ_four, eLow, eRec, recoveryGap_def]
  · rw [extraActivationMemory_bitwidth_eq, hAStar, hTopAct]
    norm_num [actElems]
  · rw [hTopAct, hsup]
    norm_num [actElems]

end PeakMemoryBounds

end Papers.arxiv_2606_00539
