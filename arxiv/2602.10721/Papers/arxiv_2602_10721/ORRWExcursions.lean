module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zechun Hu, Ting Ma, Renming Song, Li Wang,
   "The range of once-reinforced random walk on the half-line", arXiv:2602.10721v2,
   https://arxiv.org/abs/2602.10721. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10721.ORRW

import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.MarkovChain.Filtered.StrongMarkov

/-!
# Excursion Decomposition of Once-Reinforced Random Walk

This module formalizes the geometric retry decomposition of the waiting times `T_i` from
`\eqref{2.3}` for the once-reinforced random walk on `ℕ` with reinforcement parameter `c > 0`.

## Main declarations

* `Papers.«arxiv-2602.10721».levelVisitTime`, `Papers.«arxiv-2602.10721».attemptTime`,
  `Papers.«arxiv-2602.10721».excursionTime`, `Papers.«arxiv-2602.10721».retryCount`: successive
  visits `t_i^j` to `(i, i)`, attempt times `σ_i^j = t_i^j + 1`, excursion durations `τ_i^j`,
  and retry counts `Y_i`.
* `Papers.«arxiv-2602.10721».isStoppingTime_levelVisitTime`,
  `Papers.«arxiv-2602.10721».isStoppingTime_attemptTime`,
  `Papers.«arxiv-2602.10721».measurable_retryCount`: stopping-time and measurability API.
* `Papers.«arxiv-2602.10721».IsORRW.rangeWaitTime_eq_one_add_sum_excursions_ae`:
  almost-sure pathwise identity `T_i = 1 + ∑_{j=0}^{Y_i - 1} (1 + τ_i^j)` (`\eqref{2.3}`).
* `Papers.«arxiv-2602.10721».IsORRW.hasLaw_retryCount`: `Y_i` follows `geometricMeasure` with
  success probability `1 / (1 + c)`.
* `Papers.«arxiv-2602.10721».IsORRW.condExp_excursionTime_pgf_on_attempt`,
  `Papers.«arxiv-2602.10721».IsORRW.excursionTime_pgf_on_attempt`: conditional and unconditional
  generating function `g_i(s)` of each excursion duration `τ_i^j` on `{j < Y_i}`.

## Source correspondence

* Section 2 (`(2.1)`, source label `\eqref{2.3}`, lines 205–218 of
  `Hu-Ma-Song-Wang-3-6-1.tex`):
  `levelVisitTime`, `attemptTime`, `excursionTime`, `retryCount`,
  `IsORRW.rangeWaitTime_eq_one_add_sum_excursions_ae`, `IsORRW.hasLaw_retryCount`,
  `IsORRW.condExp_excursionTime_pgf_on_attempt`, `IsORRW.excursionTime_pgf_on_attempt`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2602_10721

section Excursions

/-- Successive visit times `t_i^0, t_i^1, …` to `(i, i)` after `S_i`:
`t_i^0 = S_i` and `t_i^{j+1} = inf {n ≥ t_i^j + 1 : (X_n, R_n) = (i, i)}`. -/
noncomputable def levelVisitTime {Ω : Type*} (X : ℕ → Ω → ℕ) (i : ℕ) :
    ℕ → Ω → WithTop ℕ
  | 0, ω => rangeHitTime X i ω
  | j + 1, ω =>
    match levelVisitTime X i j ω with
    | Option.some t =>
      hittingAfter (fun n u ↦ (X n u, runningMax X n u)) {(i, i)} (t + 1) ω
    | Option.none => ⊤

/-- Definitional unfolding of `levelVisitTime` at `0`. -/
@[simp, grind =]
theorem levelVisitTime_zero {Ω : Type*} (X : ℕ → Ω → ℕ) (i : ℕ) (ω : Ω) :
    levelVisitTime X i 0 ω = rangeHitTime X i ω := by rfl

/-- Definitional unfolding of `levelVisitTime` at `j + 1`. -/
theorem levelVisitTime_succ_def {Ω : Type*} (X : ℕ → Ω → ℕ) (i j : ℕ) (ω : Ω) :
    levelVisitTime X i (j + 1) ω =
      match levelVisitTime X i j ω with
      | Option.some t =>
        hittingAfter (fun n u ↦ (X n u, runningMax X n u)) {(i, i)} (t + 1) ω
      | Option.none => ⊤ := by rfl

@[simp]
private lemma levelVisitTime_succ_coe {Ω : Type*} {X : ℕ → Ω → ℕ} {i j t : ℕ} {ω : Ω}
    (ht : levelVisitTime X i j ω = (t : WithTop ℕ)) :
    levelVisitTime X i (j + 1) ω =
      hittingAfter (fun n u ↦ (X n u, runningMax X n u)) {(i, i)} (t + 1) ω := by
  rw [levelVisitTime_succ_def, ht]; rfl

@[simp]
private lemma levelVisitTime_succ_top {Ω : Type*} {X : ℕ → Ω → ℕ} {i j : ℕ} {ω : Ω}
    (ht : levelVisitTime X i j ω = ⊤) :
    levelVisitTime X i (j + 1) ω = ⊤ := by
  rw [levelVisitTime_succ_def, ht]

/-- Time `σ_i^j = t_i^j + 1` immediately following the `(j + 1)`-th visit to `(i, i)`. -/
noncomputable def attemptTime {Ω : Type*} (X : ℕ → Ω → ℕ) (i j : ℕ) (ω : Ω) : WithTop ℕ :=
  match levelVisitTime X i j ω with
  | Option.some t => ((t + 1 : ℕ) : WithTop ℕ)
  | Option.none => ⊤

/-- Definitional unfolding of `attemptTime`. -/
theorem attemptTime_def {Ω : Type*} (X : ℕ → Ω → ℕ) (i j : ℕ) (ω : Ω) :
    attemptTime X i j ω =
      match levelVisitTime X i j ω with
      | Option.some t => ((t + 1 : ℕ) : WithTop ℕ)
      | Option.none => ⊤ := by rfl

@[simp]
private lemma attemptTime_coe {Ω : Type*} {X : ℕ → Ω → ℕ} {i j t : ℕ} {ω : Ω}
    (ht : levelVisitTime X i j ω = (t : WithTop ℕ)) :
    attemptTime X i j ω = ((t + 1 : ℕ) : WithTop ℕ) := by
  rw [attemptTime_def, ht]; rfl

@[simp]
private lemma attemptTime_top {Ω : Type*} {X : ℕ → Ω → ℕ} {i j : ℕ} {ω : Ω}
    (ht : levelVisitTime X i j ω = ⊤) :
    attemptTime X i j ω = ⊤ := by
  rw [attemptTime_def, ht]

/-- Excursion duration `τ_i^j` from time `t_i^j + 1` until `(X_n, R_n)` reaches `{(i, i),
(i + 1, i + 1)}` (matching `T_i = 1 + ∑_{j=1}^{Y_i} (1 + τ_i^j)` in `\eqref{2.3}`). -/
noncomputable def excursionTime {Ω : Type*} (X : ℕ → Ω → ℕ) (i j : ℕ) (ω : Ω) : WithTop ℕ :=
  match levelVisitTime X i j ω with
  | Option.some t =>
    match hittingAfter (fun n u ↦ (X n u, runningMax X n u)) {(i, i), (i + 1, i + 1)}
        (t + 1) ω with
    | Option.some r => ((r - (t + 1) : ℕ) : WithTop ℕ)
    | Option.none => ⊤
  | Option.none => ⊤

/-- Definitional unfolding of `excursionTime`. -/
theorem excursionTime_def {Ω : Type*} (X : ℕ → Ω → ℕ) (i j : ℕ) (ω : Ω) :
    excursionTime X i j ω =
      match levelVisitTime X i j ω with
      | Option.some t =>
        match hittingAfter (fun n u ↦ (X n u, runningMax X n u)) {(i, i), (i + 1, i + 1)}
            (t + 1) ω with
        | Option.some r => ((r - (t + 1) : ℕ) : WithTop ℕ)
        | Option.none => ⊤
      | Option.none => ⊤ := by rfl

/-- Number `Y_i` of returns to `(i, i)` in `[S_i + 1, S_{i+1})`, i.e., failures before first
reaching `i + 1` from `i`. -/
noncomputable def retryCount {Ω : Type*} (X : ℕ → Ω → ℕ) (i : ℕ) (ω : Ω) : ℕ :=
  match rangeHitTime X i ω, rangeHitTime X (i + 1) ω with
  | Option.some a, Option.some b =>
      ((Finset.Ico (a + 1) b).filter (fun n ↦ X n ω = i ∧ runningMax X n ω = i)).card
  | _, _ => 0

/-- Definitional unfolding of `retryCount`. -/
theorem retryCount_def {Ω : Type*} (X : ℕ → Ω → ℕ) (i : ℕ) (ω : Ω) :
    retryCount X i ω =
      match rangeHitTime X i ω, rangeHitTime X (i + 1) ω with
      | Option.some a, Option.some b =>
          ((Finset.Ico (a + 1) b).filter (fun n ↦ X n ω = i ∧ runningMax X n ω = i)).card
      | _, _ => 0 := by rfl

private lemma measurableSet_eq_top {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : Ω → α} (hf : Measurable f) (a : α) :
    MeasurableSet {ω | f ω = a} :=
  hf (measurableSet_singleton a)

private lemma IsStoppingTime.measurableSet_eq' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (t : ℕ) :
    MeasurableSet[ℱ t] {ω | τ ω = (t : WithTop ℕ)} := by
  have heq : {ω | τ ω = (t : WithTop ℕ)} =
      {ω | τ ω ≤ (t : WithTop ℕ)} \ ⋃ s ∈ Finset.range t, {ω | τ ω ≤ (s : WithTop ℕ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range, exists_prop,
      not_exists, not_and]
    cases h : τ ω with
    | top => simp
    | coe k =>
      change (k : WithTop ℕ) = (t : WithTop ℕ) ↔
        (k : WithTop ℕ) ≤ (t : WithTop ℕ) ∧ ∀ s < t, ¬(k : WithTop ℕ) ≤ (s : WithTop ℕ)
      rw [Nat.cast_inj]
      simp_rw [Nat.cast_le]
      constructor
      · rintro rfl; exact ⟨le_rfl, fun s hs ↦ Nat.not_le_of_gt hs⟩
      · rintro ⟨hkt, hnot⟩
        by_contra hne
        exact hnot k (Nat.lt_of_le_of_ne hkt hne) le_rfl
  rw [heq]
  refine (hτ.measurableSet_le t).diff ?_
  refine MeasurableSet.biUnion (Finset.countable_toSet (Finset.range t)) fun s hs ↦ ?_
  exact ℱ.mono (Nat.le_of_lt (Finset.mem_range.mp hs)) _ (hτ.measurableSet_le s)

private lemma IsStoppingTime.measurable' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    Measurable τ := by
  refine measurable_to_countable' fun a ↦ ?_
  cases a with
  | top =>
    have heq : τ ⁻¹' {⊤} = (⋃ n : ℕ, {ω | τ ω ≤ (n : WithTop ℕ)})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_exists]
      cases h : τ ω with
      | top => simp
      | coe k =>
        simp only [WithTop.coe_ne_top, false_iff, not_forall, not_not]
        exact ⟨k, le_rfl⟩
    rw [heq]
    exact (MeasurableSet.iUnion fun n ↦ ℱ.le n _ (hτ.measurableSet_le n)).compl
  | coe t =>
    exact ℱ.le t {ω | τ ω = (t : WithTop ℕ)} (IsStoppingTime.measurableSet_eq' hτ t)

/-- Each `levelVisitTime X i j` is an `ℱ`-stopping time whenever `X` is `ℱ`-adapted. -/
theorem isStoppingTime_levelVisitTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ} (hX : Adapted ℱ X) (i j : ℕ) :
    IsStoppingTime ℱ (levelVisitTime X i j) := by
  let Y : ℕ → Ω → ℕ × ℕ := fun n u ↦ (X n u, runningMax X n u)
  have hadaptY : Adapted ℱ Y := fun n ↦ (hX n).prodMk (adapted_runningMax hX n)
  induction j with
  | zero => simpa only [levelVisitTime] using isStoppingTime_rangeHitTime hX i
  | succ j ih =>
    intro n
    have heq : {ω | levelVisitTime X i (j + 1) ω ≤ (n : WithTop ℕ)} =
        ⋃ t ∈ Finset.range n,
          ({ω | levelVisitTime X i j ω = (t : WithTop ℕ)} ∩
            {ω | hittingAfter Y {(i, i)} (t + 1) ω ≤ (n : WithTop ℕ)}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range,
        exists_prop]
      constructor
      · intro hle
        cases ht : levelVisitTime X i j ω with
        | top =>
          rw [levelVisitTime_succ_top ht] at hle
          exact absurd hle (not_le_of_gt (WithTop.coe_lt_top n))
        | coe t =>
          rw [levelVisitTime_succ_coe ht] at hle
          have hge : ((t + 1 : ℕ) : WithTop ℕ) ≤ hittingAfter Y {(i, i)} (t + 1) ω :=
            le_hittingAfter ω
          have hle_coe : ((t + 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) := hge.trans hle
          have htn : t < n := by
            have hnat : t + 1 ≤ n := WithTop.coe_le_coe.mp hle_coe
            omega
          exact ⟨t, htn, rfl, hle⟩
      · rintro ⟨t, _, ht, hhit⟩
        rwa [levelVisitTime_succ_coe ht]
    change MeasurableSet[ℱ n] {ω | levelVisitTime X i (j + 1) ω ≤ (n : WithTop ℕ)}
    rw [heq]
    refine MeasurableSet.biUnion (Finset.countable_toSet (Finset.range n)) fun t ht ↦ ?_
    have htn : t ≤ n := Nat.le_of_lt (Finset.mem_range.mp ht)
    exact (ℱ.mono htn {ω | levelVisitTime X i j ω = (t : WithTop ℕ)}
      (IsStoppingTime.measurableSet_eq' ih t)).inter
      ((hadaptY.isStoppingTime_hittingAfter (measurableSet_singleton (i, i))).measurableSet_le n)

/-- Each `attemptTime X i j` is an `ℱ`-stopping time whenever `X` is `ℱ`-adapted. -/
theorem isStoppingTime_attemptTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ} (hX : Adapted ℱ X) (i j : ℕ) :
    IsStoppingTime ℱ (attemptTime X i j) := by
  intro n
  rcases n with _ | n
  · have hempty : {ω | attemptTime X i j ω ≤ ((0 : ℕ) : WithTop ℕ)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      cases ht : levelVisitTime X i j ω with
      | top =>
        rw [attemptTime_top ht]
        exact not_le_of_gt (WithTop.coe_lt_top 0)
      | coe t =>
        rw [attemptTime_coe ht]
        intro hle
        have hnat : t + 1 ≤ 0 := WithTop.coe_le_coe.mp hle
        omega
    change MeasurableSet[ℱ 0] {ω | attemptTime X i j ω ≤ ((0 : ℕ) : WithTop ℕ)}
    rw [hempty]
    exact @MeasurableSet.empty Ω (ℱ 0)
  · have heq : {ω | attemptTime X i j ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} =
        {ω | levelVisitTime X i j ω ≤ (n : WithTop ℕ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      cases ht : levelVisitTime X i j ω with
      | top => rw [attemptTime_top ht]; simp
      | coe t =>
        rw [attemptTime_coe ht]
        change ((t + 1 : ℕ) : WithTop ℕ) ≤ ((n + 1 : ℕ) : WithTop ℕ) ↔
          (t : WithTop ℕ) ≤ (n : WithTop ℕ)
        rw [Nat.cast_le, Nat.cast_le]
        omega
    change MeasurableSet[ℱ (n + 1)] {ω | attemptTime X i j ω ≤ ((n + 1 : ℕ) : WithTop ℕ)}
    rw [heq]
    exact ℱ.mono (Nat.le_succ n) _ ((isStoppingTime_levelVisitTime hX i j).measurableSet_le n)

/-- `retryCount X i` is measurable whenever `X` is `ℱ`-adapted. -/
theorem measurable_retryCount {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ} (hX : Adapted ℱ X) (i : ℕ) :
    Measurable (retryCount X i) := by
  have hXm : ∀ k, Measurable (X k) := fun k ↦ (hX k).mono (ℱ.le k) le_rfl
  have hRm : ∀ k, Measurable (runningMax X k) := fun k ↦
    (adapted_runningMax hX k).mono (ℱ.le k) le_rfl
  have hSi : Measurable (rangeHitTime X i) := (isStoppingTime_rangeHitTime hX i).measurable'
  have hSi1 : Measurable (rangeHitTime X (i + 1)) :=
    (isStoppingTime_rangeHitTime hX (i + 1)).measurable'
  let g : ℕ → ℕ → Ω → ℕ := fun a b ω ↦
    ((Finset.Ico (a + 1) b).filter (fun n ↦ X n ω = i ∧ runningMax X n ω = i)).card
  have hg : ∀ a b, Measurable (g a b) := fun a b ↦ by
    have hfun : g a b = fun ω ↦ ∑ n ∈ Finset.Ico (a + 1) b,
        (if X n ω = i ∧ runningMax X n ω = i then 1 else 0) := by
      ext ω
      dsimp only [g]
      rw [Finset.card_filter]
    rw [hfun]
    refine Finset.measurable_sum _ fun n _ ↦ ?_
    exact measurable_const.ite
      ((measurableSet_eq_top (hXm n) i).inter (measurableSet_eq_top (hRm n) i))
      measurable_const
  refine measurable_to_countable' fun m ↦ ?_
  have heq : retryCount X i ⁻¹' {m} =
      (({ω | rangeHitTime X i ω = ⊤} ∪ {ω | rangeHitTime X (i + 1) ω = ⊤}) ∩
          {ω | (0 : ℕ) = m}) ∪
        ⋃ a : ℕ, ⋃ b : ℕ,
          ({ω | rangeHitTime X i ω = (a : WithTop ℕ)} ∩
            {ω | rangeHitTime X (i + 1) ω = (b : WithTop ℕ)} ∩
            {ω | g a b ω = m}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iUnion, Set.mem_ofPred_eq]
    cases ha : rangeHitTime X i ω with
    | top =>
      rw [retryCount_def, ha]
      constructor
      · intro h; exact Or.inl ⟨Or.inl rfl, h⟩
      · rintro (⟨_, h⟩ | ⟨a', b', ⟨ha', _⟩, _⟩)
        · exact h
        · exact absurd ha' WithTop.top_ne_coe
    | coe a =>
      cases hb : rangeHitTime X (i + 1) ω with
      | top =>
        rw [retryCount_def, ha, hb]
        constructor
        · intro h; exact Or.inl ⟨Or.inr rfl, h⟩
        · rintro (⟨_, h⟩ | ⟨a', b', ⟨_, hb'⟩, _⟩)
          · exact h
          · exact absurd hb' WithTop.top_ne_coe
      | coe b =>
        rw [retryCount_def, ha, hb]
        constructor
        · intro h; exact Or.inr ⟨a, b, ⟨rfl, rfl⟩, h⟩
        · rintro (⟨h1 | h1, _⟩ | ⟨a', b', ⟨ha', hb'⟩, h⟩)
          · exact absurd h1 WithTop.coe_ne_top
          · exact absurd h1 WithTop.coe_ne_top
          · obtain rfl := WithTop.coe_inj.mp ha'
            obtain rfl := WithTop.coe_inj.mp hb'
            exact h
  rw [heq]
  have hm0 : MeasurableSet {ω : Ω | (0 : ℕ) = m} := by
    by_cases hm : (0 : ℕ) = m <;> simp [hm]
  refine (((hSi (measurableSet_singleton ⊤)).union (hSi1 (measurableSet_singleton ⊤))).inter
    hm0).union ?_
  refine MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦ ?_
  exact ((hSi (measurableSet_singleton (a : WithTop ℕ))).inter
    (hSi1 (measurableSet_singleton (b : WithTop ℕ)))).inter
    ((hg a b) (measurableSet_singleton m))

private def ORRWPathGood {Ω : Type*} (X : ℕ → Ω → ℕ) (ω : Ω) : Prop :=
  X 0 ω = 0 ∧
    (∀ m, (X (m + 1) ω : ℤ) = (X m ω : ℤ) + 1 ∨ (X (m + 1) ω : ℤ) = (X m ω : ℤ) - 1) ∧
    (∀ m, X m ω = 0 → X (m + 1) ω = 1) ∧
    (∀ m, runningMax X (m + 1) ω = runningMax X m ω ∨
      runningMax X (m + 1) ω = runningMax X m ω + 1)

private lemma IsORRW.ae_pathGood {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hX : IsORRW c P ℱ X) :
    ∀ᵐ ω ∂P, ORRWPathGood X ω :=
  ((isORRW_def c P ℱ X).mp hX).2.1.and ((ae_all_iff.mpr hX.ae_step).and
    ((ae_all_iff.mpr hX.ae_step_zero).and (ae_all_iff.mpr hX.ae_runningMax_step)))

private lemma pathGood_state_at_rangeHitTime {Ω : Type*} {X : ℕ → Ω → ℕ} {ω : Ω}
    (hω : ORRWPathGood X ω) {i a : ℕ} (hi : 1 ≤ i) (ha : rangeHitTime X i ω = (a : WithTop ℕ)) :
    1 ≤ a ∧ X a ω = i ∧ runningMax X a ω = i := by
  have ha_pos : 1 ≤ a := by
    by_contra h0_neg
    have ha0 : a = 0 := by omega
    have hm := hittingAfter_mem_set_of_ne_top (u := runningMax X) (s := {i}) (n := 0) (ω := ω)
      (by rw [← rangeHitTime_def, ha]; exact WithTop.coe_ne_top)
    have huntop : (hittingAfter (runningMax X) {i} 0 ω).untopA = 0 := by
      rw [← rangeHitTime_def, ha, ha0]; rfl
    rw [huntop, Set.mem_singleton_iff, runningMax_zero, hω.1] at hm
    omega
  have hmem : runningMax X a ω = i := by
    have hm := hittingAfter_mem_set_of_ne_top (u := runningMax X) (s := {i}) (n := 0) (ω := ω)
      (by rw [← rangeHitTime_def, ha]; exact WithTop.coe_ne_top)
    have huntop : (hittingAfter (runningMax X) {i} 0 ω).untopA = a := by
      rw [← rangeHitTime_def, ha]; rfl
    rwa [huntop] at hm
  have hlt : runningMax X (a - 1) ω ≠ i := by
    refine notMem_of_lt_hittingAfter (u := runningMax X) (s := {i}) (n := 0)
      (k := a - 1) (ω := ω) ?_ (Nat.zero_le _)
    rw [← rangeHitTime_def, ha]
    exact WithTop.coe_lt_coe.mpr (Nat.sub_lt ha_pos Nat.zero_lt_one)
  have hstepR := hω.2.2.2 (a - 1)
  rw [Nat.sub_add_cancel ha_pos, hmem] at hstepR
  have hprev : runningMax X (a - 1) ω = i - 1 := by omega
  have hXeq : X a ω = i := by
    have hsucc := runningMax_succ X (a - 1) ω
    rw [Nat.sub_add_cancel ha_pos, hmem, hprev] at hsucc
    omega
  exact ⟨ha_pos, hXeq, hmem⟩

private lemma pathGood_visit_setup {Ω : Type*} {X : ℕ → Ω → ℕ} {ω : Ω}
    (hω : ORRWPathGood X ω) {i a b : ℕ}
    (hle_i1 : ∀ n : ℕ, rangeHitTime X (i + 1) ω ≤ (n : WithTop ℕ) ↔ i + 1 ≤ runningMax X n ω)
    (hi : 1 ≤ i) (ha : rangeHitTime X i ω = (a : WithTop ℕ))
    (hb : rangeHitTime X (i + 1) ω = (b : WithTop ℕ)) :
    a < b ∧ (b - 1) ∈ (Finset.Ico a b).filter (fun n ↦ X n ω = i ∧ runningMax X n ω = i) ∧
      (∀ n : ℕ, b ≤ n → i + 1 ≤ runningMax X n ω) ∧
      (∀ n : ℕ, a ≤ n → n < b → runningMax X n ω = i) := by
  have hsa := pathGood_state_at_rangeHitTime hω hi ha
  have hsb := pathGood_state_at_rangeHitTime hω (by omega) hb
  have hab : a < b := by
    by_contra hba
    have hmono := runningMax_mono X ω (Nat.le_of_not_lt hba)
    dsimp only at hmono; rw [hsa.2.2, hsb.2.2] at hmono; omega
  have hR_ge : ∀ n : ℕ, b ≤ n → i + 1 ≤ runningMax X n ω := fun n hbn ↦ by
    have hmono := runningMax_mono X ω hbn
    dsimp only at hmono; rw [hsb.2.2] at hmono; exact hmono
  have hR_mid : ∀ n : ℕ, a ≤ n → n < b → runningMax X n ω = i := fun n han hnb ↦ by
    have h1 : i ≤ runningMax X n ω := by
      have hmono := runningMax_mono X ω han
      dsimp only at hmono; rw [hsa.2.2] at hmono; exact hmono
    have h2 : ¬(i + 1 ≤ runningMax X n ω) := by
      intro hge
      have hle' : rangeHitTime X (i + 1) ω ≤ (n : WithTop ℕ) := (hle_i1 n).mpr hge
      rw [hb] at hle'
      have hbn' : b ≤ n := WithTop.coe_le_coe.mp hle'
      omega
    omega
  have hRbm1 : runningMax X (b - 1) ω = i := hR_mid (b - 1) (by omega) (by omega)
  have hXbm1 : X (b - 1) ω = i := by
    have hstepX := hω.2.1 (b - 1)
    rw [Nat.sub_add_cancel hsb.1, hsb.2.1] at hstepX
    have hleR : X (b - 1) ω ≤ runningMax X (b - 1) ω := le_runningMax X (le_rfl : b - 1 ≤ b - 1) ω
    omega
  refine ⟨hab, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hXbm1, hRbm1⟩,
    hR_ge, hR_mid⟩

private lemma sorted_visit_list_spec {Ω : Type*} {X : ℕ → Ω → ℕ} {ω : Ω}
    (hω : ORRWPathGood X ω) {i a b : ℕ}
    (hle_i1 : ∀ n : ℕ, rangeHitTime X (i + 1) ω ≤ (n : WithTop ℕ) ↔ i + 1 ≤ runningMax X n ω)
    (hi : 1 ≤ i) (ha : rangeHitTime X i ω = (a : WithTop ℕ))
    (hb : rangeHitTime X (i + 1) ω = (b : WithTop ℕ)) :
    let S := (Finset.Ico a b).filter (fun n ↦ X n ω = i ∧ runningMax X n ω = i)
    let L := S.sort (· ≤ ·)
    L.length = 1 + retryCount X i ω ∧
      (∀ j (hj : j < L.length), levelVisitTime X i j ω = ((L[j] : ℕ) : WithTop ℕ)) ∧
      (∀ j, L.length ≤ j → levelVisitTime X i j ω = ⊤) ∧
      (∀ (hL : 0 < L.length), L[0] = a) ∧
      (∀ (hL : retryCount X i ω < L.length), L[retryCount X i ω] = b - 1) ∧
      (∀ j (hj : j < retryCount X i ω),
        1 + excursionTime X i j ω =
          ((L[j + 1]'(by
              have hlen_pre : L.length = 1 + retryCount X i ω := by
                have hS_pre : S = insert a
                    ((Finset.Ico (a + 1) b).filter (fun n ↦ X n ω = i ∧ runningMax X n ω = i)) := by
                  ext n; simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
                  constructor
                  · rintro ⟨⟨han, hnb⟩, hn⟩
                    rcases eq_or_lt_of_le han with rfl | hlt
                    · exact Or.inl rfl
                    · exact Or.inr ⟨⟨hlt, hnb⟩, hn⟩
                  · rintro (rfl | ⟨⟨hlt, hnb⟩, hn⟩)
                    · exact ⟨⟨le_rfl, (pathGood_visit_setup hω hle_i1 hi ha hb).1⟩,
                        (pathGood_state_at_rangeHitTime hω hi ha).2⟩
                    · exact ⟨⟨Nat.le_of_lt hlt, hnb⟩, hn⟩
                have ha_n : a ∉ (Finset.Ico (a + 1) b).filter
                    (fun n ↦ X n ω = i ∧ runningMax X n ω = i) := by
                  simp only [Finset.mem_filter, Finset.mem_Ico]; omega
                rw [Finset.length_sort, hS_pre, Finset.card_insert_of_notMem ha_n, retryCount_def,
                  ha, hb]
                change _ = 1 + ((Finset.Ico (a + 1) b).filter
                  (fun n ↦ X n ω = i ∧ runningMax X n ω = i)).card
                rw [add_comm]
              omega) -
            L[j]'(by
              have hlen_pre : L.length = 1 + retryCount X i ω := by
                have hS_pre : S = insert a
                    ((Finset.Ico (a + 1) b).filter (fun n ↦ X n ω = i ∧ runningMax X n ω = i)) := by
                  ext n; simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
                  constructor
                  · rintro ⟨⟨han, hnb⟩, hn⟩
                    rcases eq_or_lt_of_le han with rfl | hlt
                    · exact Or.inl rfl
                    · exact Or.inr ⟨⟨hlt, hnb⟩, hn⟩
                  · rintro (rfl | ⟨⟨hlt, hnb⟩, hn⟩)
                    · exact ⟨⟨le_rfl, (pathGood_visit_setup hω hle_i1 hi ha hb).1⟩,
                        (pathGood_state_at_rangeHitTime hω hi ha).2⟩
                    · exact ⟨⟨Nat.le_of_lt hlt, hnb⟩, hn⟩
                have ha_n : a ∉ (Finset.Ico (a + 1) b).filter
                    (fun n ↦ X n ω = i ∧ runningMax X n ω = i) := by
                  simp only [Finset.mem_filter, Finset.mem_Ico]; omega
                rw [Finset.length_sort, hS_pre, Finset.card_insert_of_notMem ha_n, retryCount_def,
                  ha, hb]
                change _ = 1 + ((Finset.Ico (a + 1) b).filter
                  (fun n ↦ X n ω = i ∧ runningMax X n ω = i)).card
                rw [add_comm]
              omega) : ℕ) : WithTop ℕ)) ∧
      (∀ j (hj : j < retryCount X i ω),
        X (L[j]'(by
            have hlen_pre : L.length = 1 + retryCount X i ω := by
              have hS_pre : S = insert a
                  ((Finset.Ico (a + 1) b).filter (fun n ↦ X n ω = i ∧ runningMax X n ω = i)) := by
                ext n; simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
                constructor
                · rintro ⟨⟨han, hnb⟩, hn⟩
                  rcases eq_or_lt_of_le han with rfl | hlt
                  · exact Or.inl rfl
                  · exact Or.inr ⟨⟨hlt, hnb⟩, hn⟩
                · rintro (rfl | ⟨⟨hlt, hnb⟩, hn⟩)
                  · exact ⟨⟨le_rfl, (pathGood_visit_setup hω hle_i1 hi ha hb).1⟩,
                      (pathGood_state_at_rangeHitTime hω hi ha).2⟩
                  · exact ⟨⟨Nat.le_of_lt hlt, hnb⟩, hn⟩
              have ha_n : a ∉ (Finset.Ico (a + 1) b).filter
                  (fun n ↦ X n ω = i ∧ runningMax X n ω = i) := by
                simp only [Finset.mem_filter, Finset.mem_Ico]; omega
              rw [Finset.length_sort, hS_pre, Finset.card_insert_of_notMem ha_n, retryCount_def,
                ha, hb]
              change _ = 1 + ((Finset.Ico (a + 1) b).filter
                (fun n ↦ X n ω = i ∧ runningMax X n ω = i)).card
              rw [add_comm]
            omega) + 1) ω = i - 1 ∧
        runningMax X (L[j]'(by
            have hlen_pre : L.length = 1 + retryCount X i ω := by
              have hS_pre : S = insert a
                  ((Finset.Ico (a + 1) b).filter (fun n ↦ X n ω = i ∧ runningMax X n ω = i)) := by
                ext n; simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
                constructor
                · rintro ⟨⟨han, hnb⟩, hn⟩
                  rcases eq_or_lt_of_le han with rfl | hlt
                  · exact Or.inl rfl
                  · exact Or.inr ⟨⟨hlt, hnb⟩, hn⟩
                · rintro (rfl | ⟨⟨hlt, hnb⟩, hn⟩)
                  · exact ⟨⟨le_rfl, (pathGood_visit_setup hω hle_i1 hi ha hb).1⟩,
                      (pathGood_state_at_rangeHitTime hω hi ha).2⟩
                  · exact ⟨⟨Nat.le_of_lt hlt, hnb⟩, hn⟩
              have ha_n : a ∉ (Finset.Ico (a + 1) b).filter
                  (fun n ↦ X n ω = i ∧ runningMax X n ω = i) := by
                simp only [Finset.mem_filter, Finset.mem_Ico]; omega
              rw [Finset.length_sort, hS_pre, Finset.card_insert_of_notMem ha_n, retryCount_def,
                ha, hb]
              change _ = 1 + ((Finset.Ico (a + 1) b).filter
                (fun n ↦ X n ω = i ∧ runningMax X n ω = i)).card
              rw [add_comm]
            omega) + 1) ω = i) := by
  have hsa := pathGood_state_at_rangeHitTime hω hi ha
  have hset := pathGood_visit_setup hω hle_i1 hi ha hb
  obtain ⟨hab, hbm1_mem, hR_ge, hR_mid⟩ := hset
  let S := (Finset.Ico a b).filter (fun n ↦ X n ω = i ∧ runningMax X n ω = i)
  let L := S.sort (· ≤ ·)
  have ha_mem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hab⟩, hsa.2⟩
  have hS_eq : S = insert a
      ((Finset.Ico (a + 1) b).filter (fun n ↦ X n ω = i ∧ runningMax X n ω = i)) := by
    ext n
    simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨han, hnb⟩, hn⟩
      rcases eq_or_lt_of_le han with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hlt, hnb⟩, hn⟩
    · rintro (rfl | ⟨⟨hlt, hnb⟩, hn⟩)
      · exact ⟨⟨le_rfl, hab⟩, hsa.2⟩
      · exact ⟨⟨Nat.le_of_lt hlt, hnb⟩, hn⟩
  have ha_notMem : a ∉
      (Finset.Ico (a + 1) b).filter (fun n ↦ X n ω = i ∧ runningMax X n ω = i) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  have hlen : L.length = 1 + retryCount X i ω := by
    rw [Finset.length_sort, hS_eq, Finset.card_insert_of_notMem ha_notMem, retryCount_def, ha, hb]
    change _ = 1 +
      ((Finset.Ico (a + 1) b).filter (fun n ↦ X n ω = i ∧ runningMax X n ω = i)).card
    rw [add_comm]
  have hmono_L : StrictMono (fun k : Fin L.length ↦ L[k.1]) := by
    intro u v huv
    have huv' : u.1 < v.1 := huv
    exact (List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·)) u.1 v.1 u.2 v.2 huv').lt_of_ne
      ((S.sort_nodup (· ≤ ·)).getElem_inj_iff.ne.mpr (Nat.ne_of_lt huv'))
  have hmem_L : ∀ n, n ∈ L ↔ n ∈ S := fun n ↦ Finset.mem_sort _
  have hL0 : ∀ hL : 0 < L.length, L[0] = a := fun hL ↦ by
    have h0_mem : L[0] ∈ S := (hmem_L _).mp (List.getElem_mem hL)
    obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.mp ((hmem_L a).mpr ha_mem)
    have ha_le : a ≤ L[0] := (Finset.mem_Ico.mp (Finset.mem_filter.mp h0_mem).1).1
    have h0_le_k : L[0] ≤ L[k] :=
      hmono_L.monotone (show (⟨0, hL⟩ : Fin L.length) ≤ ⟨k, hk⟩ by simp)
    omega
  have hL_last : ∀ hL : retryCount X i ω < L.length, L[retryCount X i ω] = b - 1 := fun hL ↦ by
    have hm_mem : L[retryCount X i ω] ∈ S := (hmem_L _).mp (List.getElem_mem hL)
    obtain ⟨k, hk, hkb⟩ := List.mem_iff_getElem.mp ((hmem_L (b - 1)).mpr hbm1_mem)
    have hle_bm1 : L[retryCount X i ω] ≤ b - 1 := by
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm_mem).1).2; omega
    have hk_le : k ≤ retryCount X i ω := by
      have hlt_len : k < L.length := hk
      rw [hlen] at hlt_len
      omega
    have hbm1_le : L[k] ≤ L[retryCount X i ω] :=
      hmono_L.monotone (show (⟨k, hk⟩ : Fin L.length) ≤ ⟨retryCount X i ω, hL⟩ by simp [hk_le])
    omega
  have hvisit : ∀ j (hj : j < L.length), levelVisitTime X i j ω = ((L[j] : ℕ) : WithTop ℕ) := by
    intro j
    induction j with
    | zero =>
      intro h0_lt
      rw [levelVisitTime_zero, ha, hL0 h0_lt]
    | succ j ih =>
      intro hj1
      have hj : j < L.length := Nat.lt_of_succ_lt hj1
      rw [levelVisitTime_succ_coe (ih hj)]
      have hlt : L[j] < L[j + 1] :=
        hmono_L (show (⟨j, hj⟩ : Fin L.length) < ⟨j + 1, hj1⟩ by simp)
      have hfilt := (Finset.mem_filter.mp ((hmem_L _).mp (List.getElem_mem hj1))).2
      have hmem1 : (X (L[j + 1]) ω, runningMax X (L[j + 1]) ω) ∈ ({(i, i)} : Set (ℕ × ℕ)) :=
        Prod.ext hfilt.1 hfilt.2
      refine le_antisymm (hittingAfter_le_of_mem hlt hmem1) ?_
      by_contra hlt_hit
      push Not at hlt_hit
      obtain ⟨m, ⟨hm1, hm2⟩, hmem⟩ := hittingAfter_lt_iff.mp hlt_hit
      have hm_lt : m < L[j + 1] := hm2
      have hmS : m ∈ S := by
        have hLt_b : L[j + 1] < b :=
          (Finset.mem_Ico.mp (Finset.mem_filter.mp ((hmem_L _).mp (List.getElem_mem hj1))).1).2
        have ha_le : a ≤ L[j] :=
          (Finset.mem_Ico.mp (Finset.mem_filter.mp ((hmem_L _).mp (List.getElem_mem hj))).1).1
        rw [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hm_lt.trans hLt_b⟩, hmem⟩
      obtain ⟨k, hk, hkm⟩ := List.mem_iff_getElem.mp ((hmem_L m).mpr hmS)
      rcases Nat.lt_trichotomy k (j + 1) with hkj | rfl | hjk
      · have hle_j : k ≤ j := Nat.lt_succ_iff.mp hkj
        have : L[k] ≤ L[j] :=
          hmono_L.monotone (show (⟨k, hk⟩ : Fin L.length) ≤ ⟨j, hj⟩ by simp [hle_j])
        omega
      · omega
      · have : L[j + 1] ≤ L[k] :=
          hmono_L.monotone (show (⟨j + 1, hj1⟩ : Fin L.length) ≤ ⟨k, hk⟩ by simp [hjk.le])
        omega
  have htop : ∀ j, L.length ≤ j → levelVisitTime X i j ω = ⊤ := by
    intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    clear hj
    induction d with
    | zero =>
      rw [add_zero]
      have hlast_idx : retryCount X i ω < L.length := by rw [hlen]; omega
      have hprev := hvisit (retryCount X i ω) hlast_idx
      rw [show L.length = retryCount X i ω + 1 by rw [hlen]; ring,
        levelVisitTime_succ_coe hprev,
        hL_last hlast_idx, Nat.sub_add_cancel (by omega : 1 ≤ b)]
      refine hittingAfter_eq_top_iff.mpr fun m hm hmem ↦ ?_
      rw [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      have := hR_ge m hm
      omega
    | succ d ih =>
      rw [← add_assoc, levelVisitTime_succ_top ih]
  have hexc : ∀ j (hj : j < retryCount X i ω),
      1 + excursionTime X i j ω = ((L[j + 1]'(by omega) - L[j]'(by omega) : ℕ) : WithTop ℕ) := by
    intro j hj
    have hj_len : j < L.length := by rw [hlen]; omega
    have hj1_len : j + 1 < L.length := by rw [hlen]; omega
    have hlt : L[j] < L[j + 1] :=
      hmono_L (show (⟨j, hj_len⟩ : Fin L.length) < ⟨j + 1, hj1_len⟩ by simp)
    have hLt_b : L[j + 1] < b :=
      (Finset.mem_Ico.mp (Finset.mem_filter.mp ((hmem_L _).mp (List.getElem_mem hj1_len))).1).2
    have ha_le : a ≤ L[j] :=
      (Finset.mem_Ico.mp (Finset.mem_filter.mp ((hmem_L _).mp (List.getElem_mem hj_len))).1).1
    have hfilt := (Finset.mem_filter.mp ((hmem_L _).mp (List.getElem_mem hj1_len))).2
    have hmem1 : (X (L[j + 1]) ω, runningMax X (L[j + 1]) ω) ∈
        ({(i, i), (i + 1, i + 1)} : Set (ℕ × ℕ)) :=
      Or.inl (Prod.ext hfilt.1 hfilt.2)
    have hhit : hittingAfter (fun n u ↦ (X n u, runningMax X n u))
        {(i, i), (i + 1, i + 1)} (L[j] + 1) ω = ((L[j + 1] : ℕ) : WithTop ℕ) := by
      refine le_antisymm (hittingAfter_le_of_mem hlt hmem1) ?_
      by_contra hlt_hit
      push Not at hlt_hit
      obtain ⟨m, ⟨hm1, hm2⟩, hmem⟩ := hittingAfter_lt_iff.mp hlt_hit
      have hm_lt : m < L[j + 1] := hm2
      rcases hmem with hmem | hmem
      · rw [Prod.mk.injEq] at hmem
        have hmS : m ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hm_lt.trans hLt_b⟩, hmem⟩
        obtain ⟨k, hk, hkm⟩ := List.mem_iff_getElem.mp ((hmem_L m).mpr hmS)
        rcases Nat.lt_trichotomy k (j + 1) with hkj | rfl | hjk
        · have : L[k] ≤ L[j] :=
            hmono_L.monotone (show (⟨k, hk⟩ : Fin L.length) ≤ ⟨j, hj_len⟩ by
              simp [Nat.lt_succ_iff.mp hkj])
          omega
        · omega
        · have : L[j + 1] ≤ L[k] :=
            hmono_L.monotone (show (⟨j + 1, hj1_len⟩ : Fin L.length) ≤ ⟨k, hk⟩ by simp [hjk.le])
          omega
      · rw [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        have := hR_mid m (by omega) (hm_lt.trans hLt_b)
        omega
    rw [excursionTime_def, hvisit j hj_len]
    change 1 + (match hittingAfter (fun n u ↦ (X n u, runningMax X n u))
        {(i, i), (i + 1, i + 1)} (L[j] + 1) ω with
      | Option.some r => ((r - (L[j] + 1) : ℕ) : WithTop ℕ)
      | Option.none => ⊤) = _
    rw [hhit]
    change ((1 : ℕ) : WithTop ℕ) + ((L[j + 1] - (L[j] + 1) : ℕ) : WithTop ℕ) =
      ((L[j + 1] - L[j] : ℕ) : WithTop ℕ)
    norm_cast
    omega
  have hnext : ∀ j (hj : j < retryCount X i ω),
      X (L[j]'(by omega) + 1) ω = i - 1 ∧ runningMax X (L[j]'(by omega) + 1) ω = i := by
    intro j hj
    have hj_len : j < L.length := by rw [hlen]; omega
    have hj1_len : j + 1 < L.length := by rw [hlen]; omega
    have hlt : L[j] < L[j + 1] :=
      hmono_L (show (⟨j, hj_len⟩ : Fin L.length) < ⟨j + 1, hj1_len⟩ by simp)
    have hLt_b : L[j + 1] < b :=
      (Finset.mem_Ico.mp (Finset.mem_filter.mp ((hmem_L _).mp (List.getElem_mem hj1_len))).1).2
    have ha_le : a ≤ L[j] :=
      (Finset.mem_Ico.mp (Finset.mem_filter.mp ((hmem_L _).mp (List.getElem_mem hj_len))).1).1
    have hR : runningMax X (L[j] + 1) ω = i := hR_mid (L[j] + 1) (by omega) (by omega)
    have hX_j : X (L[j]) ω = i :=
      (Finset.mem_filter.mp ((hmem_L _).mp (List.getElem_mem hj_len))).2.1
    have hstepX := hω.2.1 (L[j])
    rw [hX_j] at hstepX
    have hleR : X (L[j] + 1) ω ≤ i := hR ▸ le_runningMax X (le_rfl : L[j] + 1 ≤ L[j] + 1) ω
    have hnot_eq : X (L[j] + 1) ω ≠ i := by
      intro heq
      have hmemS : L[j] + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, heq, hR⟩
      obtain ⟨k, hk, hkm⟩ := List.mem_iff_getElem.mp ((hmem_L (L[j] + 1)).mpr hmemS)
      rcases Nat.lt_trichotomy k j with hkj | rfl | hjk
      · have hle_kj : L[k] ≤ L[j] :=
          hmono_L.monotone (show (⟨k, hk⟩ : Fin L.length) ≤ ⟨j, hj_len⟩ by simp [hkj.le])
        omega
      · omega
      · have hle_k : j + 1 ≤ k := hjk
        have hle_j1k : L[j + 1] ≤ L[k] :=
          hmono_L.monotone (show (⟨j + 1, hj1_len⟩ : Fin L.length) ≤ ⟨k, hk⟩ by simp [hle_k])
        omega
    exact ⟨by omega, hR⟩
  exact ⟨hlen, hvisit, htop, hL0, hL_last, hexc, hnext⟩

private lemma IsORRW.ae_visit_context {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) (i : ℕ) :
    ∀ᵐ ω ∂P, ORRWPathGood X ω ∧
      (∀ n : ℕ, rangeHitTime X (i + 1) ω ≤ (n : WithTop ℕ) ↔ i + 1 ≤ runningMax X n ω) ∧
      rangeHitTime X i ω ≠ ⊤ ∧ rangeHitTime X (i + 1) ω ≠ ⊤ :=
  hX.ae_pathGood.and
    ((ae_all_iff.mpr fun n ↦ hX.rangeHitTime_le_iff_le_runningMax_ae (i + 1) n).and
      ((hX.rangeHitTime_ne_top_ae hc i).and (hX.rangeHitTime_ne_top_ae hc (i + 1))))

/-- **Excursion decomposition of waiting time (`\eqref{2.3}`)**: for `0 < c` and `1 ≤ i`,
`T_i = 1 + ∑_{j=0}^{Y_i - 1} (1 + τ_i^j)` almost surely. -/
theorem IsORRW.rangeWaitTime_eq_one_add_sum_excursions_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) {i : ℕ} (hi : 1 ≤ i) :
    ∀ᵐ ω ∂P, rangeWaitTime X i ω =
      1 + ∑ j ∈ Finset.range (retryCount X i ω), (1 + excursionTime X i j ω) := by
  filter_upwards [hX.ae_visit_context hc i] with ω ⟨hω, hle_i1, ha_ne, hb_ne⟩
  cases ha : rangeHitTime X i ω with
  | top => exact absurd ha ha_ne
  | coe a =>
    cases hb : rangeHitTime X (i + 1) ω with
    | top => exact absurd hb hb_ne
    | coe b =>
      have hspec := sorted_visit_list_spec hω hle_i1 hi ha hb
      obtain ⟨hlen, _, _, hL0, hL_last, hexc, _⟩ := hspec
      let S := (Finset.Ico a b).filter (fun n ↦ X n ω = i ∧ runningMax X n ω = i)
      let L := S.sort (· ≤ ·)
      have hab : a < b := (pathGood_visit_setup hω hle_i1 hi ha hb).1
      have hmono_L : StrictMono (fun k : Fin L.length ↦ L[k.1]) := by
        intro u v huv
        have huv' : u.1 < v.1 := huv
        exact (List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·)) u.1 v.1 u.2 v.2 huv').lt_of_ne
          ((S.sort_nodup (· ≤ ·)).getElem_inj_iff.ne.mpr (Nat.ne_of_lt huv'))
      have htel : ∀ k (hk : k ≤ retryCount X i ω),
          1 + ∑ j ∈ Finset.range k, (1 + excursionTime X i j ω) =
            ((L[k]'(by have hlen' : L.length = 1 + retryCount X i ω := hlen; omega) + 1 - a : ℕ) :
              WithTop ℕ) := by
        intro k hk
        induction k with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, add_zero]
          have hk0 : 0 < L.length := by
            have h1 : 1 ≤ L.length := by rw [hlen]; exact Nat.le_add_right 1 _
            exact h1
          rw [hL0 hk0]
          change ((1 : ℕ) : WithTop ℕ) = ((a + 1 - a : ℕ) : WithTop ℕ)
          norm_cast; omega
        | succ k ih =>
          have hk' : k < retryCount X i ω := hk
          rw [Finset.sum_range_succ, ← add_assoc, ih hk'.le, hexc k hk']
          have hkL : k < L.length := by
            have hlen' : L.length = 1 + retryCount X i ω := hlen
            omega
          have hk1L : k + 1 < L.length := by
            have hlen' : L.length = 1 + retryCount X i ω := hlen
            omega
          have ha_le : a ≤ L[k] :=
            (Finset.mem_Ico.mp (Finset.mem_filter.mp
              ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hkL))).1).1
          have hle_next : L[k] ≤ L[k + 1] :=
            hmono_L.monotone (show (⟨k, hkL⟩ : Fin L.length) ≤ ⟨k + 1, hk1L⟩ by simp)
          change ((L[k] + 1 - a : ℕ) : WithTop ℕ) +
              ((L[k + 1] - L[k] : ℕ) : WithTop ℕ) =
            ((L[k + 1] + 1 - a : ℕ) : WithTop ℕ)
          norm_cast; omega
      have hfin := htel (retryCount X i ω) le_rfl
      have hlast_idx : retryCount X i ω < L.length := by
        have hlen' : L.length = 1 + retryCount X i ω := hlen
        omega
      rw [hL_last hlast_idx, Nat.sub_add_cancel (by omega : 1 ≤ b)] at hfin
      rw [hfin, rangeWaitTime_def, ha, hb]

private lemma markovChainKernel_real_eval_one {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] (x y : S) :
    (κ.markovChainKernel x).real {w : ℕ → S | w 1 = y} = (κ x).real {y} := by
  rw [Kernel.markovChainKernel_apply, measureReal_def, measureReal_def,
    Measure.markovChainLaw_setOf_apply_eq_comp, pow_one, Measure.dirac_bind κ.measurable]

/-- **Geometric retry law (`\eqref{2.3}`)**: for `0 < c` and `1 ≤ i`, the retry count `Y_i`
follows `geometricMeasure (orrwStepProb c)`, i.e., `ℙ(Y_i = j) = (c / (1 + c))^j / (1 + c)`. -/
theorem IsORRW.hasLaw_retryCount {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) {i : ℕ} (hi : 1 ≤ i) :
    HasLaw (retryCount X i) (geometricMeasure (orrwStepProb c)) P := by
  have hadapt : Adapted ℱ X := ((isORRW_def c P ℱ X).mp hX).1
  have hmc : IsMarkovChain ℱ (fun n ω ↦ (X n ω, runningMax X n ω)) (orrwPairKernel c) P :=
    ((isORRW_def c P ℱ X).mp hX).2.2
  refine ⟨(measurable_retryCount hadapt i).aemeasurable, ?_⟩
  let p : unitInterval := orrwStepProb c
  have hp0 : p ≠ 0 := orrwStepProb_ne_zero c
  let Y : ℕ → Ω → ℕ × ℕ := fun n u ↦ (X n u, runningMax X n u)
  have hB1 : MeasurableSet ({w : ℕ → ℕ × ℕ | w 1 = (i + 1, i + 1)}) :=
    (measurableSet_singleton (i + 1, i + 1)).preimage (measurable_pi_apply 1)
  have hstep : ∀ j : ℕ,
      P.real {ω | retryCount X i ω = j} = (p : ℝ) * P.real {ω | j ≤ retryCount X i ω} := by
    intro j
    let τ := levelVisitTime X i j
    have hτ : IsStoppingTime ℱ τ := isStoppingTime_levelVisitTime hadapt i j
    have hrc_meas : Measurable (retryCount X i) := measurable_retryCount hadapt i
    have hset_eq : ({ω | retryCount X i ω = j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P]
        ({ω | τ ω ≠ ⊤} ∩ stoppedValue (processShift Y) τ ⁻¹'
          {w : ℕ → ℕ × ℕ | w 1 = (i + 1, i + 1)}).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hX.ae_visit_context hc i] with ω ⟨hω, hle_i1, ha_ne, hb_ne⟩
      cases ha : rangeHitTime X i ω with
      | top => exact absurd ha ha_ne
      | coe a =>
        cases hb : rangeHitTime X (i + 1) ω with
        | top => exact absurd hb hb_ne
        | coe b =>
          have hsb := pathGood_state_at_rangeHitTime hω (by omega) hb
          have hset := pathGood_visit_setup hω hle_i1 hi ha hb
          have hspec := sorted_visit_list_spec hω hle_i1 hi ha hb
          obtain ⟨hlen, hvisit, htop, _, hL_last, _, _⟩ := hspec
          let S := (Finset.Ico a b).filter (fun n ↦ X n ω = i ∧ runningMax X n ω = i)
          let L := S.sort (· ≤ ·)
          have hiff : retryCount X i ω = j ↔
              τ ω ≠ ⊤ ∧ (stoppedValue (processShift Y) τ ω) 1 = (i + 1, i + 1) := by
            by_cases hj : j < L.length
            · have hvt := hvisit j hj
              have hτne : τ ω ≠ ⊤ := by dsimp [τ]; rw [hvt]; exact WithTop.coe_ne_top
              have hshift1 : (stoppedValue (processShift Y) τ ω) 1 = Y (L[j] + 1) ω := by
                let t := L[j]
                have hvt' : τ ω = (t : WithTop ℕ) := hvt
                rw [stoppedValue_of_eq hvt', processShift_apply]
                rfl
              constructor
              · intro hrc
                refine ⟨hτne, ?_⟩
                rw [hshift1]
                have hLj : L[j] = b - 1 := by
                  subst hrc; exact hL_last (by omega)
                rw [hLj, Nat.sub_add_cancel hsb.1]
                exact Prod.ext hsb.2.1 hsb.2.2
              · rintro ⟨_, h1⟩
                rw [hshift1] at h1
                have hR1 : runningMax X (L[j] + 1) ω = i + 1 := congrArg Prod.snd h1
                have ha_le : a ≤ L[j] :=
                  (Finset.mem_Ico.mp (Finset.mem_filter.mp
                    ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj))).1).1
                have hLt_b : L[j] < b :=
                  (Finset.mem_Ico.mp (Finset.mem_filter.mp
                    ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj))).1).2
                have hb_eq : L[j] + 1 = b := by
                  by_contra hne
                  have hmid := hset.2.2.2 (L[j] + 1) (by omega) (by omega)
                  omega
                have hLj : L[j] = b - 1 := by omega
                have hlast_idx : retryCount X i ω < L.length := by
                  have hlen' : L.length = 1 + retryCount X i ω := hlen
                  omega
                have hEqL : L[j] = L[retryCount X i ω] := by rw [hLj, hL_last hlast_idx]
                exact ((S.sort_nodup (· ≤ ·)).getElem_inj_iff.mp hEqL).symm
            · have hle : L.length ≤ j := Nat.le_of_not_lt hj
              have hτtop : τ ω = ⊤ := htop j hle
              constructor
              · intro hrc
                have hlen' : L.length = 1 + retryCount X i ω := hlen
                omega
              · rintro ⟨hτne, _⟩; exact absurd hτtop hτne
          by_cases hmem : retryCount X i ω = j
          · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem)]
          · rw [Set.indicator_of_notMem hmem,
              Set.indicator_of_notMem (fun h ↦ hmem (hiff.mpr h))]
    have hrhs_eq : {ω | τ ω ≠ ⊤}.indicator
          (fun ω ↦ ((orrwPairKernel c).markovChainKernel (stoppedValue Y τ ω)).real
            {w : ℕ → ℕ × ℕ | w 1 = (i + 1, i + 1)}) =ᵐ[P]
        {ω | j ≤ retryCount X i ω}.indicator (fun _ ↦ (p : ℝ)) := by
      filter_upwards [hX.ae_visit_context hc i] with ω ⟨hω, hle_i1, ha_ne, hb_ne⟩
      cases ha : rangeHitTime X i ω with
      | top => exact absurd ha ha_ne
      | coe a =>
        cases hb : rangeHitTime X (i + 1) ω with
        | top => exact absurd hb hb_ne
        | coe b =>
          have hspec := sorted_visit_list_spec hω hle_i1 hi ha hb
          obtain ⟨hlen, hvisit, htop, _, _, _, _⟩ := hspec
          let S := (Finset.Ico a b).filter (fun n ↦ X n ω = i ∧ runningMax X n ω = i)
          let L := S.sort (· ≤ ·)
          by_cases hj : j ≤ retryCount X i ω
          · have hjL : j < L.length := by
              have hlen' : L.length = 1 + retryCount X i ω := hlen
              omega
            have hvt := hvisit j hjL
            have hτne : τ ω ≠ ⊤ := by dsimp [τ]; rw [hvt]; exact WithTop.coe_ne_top
            have hmemS : L[j] ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hjL)
            have hYτ : stoppedValue Y τ ω = (i, i) := by
              dsimp [τ]; rw [stoppedValue_of_eq hvt]
              exact Prod.ext (Finset.mem_filter.mp hmemS).2.1 (Finset.mem_filter.mp hmemS).2.2
            rw [Set.indicator_of_mem hτne, Set.indicator_of_mem hj, hYτ,
              markovChainKernel_real_eval_one,
              orrwPairKernel_apply_singleton_diag_add c (Nat.lt_of_lt_of_le Nat.zero_lt_one hi)]
          · have hjL : L.length ≤ j := by
              have hlen' : L.length = 1 + retryCount X i ω := hlen
              omega
            have hτtop : τ ω = ⊤ := htop j hjL
            rw [Set.indicator_of_notMem (not_not.mpr hτtop), Set.indicator_of_notMem hj]
    have hce := hmc.condExp_indicator_stoppedValue_processShift hτ hB1
    have hce_int : ∫ ω, ({ω | τ ω ≠ ⊤} ∩ stoppedValue (processShift Y) τ ⁻¹'
          {w : ℕ → ℕ × ℕ | w 1 = (i + 1, i + 1)}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω, {ω | j ≤ retryCount X i ω}.indicator (fun _ ↦ (p : ℝ)) ω ∂P := by
      rw [← integral_condExp hτ.measurableSpace_le, integral_congr_ae hce,
        integral_congr_ae hrhs_eq]
    have hlhs_int : P.real {ω | retryCount X i ω = j} =
        ∫ ω, ({ω | retryCount X i ω = j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      change P.real (retryCount X i ⁻¹' {j}) =
        ∫ ω, (retryCount X i ⁻¹' {j}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P
      exact (integral_indicator_one (hrc_meas (measurableSet_singleton j))).symm
    have hrhs_int : (p : ℝ) * P.real {ω | j ≤ retryCount X i ω} =
        ∫ ω, ({ω | j ≤ retryCount X i ω} : Set Ω).indicator (fun _ ↦ (p : ℝ)) ω ∂P := by
      change (p : ℝ) * P.real (retryCount X i ⁻¹' Set.Ici j) =
        ∫ ω, (retryCount X i ⁻¹' Set.Ici j).indicator (fun _ ↦ (p : ℝ)) ω ∂P
      rw [integral_indicator_const (p : ℝ) (hrc_meas measurableSet_Ici), smul_eq_mul, mul_comm]
    rw [hlhs_int, hrhs_int, integral_congr_ae hset_eq, hce_int]
  have htail : ∀ j : ℕ, P.real {ω | j ≤ retryCount X i ω} = (1 - (p : ℝ)) ^ j := by
    intro j
    induction j with
    | zero =>
      simp only [Nat.zero_le, Set.ofPred_true, probReal_univ, pow_zero]
    | succ j ih =>
      have hrc_meas : Measurable (retryCount X i) := measurable_retryCount hadapt i
      have hsplit : {ω | j ≤ retryCount X i ω} =
          {ω | retryCount X i ω = j} ∪ {ω | j + 1 ≤ retryCount X i ω} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
      have hdisj : Disjoint {ω | retryCount X i ω = j} {ω | j + 1 ≤ retryCount X i ω} :=
        Set.disjoint_left.mpr fun ω h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega
      have hunion := measureReal_union (μ := P) hdisj (hrc_meas measurableSet_Ici)
      rw [← hsplit, ih, hstep j, ih] at hunion
      have hsub : P.real {ω | j + 1 ≤ retryCount X i ω} =
          (1 - (p : ℝ)) ^ j - (p : ℝ) * (1 - (p : ℝ)) ^ j := by linarith
      rw [hsub, pow_succ']; ring
  refine ext_iff_measureReal_singleton.mpr fun j ↦ ?_
  have hrc_meas : Measurable (retryCount X i) := measurable_retryCount hadapt i
  rw [map_measureReal_apply hrc_meas (measurableSet_singleton j),
    geometricMeasure_real_singleton hp0 j]
  change P.real {ω | retryCount X i ω = j} = _
  rw [hstep j, htail j, mul_comm]

private lemma orrwPairKernel_hitBeforeGenFun_excursion_eq {c : ℝ} {i : ℕ} (hi : 1 ≤ i)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {x : ℕ} (hx : x ≤ i) :
    (orrwPairKernel c).hitBeforeGenFun {(i, i), (i + 1, i + 1)} ∅ (x, i) s =
      reflectedWalkGenFun 0 (i : ℤ) (x : ℤ) s := by
  have hsabs : |s| < 1 := abs_lt.mpr ⟨by linarith, hs1⟩
  let B : Set (ℕ × ℕ) := {(i, i), (i + 1, i + 1)}
  let U : ℕ → ℝ := fun z ↦ (orrwPairKernel c).hitBeforeGenFun B ∅ (z, i) s
  have hUi : U i = 1 := by
    change (orrwPairKernel c).hitBeforeGenFun B ∅ (i, i) s = 1
    exact (orrwPairKernel c).hitBeforeGenFun_of_mem_left
      MeasurableSet.of_discrete MeasurableSet.empty (Set.mem_insert (i, i) {(i + 1, i + 1)}) s
  have hU0 : U 0 = s * U 1 := by
    have hnot : (0, i) ∉ B ∪ ∅ := by
      simp only [B, Set.union_empty, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      omega
    have h := (orrwPairKernel c).hitBeforeGenFun_eq_mul_integral
      MeasurableSet.of_discrete MeasurableSet.empty hnot hsabs
    rwa [integral_orrwPairKernel_zero, show max i 1 = i by omega] at h
  have hU_rec : ∀ z : ℕ, 0 < z → z < i → U z = (s / 2) * U (z + 1) + (s / 2) * U (z - 1) := by
    intro z hz0 hzi
    have hnot : (z, i) ∉ B ∪ ∅ := by
      simp only [B, Set.union_empty, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      omega
    have h := (orrwPairKernel c).hitBeforeGenFun_eq_mul_integral
      MeasurableSet.of_discrete MeasurableSet.empty hnot hsabs
    rw [integral_orrwPairKernel_of_pos_lt c hz0 hzi] at h
    dsimp only [U]; linarith
  let w : ℤ → ℝ := fun z ↦ U z.toNat
  have hwi : w (i : ℤ) = 1 := by dsimp only [w]; rw [Int.toNat_natCast, hUi]
  have hw0 : w (-0) = s * w (-0 + 1) := by
    dsimp only [w]
    rw [neg_zero, zero_add, Int.toNat_zero, show (1 : ℤ).toNat = 1 by rfl, hU0]
  have hw_rec : ∀ z : ℤ, -0 < z → z < (i : ℤ) →
      w z = (s / 2) * w (z + 1) + (s / 2) * w (z - 1) := by
    intro z hz0 hzi
    rw [neg_zero] at hz0
    lift z to ℕ using hz0.le with k
    have hk0 : 0 < k := by omega
    have hki : k < i := Int.ofNat_lt.mp hzi
    have hp1 : (k + 1 : ℤ).toNat = k + 1 := by omega
    have hm1 : (k - 1 : ℤ).toNat = k - 1 := by omega
    dsimp only [w]; rw [Int.toNat_natCast, hp1, hm1, hU_rec k hk0 hki]
  have hw_eq := eq_reflectedWalkGenFun_of_recurrence (a := 0) (b := (i : ℤ)) (by omega)
    hs0 hs1 hwi hw0 hw_rec (x : ℤ) (by omega) (by omega)
  dsimp only [w] at hw_eq
  rwa [Int.toNat_natCast] at hw_eq

private lemma integral_hitTimePow_hitBeforeGenFun {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {B : Set S} (hB : MeasurableSet B) (x : S)
    {s : ℝ} (hs : |s| < 1) :
    ∫ w, hitTimePow s (hittingAfter (fun k u ↦ u k) B 0 w)
        ∂markovChainLaw (Measure.dirac x) κ =
      κ.hitBeforeGenFun B ∅ x s := by
  let μ := markovChainLaw (Measure.dirac x) κ
  have hpow : ∀ n : ℕ,
      {w : ℕ → S | hittingAfter (fun k u ↦ u k) B 0 w = (n : WithTop ℕ)} =
        hitBeforeAtEvent B ∅ n := fun n ↦ by
    ext w
    simp only [Set.mem_ofPred_eq, hitBeforeAtEvent_def, Set.union_empty]
    refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
    have hm := hittingAfter_mem_set_of_ne_top (u := fun k (u : ℕ → S) ↦ u k) (s := B) (n := 0)
      (ω := w) (by simp [h])
    have huntop : (hittingAfter (fun k (u : ℕ → S) ↦ u k) B 0 w).untopA = n := by rw [h]; rfl
    rwa [huntop] at hm
  have hint_fn : ∀ w : ℕ → S,
      hitTimePow s (hittingAfter (fun k u ↦ u k) B 0 w) =
        ∑' n : ℕ, (hitBeforeAtEvent B ∅ n).indicator (fun _ ↦ s ^ n) w := fun w ↦ by
    cases h : hittingAfter (fun k u ↦ u k) B 0 w with
    | top =>
      have hn : ∀ n : ℕ, w ∉ hitBeforeAtEvent B ∅ n := fun n hw ↦ by
        have hw' : w ∈ {w : ℕ → S | hittingAfter (fun k u ↦ u k) B 0 w = (n : WithTop ℕ)} :=
          (hpow n).symm ▸ hw
        exact WithTop.top_ne_coe (h.symm.trans hw')
      simp only [hitTimePow_top]
      symm
      exact (tsum_eq_single 0 fun n _ ↦ Set.indicator_of_notMem (hn n) _).trans
        (Set.indicator_of_notMem (hn 0) _)
    | coe m =>
      have hm : w ∈ hitBeforeAtEvent B ∅ m := (hpow m) ▸ h
      have huniq : ∀ n : ℕ, n ≠ m → w ∉ hitBeforeAtEvent B ∅ n := fun n hnm hn ↦ by
        have hn' : w ∈ {w : ℕ → S | hittingAfter (fun k u ↦ u k) B 0 w = (n : WithTop ℕ)} :=
          (hpow n).symm ▸ hn
        exact hnm (WithTop.coe_inj.mp (hn'.symm.trans h))
      change hitTimePow s (m : WithTop ℕ) = _
      rw [hitTimePow_coe, tsum_eq_single m]
      · exact (Set.indicator_of_mem hm (fun _ ↦ s ^ m)).symm
      · intro n hnm; exact Set.indicator_of_notMem (huniq n hnm) _
  have hsum_norm : ∑' n : ℕ, ∫⁻ w, ‖(hitBeforeAtEvent B ∅ n).indicator (fun _ ↦ s ^ n) w‖ₑ ∂μ ≠
      ⊤ := by
    have hle : ∀ n : ℕ,
        ∫⁻ w, ‖(hitBeforeAtEvent B ∅ n).indicator (fun _ ↦ s ^ n) w‖ₑ ∂μ ≤
          ENNReal.ofReal (|s| ^ n) := fun n ↦ by
      calc ∫⁻ w, ‖(hitBeforeAtEvent B ∅ n).indicator (fun _ ↦ s ^ n) w‖ₑ ∂μ
          ≤ ∫⁻ _, ENNReal.ofReal (|s| ^ n) ∂μ := lintegral_mono fun w ↦ by
            by_cases hw : w ∈ hitBeforeAtEvent B ∅ n
            · simp [Set.indicator_of_mem hw, Real.eNorm_eq_ofReal_abs]
            · simp [Set.indicator_of_notMem hw]
        _ = ENNReal.ofReal (|s| ^ n) := by simp
    refine ne_of_lt ((tsum_le_tsum hle).trans_lt ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg (abs_nonneg s) _)
      (summable_geometric_of_lt_one (abs_nonneg s) hs)]
    exact ENNReal.ofReal_lt_top
  have hmeas_ind : ∀ n : ℕ,
      AEStronglyMeasurable (fun w ↦ (hitBeforeAtEvent B ∅ n).indicator (fun _ ↦ s ^ n) w) μ :=
    fun n ↦ (stronglyMeasurable_const.indicator
      (measurableSet_hitBeforeAtEvent hB MeasurableSet.empty n)).aestronglyMeasurable
  calc ∫ w, hitTimePow s (hittingAfter (fun k u ↦ u k) B 0 w) ∂μ
      = ∫ w, ∑' n : ℕ, (hitBeforeAtEvent B ∅ n).indicator (fun _ ↦ s ^ n) w ∂μ :=
        integral_congr_ae (Eventually.of_forall hint_fn)
    _ = ∑' n : ℕ, ∫ w, (hitBeforeAtEvent B ∅ n).indicator (fun _ ↦ s ^ n) w ∂μ :=
        integral_tsum hmeas_ind hsum_norm
    _ = ∑' n : ℕ, κ.hitBeforeAtProb B ∅ x n * s ^ n := tsum_congr fun n ↦ by
        rw [integral_indicator_const _ (measurableSet_hitBeforeAtEvent hB MeasurableSet.empty n),
          smul_eq_mul, Kernel.hitBeforeAtProb_def]
    _ = κ.hitBeforeGenFun B ∅ x s := (κ.hitBeforeGenFun_def B ∅ x s).symm

private lemma hittingAfter_processShift_eq {Ω S : Type*} (Y : ℕ → Ω → S) (B : Set S)
    (n : ℕ) (ω : Ω) :
    (match hittingAfter Y B n ω with
      | Option.some r => ((r - n : ℕ) : WithTop ℕ)
      | Option.none => ⊤) =
      hittingAfter (fun k u ↦ u k) B 0 (processShift Y n ω) := by
  cases hhit : hittingAfter (fun k u ↦ u k) B 0 (processShift Y n ω) with
  | top =>
    have hY : hittingAfter Y B n ω = ⊤ := by
      refine hittingAfter_eq_top_iff.mpr fun m hm hmem ↦ ?_
      have hmem' : (processShift Y n ω) (m - n) ∈ B := by
        simpa only [processShift_apply, Nat.add_sub_cancel' hm] using hmem
      have hle := hittingAfter_le_of_mem (u := fun k (u : ℕ → S) ↦ u k) (s := B) (n := 0)
        (i := m - n) (Nat.zero_le _) hmem'
      rw [hhit] at hle
      exact WithTop.top_ne_coe (le_antisymm le_top hle).symm
    rw [hY]
  | coe k =>
    have hk_mem : Y (n + k) ω ∈ B := by
      have hm := hittingAfter_mem_set_of_ne_top (u := fun m (u : ℕ → S) ↦ u m) (s := B) (n := 0)
        (ω := processShift Y n ω) (by rw [hhit]; exact WithTop.coe_ne_top)
      have huntop : (hittingAfter (fun m u ↦ u m) B 0 (processShift Y n ω)).untopA = k := by
        rw [hhit]; rfl
      rwa [huntop, processShift_apply] at hm
    have hY : hittingAfter Y B n ω = ((n + k : ℕ) : WithTop ℕ) := by
      refine le_antisymm (hittingAfter_le_of_mem (Nat.le_add_right n k) hk_mem) ?_
      by_contra hlt_hit
      push Not at hlt_hit
      obtain ⟨m, ⟨hm1, hm2⟩, hmem⟩ := hittingAfter_lt_iff.mp hlt_hit
      have hm_lt : m - n < k := by
        have hm2' : m < n + k := hm2
        omega
      have hnot := notMem_of_lt_hittingAfter (u := fun m (u : ℕ → S) ↦ u m) (s := B) (n := 0)
        (k := m - n) (ω := processShift Y n ω) (by rw [hhit, WithTop.coe_lt_coe]; exact hm_lt)
        (Nat.zero_le _)
      rw [processShift_apply, Nat.add_sub_cancel' hm1] at hnot
      exact hnot hmem
    rw [hY]
    change ((n + k - n : ℕ) : WithTop ℕ) = ((k : ℕ) : WithTop ℕ)
    rw [Nat.add_sub_cancel_left]

/-- **Conditional excursion PGF (`\eqref{2.3}`, Lemma 3.3)**: for `0 < c`, `1 ≤ i`, `j : ℕ`,
and `0 < s < 1`, conditional on `(attemptTime X i j).measurableSpace`, on the attempt event
`{j < retryCount X i}` the PGF of `excursionTime X i j` equals `g_i(s)` almost surely. -/
theorem IsORRW.condExp_excursionTime_pgf_on_attempt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) {i : ℕ} (hi : 1 ≤ i) (j : ℕ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    P[{ω | j < retryCount X i ω}.indicator (fun ω ↦ hitTimePow s (excursionTime X i j ω))
        | (isStoppingTime_attemptTime ((isORRW_def c P ℱ X).mp hX).1 i j).measurableSpace] =ᵐ[P]
      {ω | j < retryCount X i ω}.indicator (fun _ ↦ gFun (i : ℝ) s) := by
  have hadapt : Adapted ℱ X := ((isORRW_def c P ℱ X).mp hX).1
  have hmc : IsMarkovChain ℱ (fun n ω ↦ (X n ω, runningMax X n ω)) (orrwPairKernel c) P :=
    ((isORRW_def c P ℱ X).mp hX).2.2
  let Y : ℕ → Ω → ℕ × ℕ := fun n u ↦ (X n u, runningMax X n u)
  let σ := attemptTime X i j
  let hσ : IsStoppingTime ℱ σ := isStoppingTime_attemptTime hadapt i j
  let B : Set (ℕ × ℕ) := {(i, i), (i + 1, i + 1)}
  let f : (ℕ → ℕ × ℕ) → ℝ := fun w ↦ hitTimePow s (hittingAfter (fun m u ↦ u m) B 0 w)
  have hf_meas : Measurable f := (measurable_of_countable (hitTimePow s)).comp
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
      MeasurableSet.of_discrete).measurable'
  have hfb : ∃ C : ℝ, ∀ w, ‖f w‖ ≤ C := ⟨1, fun w ↦ by
    rw [Real.norm_eq_abs]
    dsimp only [f]
    cases h : hittingAfter (fun m u ↦ u m) B 0 w with
    | top => simp only [hitTimePow_top, abs_zero]; norm_num
    | coe n =>
      change |hitTimePow s (n : WithTop ℕ)| ≤ 1
      rw [hitTimePow_coe, abs_of_nonneg (pow_nonneg hs0.le n)]
      exact pow_le_one₀ hs0.le hs1.le⟩
  let A : Set Ω := {ω | stoppedValue Y σ ω = (i - 1, i)}
  have hY_adapt : Adapted ℱ Y := fun n ↦ (hadapt n).prodMk (adapted_runningMax hadapt n)
  have hA_meas : MeasurableSet[hσ.measurableSpace] A :=
    (hY_adapt.measurable_stoppedValue hσ) (measurableSet_singleton (i - 1, i))
  have hAe_eq : ({ω | j < retryCount X i ω} : Set Ω) =ᵐ[P] A ∩ {ω | σ ω ≠ ⊤} := by
    have hnull : ∀ᵐ ω ∂P, (ω ∈ {ω | j < retryCount X i ω}) ↔ (ω ∈ A ∩ {ω | σ ω ≠ ⊤}) := by
      filter_upwards [hX.ae_visit_context hc i] with ω ⟨hpath, hle_i1, ha_ne, hb_ne⟩
      cases ha : rangeHitTime X i ω with
      | top => exact absurd ha ha_ne
      | coe a =>
        cases hb : rangeHitTime X (i + 1) ω with
        | top => exact absurd hb hb_ne
        | coe b =>
          have hsb := pathGood_state_at_rangeHitTime hpath (by omega) hb
          have hspec := sorted_visit_list_spec hpath hle_i1 hi ha hb
          obtain ⟨hlen, hvisit, htop, _, hL_last, _, hnext⟩ := hspec
          let S := (Finset.Ico a b).filter (fun n ↦ X n ω = i ∧ runningMax X n ω = i)
          let L := S.sort (· ≤ ·)
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, A]
          constructor
          · intro hj
            have hjL : j < L.length := by
              have hlen' : L.length = 1 + retryCount X i ω := hlen
              omega
            have hvt := hvisit j hjL
            have hσeq : σ ω = ((L[j] + 1 : ℕ) : WithTop ℕ) := attemptTime_coe hvt
            refine ⟨?_, by rw [hσeq]; exact WithTop.coe_ne_top⟩
            rw [stoppedValue_of_eq hσeq]
            exact Prod.ext (hnext j hj).1 (hnext j hj).2
          · rintro ⟨hstop, hσne⟩
            by_cases hj : j < L.length
            · have hvt := hvisit j hj
              have hσeq : σ ω = ((L[j] + 1 : ℕ) : WithTop ℕ) := attemptTime_coe hvt
              rw [stoppedValue_of_eq hσeq] at hstop
              by_contra hnot_lt
              have hj_eq : j = retryCount X i ω := by
                have hlen' : L.length = 1 + retryCount X i ω := hlen
                omega
              have hLj : L[j] = b - 1 := by
                subst hj_eq
                have hlen' : L.length = 1 + retryCount X i ω := hlen
                exact hL_last (by omega)
              rw [hLj, Nat.sub_add_cancel hsb.1] at hstop
              have hXeq : X b ω = i - 1 := congrArg Prod.fst hstop
              rw [hsb.2.1] at hXeq
              omega
            · have hle : L.length ≤ j := Nat.le_of_not_lt hj
              have hvt := htop j hle
              exact absurd (attemptTime_top hvt) hσne
    exact ae_iff.mpr (by simpa only [ae_iff, eq_iff_iff] using hnull)
  have hE_eq : ∀ᵐ ω ∂P, (ω ∈ {ω | j < retryCount X i ω}) ↔ (ω ∈ A ∩ {ω | σ ω ≠ ⊤}) := by
    filter_upwards [hAe_eq] with ω hω
    exact hω
  have hfn_eq : {ω | j < retryCount X i ω}.indicator
        (fun ω ↦ hitTimePow s (excursionTime X i j ω)) =ᵐ[P]
      A.indicator ({ω | σ ω ≠ ⊤}.indicator (fun ω ↦ f (stoppedValue (processShift Y) σ ω))) := by
    filter_upwards [hE_eq] with ω hiff
    by_cases hmem : j < retryCount X i ω
    · have hAσ : ω ∈ A ∩ {ω | σ ω ≠ ⊤} := hiff.mp hmem
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hAσ.1, Set.indicator_of_mem hAσ.2]
      cases hvt : levelVisitTime X i j ω with
      | top => exact absurd (attemptTime_top hvt) hAσ.2
      | coe t =>
        have hσeq : σ ω = ((t + 1 : ℕ) : WithTop ℕ) := attemptTime_coe hvt
        dsimp only [f]
        rw [excursionTime_def, hvt, stoppedValue_of_eq hσeq]
        change hitTimePow s
            (match hittingAfter Y B (t + 1) ω with
              | Option.some r => ((r - (t + 1) : ℕ) : WithTop ℕ)
              | Option.none => ⊤) =
          hitTimePow s (hittingAfter (fun m u ↦ u m) B 0 (processShift Y (t + 1) ω))
        rw [hittingAfter_processShift_eq Y B (t + 1) ω]
    · have hnot : ¬(ω ∈ A ∩ {ω | σ ω ≠ ⊤}) := fun h ↦ hmem (hiff.mpr h)
      rw [Set.indicator_of_notMem hmem]
      by_cases hA : ω ∈ A
      · have hσtop : ¬(σ ω ≠ ⊤) := fun hσne ↦ hnot ⟨hA, hσne⟩
        rw [Set.indicator_of_mem hA, Set.indicator_of_notMem hσtop]
      · rw [Set.indicator_of_notMem hA]
  have hrhs_eq : A.indicator ({ω | σ ω ≠ ⊤}.indicator
        (fun ω ↦ ∫ w, f w ∂(orrwPairKernel c).markovChainKernel (stoppedValue Y σ ω))) =ᵐ[P]
      {ω | j < retryCount X i ω}.indicator (fun _ ↦ gFun (i : ℝ) s) := by
    filter_upwards [hE_eq] with ω hiff
    by_cases hmem : j < retryCount X i ω
    · have hAσ : ω ∈ A ∩ {ω | σ ω ≠ ⊤} := hiff.mp hmem
      have hstop : stoppedValue Y σ ω = (i - 1, i) := hAσ.1
      rw [Set.indicator_of_mem hAσ.1, Set.indicator_of_mem hAσ.2, Set.indicator_of_mem hmem,
        hstop, Kernel.markovChainKernel_apply,
        integral_hitTimePow_hitBeforeGenFun (orrwPairKernel c) MeasurableSet.of_discrete (i - 1, i)
          (abs_lt.mpr ⟨by linarith, hs1⟩),
        orrwPairKernel_hitBeforeGenFun_excursion_eq hi hs0 hs1 (Nat.sub_le i 1),
        show ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 by omega,
        gFun_natCast_eq_reflectedWalkGenFun i hs0 hs1]
    · have hnot : ¬(ω ∈ A ∩ {ω | σ ω ≠ ⊤}) := fun h ↦ hmem (hiff.mpr h)
      rw [Set.indicator_of_notMem hmem (fun _ ↦ gFun (i : ℝ) s)]
      by_cases hA : ω ∈ A
      · have hσtop : ¬(σ ω ≠ ⊤) := fun hσne ↦ hnot ⟨hA, hσne⟩
        rw [Set.indicator_of_mem hA, Set.indicator_of_notMem hσtop]
      · rw [Set.indicator_of_notMem hA]
  have hce := hmc.condExp_stoppedValue_processShift_of_bounded hσ hf_meas hfb
  have hce_int : Integrable ({ω | σ ω ≠ ⊤}.indicator
      (fun ω ↦ f (stoppedValue (processShift Y) σ ω))) P := by
    refine Integrable.indicator ?_ ((hσ.measurable' (measurableSet_singleton ⊤)).compl)
    refine ⟨((hf_meas.comp (measurable_stoppedValue_of_countable
        (fun n ↦ measurable_processShift (fun _ ↦ hmc.adapted.measurable) (m := n))
        hσ.measurable')).aestronglyMeasurable), ?_⟩
    obtain ⟨C, hC⟩ := hfb
    exact .of_bounded (C := C) (Eventually.of_forall fun ω ↦ hC _)
  have hce_ind := condExp_indicator (m := hσ.measurableSpace) (m0 := mΩ) hce_int hA_meas
  have hce_A : A.indicator
      (P[{ω | σ ω ≠ ⊤}.indicator (fun ω ↦ f (stoppedValue (processShift Y) σ ω))
        | hσ.measurableSpace]) =ᵐ[P]
      A.indicator ({ω | σ ω ≠ ⊤}.indicator
        (fun ω ↦ ∫ w, f w ∂(orrwPairKernel c).markovChainKernel (stoppedValue Y σ ω))) := by
    filter_upwards [hce] with ω hω
    by_cases hA : ω ∈ A
    · simp only [Set.indicator_of_mem hA]; exact hω
    · simp only [Set.indicator_of_notMem hA]
  change P[{ω | j < retryCount X i ω}.indicator (fun ω ↦ hitTimePow s (excursionTime X i j ω))
      | hσ.measurableSpace] =ᵐ[P] _
  exact (condExp_congr_ae hfn_eq).trans (hce_ind.trans (hce_A.trans hrhs_eq))

/-- **Excursion generating function (`\eqref{2.3}`, Lemma 3.3)**: for `0 < c`, `1 ≤ i`,
`j : ℕ`, and `0 < s < 1`,
`∫ ω in {j < Y_i}, s^{τ_i^j} ∂P = (c / (1 + c))^{j + 1} * g_i(s)`. -/
theorem IsORRW.excursionTime_pgf_on_attempt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℕ}
    {c : ℝ} (hc : 0 < c) (hX : IsORRW c P ℱ X) {i : ℕ} (hi : 1 ≤ i) (j : ℕ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ ω in {ω | j < retryCount X i ω}, hitTimePow s (excursionTime X i j ω) ∂P =
      (1 - (orrwStepProb c : ℝ)) ^ (j + 1) * gFun (i : ℝ) s := by
  have hadapt : Adapted ℱ X := ((isORRW_def c P ℱ X).mp hX).1
  have hσ := isStoppingTime_attemptTime hadapt i j
  have hrc_meas : Measurable (retryCount X i) := measurable_retryCount hadapt i
  have hE_meas : MeasurableSet {ω | j < retryCount X i ω} := hrc_meas measurableSet_Ioi
  have hce := hX.condExp_excursionTime_pgf_on_attempt hc hi j hs0 hs1
  have hint : ∫ ω in {ω | j < retryCount X i ω}, hitTimePow s (excursionTime X i j ω) ∂P =
      ∫ ω, {ω | j < retryCount X i ω}.indicator
        (fun ω ↦ hitTimePow s (excursionTime X i j ω)) ω ∂P :=
    (integral_indicator hE_meas).symm
  rw [hint, ← integral_condExp hσ.measurableSpace_le, integral_congr_ae hce,
    integral_indicator_const (gFun (i : ℝ) s) hE_meas, smul_eq_mul]
  have hlaw := hX.hasLaw_retryCount hc hi
  have hprob : P.real {ω | j < retryCount X i ω} = (1 - (orrwStepProb c : ℝ)) ^ (j + 1) := by
    have hcompl : {ω | j < retryCount X i ω} = (retryCount X i ⁻¹' Set.Iic j)ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iic, not_le]
    rw [hcompl, measureReal_compl (hrc_meas measurableSet_Iic), probReal_univ,
      ← map_measureReal_apply hrc_meas measurableSet_Iic, hlaw.map_eq]
    have hIic : (geometricMeasure (orrwStepProb c)).real (Set.Iic j) =
        (geometricMeasure (orrwStepProb c)).real {k | k ≤ j} := rfl
    rw [hIic, geometricMeasure_real_Iic (orrwStepProb_ne_zero c) j]
    ring
  rw [hprob]

end Excursions

end Papers.arxiv_2602_10721
