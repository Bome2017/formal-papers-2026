module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Mendo, "Efficient estimation of
   relative risk, odds ratio and their logarithms for rare events", arXiv:2604.04278 (v2),
   https://arxiv.org/abs/2604.04278, DOI: https://doi.org/10.1007/s44199-026-00191-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2604_04278.EfficiencyAnalysis
public import Papers.arxiv_2604_04278.InnerOR

/-!
# Sequential Outer Estimation Procedure, Pair Counts, and Efficiency Functional

Given an infinite sequence of independent inner-loop outputs `(T₁, T₂, Y) : ℕ × ℕ × Bool`
distributed according to `innerMeasure k p₁ p₂`, this module formalizes under standard Lean
axioms (`arXiv:2604.04278v2`):

* the two sequential inverse-binomial-sampling (IBS) stopping stages `outerV₁` (consuming
  transformed outputs until `r + α` successes) and `outerV₂` (consuming subsequent transformed
  outputs until `r - α` failures), together with their exact prefix characterizations and
  measurability;
* the sequential estimator `outerEstimator` for relative risk, log relative risk, odds ratio, and
  log odds ratio;
* the cumulative population sample counts `outerU₁` and `outerU₂`, the required number of sample
  pairs `outerPairs = max outerU₁ outerU₂`, and the half-sum / half-difference identity;
* the sampling efficiency factor `samplingEffFactor` (`σ = E[U₁ + U₂] / (2 E[U])`) and the
  pair-sampling Cramér–Rao estimation efficiency `estimationEfficiency` (`η`).

## Main declarations

* `Papers.«arxiv-2604.04278».OuterSample`, `Papers.«arxiv-2604.04278».outerMeasure`.
* `Papers.«arxiv-2604.04278».ibsMatchCount`, `Papers.«arxiv-2604.04278».ibsStageHalts`,
  `Papers.«arxiv-2604.04278».ibsStageTrials`, `Papers.«arxiv-2604.04278».outerV₁`,
  `Papers.«arxiv-2604.04278».outerV₂`, `Papers.«arxiv-2604.04278».outerHalts`.
* `Papers.«arxiv-2604.04278».outerEstimator`.
* `Papers.«arxiv-2604.04278».outerU₁`, `Papers.«arxiv-2604.04278».outerU₂`,
  `Papers.«arxiv-2604.04278».outerPairs`, `Papers.«arxiv-2604.04278».max_eq_avg_add_abs_sub`.
* `Papers.«arxiv-2604.04278».samplingEffFactor`,
  `Papers.«arxiv-2604.04278».estimationEfficiency`.

## Source correspondence

* `\label{eq: vahparg RR OR}`, `\label{eq: vahparg LRR LOR}`, `\label{algo: outer}` —
  `Papers.«arxiv-2604.04278».outerMeasure`, `Papers.«arxiv-2604.04278».outerV₁`,
  `Papers.«arxiv-2604.04278».outerV₂`, `Papers.«arxiv-2604.04278».outerHalts`,
  `Papers.«arxiv-2604.04278».outerEstimator`.
* `\label{eq: vanoi max}`, `\label{eq: max suma dif abs}`, `\label{eq: sef}` —
  `Papers.«arxiv-2604.04278».outerU₁`, `Papers.«arxiv-2604.04278».outerU₂`,
  `Papers.«arxiv-2604.04278».outerPairs`, `Papers.«arxiv-2604.04278».max_eq_avg_add_abs_sub`,
  `Papers.«arxiv-2604.04278».samplingEffFactor`.
* `\label{eq: efic gen}` — `Papers.«arxiv-2604.04278».estimationEfficiency`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04278

open MeasureTheory ProbabilityTheory Real Set

/-! ### Outer probability space of independent inner-loop runs -/

/-- Sample space of an infinite sequence of inner probability transformation runs
`(T_{1,j}, T_{2,j}, Y_j)`. -/
abbrev OuterSample : Type := ℕ → ℕ × ℕ × Bool

/-- Product probability measure governing independent executions of `innerMeasure k p₁ p₂`. -/
def outerMeasure (k : EstimatorKind) (p₁ p₂ : ℝ) : Measure OuterSample :=
  Measure.infinitePi (fun _ : ℕ ↦ innerMeasure k p₁ p₂)

theorem outerMeasure_def (k : EstimatorKind) (p₁ p₂ : ℝ) :
    outerMeasure k p₁ p₂ = Measure.infinitePi (fun _ : ℕ ↦ innerMeasure k p₁ p₂) := by rfl

/-- `outerMeasure k p₁ p₂` is unconditionally a probability measure. -/
instance isProbabilityMeasure_outerMeasure (k : EstimatorKind) (p₁ p₂ : ℝ) :
    IsProbabilityMeasure (outerMeasure k p₁ p₂) := by
  rw [outerMeasure_def]
  infer_instance

/-- The `j`-th transformed Bernoulli output `Y_j` on `OuterSample`. -/
def outerYSeq (ω : OuterSample) (j : ℕ) : Bool := (ω j).2.2

theorem outerYSeq_def : outerYSeq = fun ω j ↦ (ω j).2.2 := by rfl

@[simp, grind =]
theorem outerYSeq_apply (ω : OuterSample) (j : ℕ) : outerYSeq ω j = (ω j).2.2 := by rfl

theorem measurable_outerYSeq (j : ℕ) : Measurable (fun ω : OuterSample ↦ outerYSeq ω j) := by
  have h : (fun ω : OuterSample ↦ outerYSeq ω j) = fun ω ↦ (ω j).2.2 := by rfl
  rw [h]
  exact Measurable.of_discrete.comp (Measurable.of_discrete.comp (measurable_pi_apply j))

/-! ### Inverse-binomial-sampling stopping stages -/

/-- Number of occurrences of `target` among the first `n` elements of `y : ℕ → Bool`. -/
def ibsMatchCount (target : Bool) (y : ℕ → Bool) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun j ↦ y j = target)).card

theorem ibsMatchCount_def (target : Bool) (y : ℕ → Bool) (n : ℕ) :
    ibsMatchCount target y n = ((Finset.range n).filter (fun j ↦ y j = target)).card := by rfl

@[simp, grind =]
theorem ibsMatchCount_zero (target : Bool) (y : ℕ → Bool) :
    ibsMatchCount target y 0 = 0 := by rfl

theorem ibsMatchCount_succ (target : Bool) (y : ℕ → Bool) (n : ℕ) :
    ibsMatchCount target y (n + 1) =
      ibsMatchCount target y n + if y n = target then 1 else 0 := by
  rw [ibsMatchCount_def, ibsMatchCount_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp), add_comm]
  · simp

theorem ibsMatchCount_mono (target : Bool) (y : ℕ → Bool) :
    Monotone (ibsMatchCount target y) := by
  intro a b hab
  rw [ibsMatchCount_def, ibsMatchCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))

theorem ibsMatchCount_le (target : Bool) (y : ℕ → Bool) (n : ℕ) :
    ibsMatchCount target y n ≤ n := by
  simpa [ibsMatchCount_def] using
    Finset.card_filter_le (Finset.range n) (fun j ↦ y j = target)

theorem measurable_ibsMatchCount (target : Bool) (n : ℕ) :
    Measurable (fun y : ℕ → Bool ↦ ibsMatchCount target y n) := by
  induction n with
  | zero => simp [ibsMatchCount_zero]
  | succ n ih =>
    have h : (fun y : ℕ → Bool ↦ ibsMatchCount target y (n + 1)) =
        fun y ↦ ibsMatchCount target y n + if y n = target then 1 else 0 := by
      funext y; exact ibsMatchCount_succ target y n
    rw [h]
    exact ih.add ((Measurable.of_discrete (f := fun b : Bool ↦ if b = target then 1 else 0)).comp
      (measurable_pi_apply n))

/-- Whether an inverse-binomial-sampling stage seeking `m` occurrences of `target` halts. -/
def ibsStageHalts (target : Bool) (m : ℕ) (y : ℕ → Bool) : Prop :=
  ∃ v : ℕ, 1 ≤ v ∧ ibsMatchCount target y v = m

theorem ibsStageHalts_def (target : Bool) (m : ℕ) (y : ℕ → Bool) :
    ibsStageHalts target m y = ∃ v : ℕ, 1 ≤ v ∧ ibsMatchCount target y v = m := by rfl

/-- Number of trials consumed by an IBS stage seeking `m` occurrences of `target`, totalized to
`m` if the stage does not halt. -/
def ibsStageTrials (target : Bool) (m : ℕ) (y : ℕ → Bool) : ℕ :=
  max m (sInf {v : ℕ | 1 ≤ v ∧ ibsMatchCount target y v = m})

theorem ibsStageTrials_def (target : Bool) (m : ℕ) (y : ℕ → Bool) :
    ibsStageTrials target m y =
      max m (sInf {v : ℕ | 1 ≤ v ∧ ibsMatchCount target y v = m}) := by rfl

/-- Pointwise lower bound `m ≤ ibsStageTrials target m y`. -/
theorem le_ibsStageTrials (target : Bool) (m : ℕ) (y : ℕ → Bool) :
    m ≤ ibsStageTrials target m y :=
  le_max_left _ _

theorem ibsStageTrials_of_not_halts {target : Bool} {m : ℕ} {y : ℕ → Bool}
    (h : ¬ ibsStageHalts target m y) : ibsStageTrials target m y = m := by
  have hempty : {v : ℕ | 1 ≤ v ∧ ibsMatchCount target y v = m} = ∅ := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hv ↦ h ⟨v, hv⟩
  rw [ibsStageTrials_def, hempty, Nat.sInf_empty, Nat.max_zero]

/-- Exact prefix characterization of `ibsStageHalts` and `ibsStageTrials = v` for `1 ≤ m`. -/
theorem ibsStageHalts_and_trials_eq_iff {target : Bool} {m v : ℕ} (hm : 1 ≤ m)
    (y : ℕ → Bool) :
    (ibsStageHalts target m y ∧ ibsStageTrials target m y = v) ↔
      (1 ≤ v ∧ ibsMatchCount target y (v - 1) = m - 1 ∧ y (v - 1) = target) := by
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ ibsMatchCount target y k = m}
  constructor
  · rintro ⟨h, rfl⟩
    have hne : S.Nonempty := h
    have hk : 1 ≤ sInf S ∧ ibsMatchCount target y (sInf S) = m := Nat.sInf_mem hne
    have hm_le : m ≤ sInf S := by
      have hle := ibsMatchCount_le target y (sInf S)
      omega
    have htrials : ibsStageTrials target m y = sInf S := by
      rw [ibsStageTrials_def]; exact max_eq_right hm_le
    rw [htrials]
    rcases Nat.exists_eq_add_one.mpr (by omega : 0 < sInf S) with ⟨n, hk_eq⟩
    have hnot : n ∉ S := Nat.notMem_of_lt_sInf (by omega : n < sInf S)
    have hstep : ibsMatchCount target y (n + 1) =
        ibsMatchCount target y n + if y n = target then 1 else 0 :=
      ibsMatchCount_succ target y n
    rw [← hk_eq, hk.2] at hstep
    have hy : y n = target := by
      by_contra hne'
      simp only [hne', ↓reduceIte, add_zero] at hstep
      have hn1 : 1 ≤ n := by
        have hle := ibsMatchCount_le target y n
        omega
      exact hnot ⟨hn1, hstep.symm⟩
    simp only [hy, ↓reduceIte] at hstep
    refine ⟨hk.1, ?_, ?_⟩
    · rw [hk_eq, Nat.add_sub_cancel]; omega
    · rw [hk_eq, Nat.add_sub_cancel]; exact hy
  · rintro ⟨hv, hprev, hlast⟩
    rcases Nat.exists_eq_add_one.mpr (by omega : 0 < v) with ⟨n, rfl⟩
    rw [Nat.add_sub_cancel] at hprev hlast
    have hcur : ibsMatchCount target y (n + 1) = m := by
      simp only [ibsMatchCount_succ, hlast, ↓reduceIte, hprev]; omega
    have hmem : n + 1 ∈ S := ⟨by omega, hcur⟩
    have hhalts : ibsStageHalts target m y := ⟨n + 1, hmem⟩
    have hsInf_eq : sInf S = n + 1 := by
      apply le_antisymm (Nat.sInf_le hmem)
      by_contra hlt
      push Not at hlt
      have hk : 1 ≤ sInf S ∧ ibsMatchCount target y (sInf S) = m := Nat.sInf_mem ⟨n + 1, hmem⟩
      have hmono := ibsMatchCount_mono target y (Nat.le_of_lt_succ hlt)
      omega
    have hm_le : m ≤ n + 1 := by
      have hle := ibsMatchCount_le target y (n + 1)
      omega
    refine ⟨hhalts, ?_⟩
    rw [ibsStageTrials_def, show {k : ℕ | 1 ≤ k ∧ ibsMatchCount target y k = m} = S from rfl,
      hsInf_eq, max_eq_right hm_le]

theorem measurableSet_ibsStageHalts (target : Bool) (m : ℕ) :
    MeasurableSet {y : ℕ → Bool | ibsStageHalts target m y} := by
  have heq : {y : ℕ → Bool | ibsStageHalts target m y} =
      ⋃ v : ℕ, {y | 1 ≤ v ∧ ibsMatchCount target y v = m} := by
    ext y; simp [ibsStageHalts_def]
  rw [heq]
  refine MeasurableSet.iUnion fun v ↦ ?_
  by_cases hv : 1 ≤ v
  · simp only [hv, true_and]
    exact measurable_ibsMatchCount target v (MeasurableSet.singleton m)
  · simp [hv]

theorem measurable_ibsStageTrials (target : Bool) {m : ℕ} (hm : 1 ≤ m) :
    Measurable (ibsStageTrials target m) := by
  refine measurable_to_countable' fun k ↦ ?_
  change MeasurableSet {y : ℕ → Bool | ibsStageTrials target m y = k}
  have hsplit : {y : ℕ → Bool | ibsStageTrials target m y = k} =
      {y | ibsStageHalts target m y ∧ ibsStageTrials target m y = k} ∪
        ({y | ¬ ibsStageHalts target m y} ∩ {y | m = k}) := by
    ext y
    by_cases hy : ibsStageHalts target m y
    · simp [hy]
    · simp [hy, ibsStageTrials_of_not_halts hy, eq_comm]
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · have hiff : {y : ℕ → Bool | ibsStageHalts target m y ∧ ibsStageTrials target m y = k} =
        {y | 1 ≤ k ∧ ibsMatchCount target y (k - 1) = m - 1 ∧ y (k - 1) = target} := by
      ext y; exact ibsStageHalts_and_trials_eq_iff hm y
    rw [hiff]
    by_cases hk : 1 ≤ k
    · simp only [hk, true_and]
      exact (measurable_ibsMatchCount target (k - 1) (MeasurableSet.singleton (m - 1))).inter
        (measurable_pi_apply (k - 1) (MeasurableSet.singleton target))
    · simp [hk]
  · refine (measurableSet_ibsStageHalts target m).compl.inter ?_
    by_cases hmk : m = k <;> simp [hmk]

/-- Whether the first outer IBS stage (seeking `r + α` successes) halts on `ω`. -/
def outerStage1Halts (r α : ℕ) (ω : OuterSample) : Prop :=
  ibsStageHalts true (r + α) (outerYSeq ω)

theorem outerStage1Halts_def (r α : ℕ) (ω : OuterSample) :
    outerStage1Halts r α ω = ibsStageHalts true (r + α) (outerYSeq ω) := by rfl

/-- Number `V'` of transformed samples consumed by the first outer IBS stage. -/
def outerV₁ (r α : ℕ) (ω : OuterSample) : ℕ :=
  ibsStageTrials true (r + α) (outerYSeq ω)

theorem outerV₁_def (r α : ℕ) (ω : OuterSample) :
    outerV₁ r α ω = ibsStageTrials true (r + α) (outerYSeq ω) := by rfl

/-- Whether the second outer IBS stage (seeking `r - α` failures after `outerV₁`) halts on `ω`. -/
def outerStage2Halts (r α : ℕ) (ω : OuterSample) : Prop :=
  ibsStageHalts false (r - α) (fun j ↦ outerYSeq ω (outerV₁ r α ω + j))

theorem outerStage2Halts_def (r α : ℕ) (ω : OuterSample) :
    outerStage2Halts r α ω =
      ibsStageHalts false (r - α) (fun j ↦ outerYSeq ω (outerV₁ r α ω + j)) := by rfl

/-- Number `V''` of transformed samples consumed by the second outer IBS stage. -/
def outerV₂ (r α : ℕ) (ω : OuterSample) : ℕ :=
  ibsStageTrials false (r - α) (fun j ↦ outerYSeq ω (outerV₁ r α ω + j))

theorem outerV₂_def (r α : ℕ) (ω : OuterSample) :
    outerV₂ r α ω =
      ibsStageTrials false (r - α) (fun j ↦ outerYSeq ω (outerV₁ r α ω + j)) := by rfl

/-- Combined termination predicate for both IBS stages of the outer estimation algorithm. -/
def outerHalts (r α : ℕ) (ω : OuterSample) : Prop :=
  outerStage1Halts r α ω ∧ outerStage2Halts r α ω

theorem outerHalts_def (r α : ℕ) (ω : OuterSample) :
    outerHalts r α ω = (outerStage1Halts r α ω ∧ outerStage2Halts r α ω) := by rfl

/-- Pointwise lower bound `r + α ≤ outerV₁ r α ω`. -/
theorem le_outerV₁ (r α : ℕ) (ω : OuterSample) : r + α ≤ outerV₁ r α ω :=
  le_ibsStageTrials true (r + α) (outerYSeq ω)

/-- Pointwise lower bound `r - α ≤ outerV₂ r α ω`. -/
theorem le_outerV₂ (r α : ℕ) (ω : OuterSample) : r - α ≤ outerV₂ r α ω :=
  le_ibsStageTrials false (r - α) (fun j ↦ outerYSeq ω (outerV₁ r α ω + j))

private theorem measurable_outerYSeq_fun : Measurable outerYSeq :=
  measurable_pi_iff.mpr measurable_outerYSeq

private theorem measurable_shift_outerYSeq (v₁ : ℕ) :
    Measurable (fun ω : OuterSample ↦ fun j : ℕ ↦ outerYSeq ω (v₁ + j)) :=
  measurable_pi_iff.mpr fun j ↦ measurable_outerYSeq (v₁ + j)

theorem measurable_outerV₁ {r α : ℕ} (hr : 1 ≤ r + α) : Measurable (outerV₁ r α) :=
  (measurable_ibsStageTrials true hr).comp measurable_outerYSeq_fun

theorem measurable_outerV₂ {r α : ℕ} (hr1 : 1 ≤ r + α) (hr2 : 1 ≤ r - α) :
    Measurable (outerV₂ r α) := by
  refine measurable_to_countable' fun k ↦ ?_
  change MeasurableSet {ω : OuterSample | outerV₂ r α ω = k}
  have hunion : {ω : OuterSample | outerV₂ r α ω = k} =
      ⋃ v₁ : ℕ, {ω | outerV₁ r α ω = v₁} ∩
        {ω | ibsStageTrials false (r - α) (fun j ↦ outerYSeq ω (v₁ + j)) = k} := by
    ext ω; simp [outerV₂_def]
  rw [hunion]
  refine MeasurableSet.iUnion fun v₁ ↦ ?_
  exact (measurable_outerV₁ hr1 (MeasurableSet.singleton v₁)).inter
    (((measurable_ibsStageTrials false hr2).comp (measurable_shift_outerYSeq v₁))
      (MeasurableSet.singleton k))

theorem measurableSet_outerHalts {r α : ℕ} (hr1 : 1 ≤ r + α) :
    MeasurableSet {ω : OuterSample | outerHalts r α ω} := by
  have hunion : {ω : OuterSample | outerHalts r α ω} =
      {ω | ibsStageHalts true (r + α) (outerYSeq ω)} ∩
        ⋃ v₁ : ℕ, {ω | outerV₁ r α ω = v₁} ∩
          {ω | ibsStageHalts false (r - α) (fun j ↦ outerYSeq ω (v₁ + j))} := by
    ext ω; simp [outerHalts_def, outerStage1Halts_def, outerStage2Halts_def]
  rw [hunion]
  refine (measurable_outerYSeq_fun (measurableSet_ibsStageHalts true (r + α))).inter ?_
  refine MeasurableSet.iUnion fun v₁ ↦ ?_
  exact (measurable_outerV₁ hr1 (MeasurableSet.singleton v₁)).inter
    ((measurable_shift_outerYSeq v₁) (measurableSet_ibsStageHalts false (r - α)))

/-! ### Sequential estimator, total input counts, pair count, and efficiency functional -/

/-- The outer sequential estimator `ζ̂` of `assocParam k p₁ p₂`. -/
def outerEstimator (k : EstimatorKind) (r : ℕ) (ω : OuterSample) : ℝ :=
  let v₁ := outerV₁ r k.adjSuccesses ω
  let v₂ := outerV₂ r k.adjSuccesses ω
  match k with
  | .rr | .oddsRat =>
      (r : ℝ) * (v₂ : ℝ) / (((r - 1 : ℕ) : ℝ) * ((v₁ - 1 : ℕ) : ℝ))
  | .lrr | .lor =>
      -(harmonic (v₁ - 1) : ℝ) + (harmonic (v₂ - 1) : ℝ)

theorem outerEstimator_def (k : EstimatorKind) (r : ℕ) (ω : OuterSample) :
    outerEstimator k r ω =
      let v₁ := outerV₁ r k.adjSuccesses ω
      let v₂ := outerV₂ r k.adjSuccesses ω
      match k with
      | .rr | .oddsRat =>
          (r : ℝ) * (v₂ : ℝ) / (((r - 1 : ℕ) : ℝ) * ((v₁ - 1 : ℕ) : ℝ))
      | .lrr | .lor =>
          -(harmonic (v₁ - 1) : ℝ) + (harmonic (v₂ - 1) : ℝ) := by
  cases k <;> rfl

theorem measurable_outerEstimator (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) :
    Measurable (outerEstimator k r) := by
  have hα : k.adjSuccesses ≤ 1 := k.adjSuccesses_le_one
  have hr1 : 1 ≤ r + k.adjSuccesses := by omega
  have hr2 : 1 ≤ r - k.adjSuccesses := by omega
  let f : ℕ × ℕ → ℝ := fun p ↦ match k with
    | .rr | .oddsRat => (r : ℝ) * (p.2 : ℝ) / (((r - 1 : ℕ) : ℝ) * ((p.1 - 1 : ℕ) : ℝ))
    | .lrr | .lor => -(harmonic (p.1 - 1) : ℝ) + (harmonic (p.2 - 1) : ℝ)
  have heq : outerEstimator k r = fun ω ↦
      f (outerV₁ r k.adjSuccesses ω, outerV₂ r k.adjSuccesses ω) := by
    funext ω; cases k <;> rfl
  rw [heq]
  exact (Measurable.of_discrete (f := f)).comp
    ((measurable_outerV₁ hr1).prodMk (measurable_outerV₂ hr1 hr2))

/-- Total number `U₁` of first-population observations consumed across both outer IBS stages. -/
def outerU₁ (r α : ℕ) (ω : OuterSample) : ℕ :=
  ∑ j ∈ Finset.range (outerV₁ r α ω + outerV₂ r α ω), (ω j).1

theorem outerU₁_def (r α : ℕ) (ω : OuterSample) :
    outerU₁ r α ω = ∑ j ∈ Finset.range (outerV₁ r α ω + outerV₂ r α ω), (ω j).1 := by rfl

/-- Total number `U₂` of second-population observations consumed across both outer IBS stages. -/
def outerU₂ (r α : ℕ) (ω : OuterSample) : ℕ :=
  ∑ j ∈ Finset.range (outerV₁ r α ω + outerV₂ r α ω), (ω j).2.1

theorem outerU₂_def (r α : ℕ) (ω : OuterSample) :
    outerU₂ r α ω = ∑ j ∈ Finset.range (outerV₁ r α ω + outerV₂ r α ω), (ω j).2.1 := by rfl

/-- Total number `U = max U₁ U₂` of input observation pairs required by conservative pair
sampling. -/
def outerPairs (r α : ℕ) (ω : OuterSample) : ℕ :=
  max (outerU₁ r α ω) (outerU₂ r α ω)

theorem outerPairs_def (r α : ℕ) (ω : OuterSample) :
    outerPairs r α ω = max (outerU₁ r α ω) (outerU₂ r α ω) := by rfl

/-- Half-sum / half-difference identity `max u₁ u₂ = (u₁ + u₂) / 2 + |u₁ - u₂| / 2`. -/
theorem max_eq_avg_add_abs_sub (x y : ℝ) :
    max x y = (x + y) / 2 + |x - y| / 2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private theorem measurable_prefixSum (g : ℕ × ℕ × Bool → ℕ) (n : ℕ) :
    Measurable (fun ω : OuterSample ↦ ∑ j ∈ Finset.range n, g (ω j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (fun ω : OuterSample ↦ ∑ j ∈ Finset.range (n + 1), g (ω j)) =
        fun ω ↦ (∑ j ∈ Finset.range n, g (ω j)) + g (ω n) := by
      funext ω; exact Finset.sum_range_succ _ n
    rw [h]
    exact ih.add ((Measurable.of_discrete (f := g)).comp (measurable_pi_apply n))

theorem measurable_outerU₁ {r α : ℕ} (hr1 : 1 ≤ r + α) (hr2 : 1 ≤ r - α) :
    Measurable (outerU₁ r α) := by
  refine measurable_to_countable' fun u ↦ ?_
  change MeasurableSet {ω : OuterSample | outerU₁ r α ω = u}
  have hunion : {ω : OuterSample | outerU₁ r α ω = u} =
      ⋃ n : ℕ, {ω | outerV₁ r α ω + outerV₂ r α ω = n} ∩
        {ω | (∑ j ∈ Finset.range n, (ω j).1) = u} := by
    ext ω; simp [outerU₁_def]
  rw [hunion]
  refine MeasurableSet.iUnion fun n ↦ ?_
  exact (((measurable_outerV₁ hr1).add (measurable_outerV₂ hr1 hr2))
    (MeasurableSet.singleton n)).inter
    (measurable_prefixSum Prod.fst n (MeasurableSet.singleton u))

theorem measurable_outerU₂ {r α : ℕ} (hr1 : 1 ≤ r + α) (hr2 : 1 ≤ r - α) :
    Measurable (outerU₂ r α) := by
  refine measurable_to_countable' fun u ↦ ?_
  change MeasurableSet {ω : OuterSample | outerU₂ r α ω = u}
  have hunion : {ω : OuterSample | outerU₂ r α ω = u} =
      ⋃ n : ℕ, {ω | outerV₁ r α ω + outerV₂ r α ω = n} ∩
        {ω | (∑ j ∈ Finset.range n, (ω j).2.1) = u} := by
    ext ω; simp [outerU₂_def]
  rw [hunion]
  refine MeasurableSet.iUnion fun n ↦ ?_
  exact (((measurable_outerV₁ hr1).add (measurable_outerV₂ hr1 hr2))
    (MeasurableSet.singleton n)).inter
    (measurable_prefixSum (fun p ↦ p.2.1) n (MeasurableSet.singleton u))

theorem measurable_outerPairs {r α : ℕ} (hr1 : 1 ≤ r + α) (hr2 : 1 ≤ r - α) :
    Measurable (outerPairs r α) :=
  (measurable_outerU₁ hr1 hr2).max (measurable_outerU₂ hr1 hr2)

/-- The sampling efficiency factor `σ = E[U₁ + U₂] / (2 E[U])`. -/
def samplingEffFactor (k : EstimatorKind) (r : ℕ) (p₁ p₂ : ℝ) : ℝ :=
  (∫ ω, ((outerU₁ r k.adjSuccesses ω : ℝ) + (outerU₂ r k.adjSuccesses ω : ℝ))
      ∂(outerMeasure k p₁ p₂)) /
    (2 * ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂))

theorem samplingEffFactor_def (k : EstimatorKind) (r : ℕ) (p₁ p₂ : ℝ) :
    samplingEffFactor k r p₁ p₂ =
      (∫ ω, ((outerU₁ r k.adjSuccesses ω : ℝ) + (outerU₂ r k.adjSuccesses ω : ℝ))
          ∂(outerMeasure k p₁ p₂)) /
        (2 * ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂)) := by rfl

/-- The Cramér–Rao pair-sampling estimation efficiency `η` comparing `Var[ζ̂]` at average pair
count `E[U]` against the fixed-size vector Cramér–Rao bound. -/
def estimationEfficiency (k : EstimatorKind) (r : ℕ) (p₁ p₂ : ℝ) : ℝ :=
  cramerRaoPairNumerator k p₁ p₂ /
    ((∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂)) *
      variance (outerEstimator k r) (outerMeasure k p₁ p₂))

theorem estimationEfficiency_def (k : EstimatorKind) (r : ℕ) (p₁ p₂ : ℝ) :
    estimationEfficiency k r p₁ p₂ =
      cramerRaoPairNumerator k p₁ p₂ /
        ((∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂)) *
          variance (outerEstimator k r) (outerMeasure k p₁ p₂)) := by rfl

end Papers.arxiv_2604_04278

end
