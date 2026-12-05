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

public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2610_04600.AoPriPolicy

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Sample-Path Space, Marginal Laws, Good Event 2, and Martingale MGF for `AO-Pri-BAI`

This module constructs the horizon-$T$ joint trajectory space `AoPriRun K T` and probability
measure `aoPriMeasure` for Algorithm 1 (`AO-Pri-BAI`), exposes trajectory accessors (`runTable`,
`runNoise`, `runActions`, `runChallenger`, `runPullCount`, `runEmpDesign`, `runRawSum`,
`runNoisySum`, `runPrivMean`, `runEmpLeader`, `runAdaLossSeq`, `runAdaWeight`, `runPlayedWeight`,
`runFinalGibbs`), proves exact marginal identities for the Bernoulli reward table, Laplace forest
noise, and discrete bandit transcript, proves Lemma I.2 (`aoPriMeasure_goodEvent2`), and proves
martingale-difference sub-Gaussian MGF bounds (`hasSubgaussianMGF_pullCount_sub_playedWeight` and
`hasSubgaussianMGF_challenger_fn`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_04600.AoPriRun`, `Papers.arxiv_2610_04600.aoPriMeasure`:
  horizon-$T$ probability space of `AO-Pri-BAI` trajectories.
- `Papers.arxiv_2610_04600.aoPriMeasure_map_runTable`,
  `Papers.arxiv_2610_04600.aoPriMeasure_map_runNoise`,
  `Papers.arxiv_2610_04600.aoPriMeasure_map_runTranscript`:
  exact marginal laws of the reward table, Laplace tree noise, and discrete bandit transcript.
- `Papers.arxiv_2610_04600.goodEvent2`, `Papers.arxiv_2610_04600.aoPriMeasure_goodEvent2`:
  Good Event 2.
- `Papers.arxiv_2610_04600.hasSubgaussianMGF_pullCount_sub_playedWeight`,
  `Papers.arxiv_2610_04600.hasSubgaussianMGF_challenger_fn`:
  stepwise martingale sub-Gaussian MGF bounds along `AO-Pri-BAI` runs.

## Source correspondence

From `arXiv:2610.04600v1`:
- `Sections/methodology.tex`, Algorithm 1: `AoPriRun`, `aoPriMeasure`,
  `aoPriMeasure_map_runTranscript`.
- `Appendix/good_events_proof.tex` (Appendix I), Lemma I.2 (`\label{lem:GE2}`, lines 816–831):
  `goodEvent2`, `aoPriMeasure_goodEvent2`.
- `Appendix/good_events_proof.tex` (Appendix I), martingale filtrations in Lemma I.3
  (lines 860–873) and Lemma I.8.2 (`\label{sublem:GE6control2}`, lines 1557–1585):
  `hasSubgaussianMGF_pullCount_sub_playedWeight`, `hasSubgaussianMGF_challenger_fn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_04600

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Trajectory Space and Accessors -/

private lemma measurable_comp₂ {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {f : β → γ → δ} {g₁ : α → β} {g₂ : α → γ}
    (hf : Measurable fun p : β × γ ↦ f p.1 p.2) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    Measurable fun x ↦ f (g₁ x) (g₂ x) :=
  hf.comp (hg₁.prodMk hg₂)

private lemma measurable_comp₃ {α β₁ β₂ β₃ δ : Type*} [MeasurableSpace α] [MeasurableSpace β₁]
    [MeasurableSpace β₂] [MeasurableSpace β₃] [MeasurableSpace δ]
    {f : β₁ → β₂ → β₃ → δ} {g₁ : α → β₁} {g₂ : α → β₂} {g₃ : α → β₃}
    (hf : Measurable fun p : (β₁ × β₂) × β₃ ↦ f p.1.1 p.1.2 p.2)
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hg₃ : Measurable g₃) :
    Measurable fun x ↦ f (g₁ x) (g₂ x) (g₃ x) :=
  hf.comp ((hg₁.prodMk hg₂).prodMk hg₃)

private lemma isProbabilityMeasure_map' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Base randomness `(r, z)` consisting of a reward table and zero-mean Laplace forest noise. -/
abbrev AoPriBase (K T : ℕ) := RewardTable K T × (ForestIdx K T → ℝ)

/-- Full horizon-$T$ trajectory `((r, z), (pre_T, \hat{\theta}_{T+1}))` of `AO-Pri-BAI`. -/
abbrev AoPriRun (K T : ℕ) := AoPriBase K T × (RoundPrefix K T × (Fin K → ℝ))

lemma measurable_rawForestSums_add {K T : ℕ} :
    Measurable fun b : AoPriBase K T ↦ rawForestSums b.1 + b.2 := by
  refine Measurable.of_eval fun p ↦ ?_
  simp only [Pi.add_apply]
  exact measurable_comp₂ (f := (· + ·)) measurable_add
    (g₁ := fun b : AoPriBase K T ↦ rawForestSums b.1 p)
    (g₂ := fun b : AoPriBase K T ↦ b.2 p)
    (((measurable_pi_apply p).comp (Measurable.of_discrete (f := rawForestSums))).comp
      measurable_fst)
    ((measurable_pi_apply p).comp measurable_snd)

/-- Underlying reward table $r \in \{0, 1\}^{K \times T}$ of run $\omega$. -/
def runTable {K T : ℕ} (ω : AoPriRun K T) : RewardTable K T := ω.1.1
lemma runTable_def {K T : ℕ} (ω : AoPriRun K T) : runTable ω = ω.1.1 := rfl
lemma measurable_runTable {K T : ℕ} : Measurable (runTable (K := K) (T := T)) :=
  measurable_fst.comp measurable_fst

/-- Underlying zero-mean Laplace noise vector $z$ on the dyadic forest of run $\omega$. -/
def runNoise {K T : ℕ} (ω : AoPriRun K T) : ForestIdx K T → ℝ := ω.1.2
lemma runNoise_def {K T : ℕ} (ω : AoPriRun K T) : runNoise ω = ω.1.2 := rfl
lemma measurable_runNoise {K T : ℕ} : Measurable (runNoise (K := K) (T := T)) :=
  measurable_snd.comp measurable_fst

/-- Noisy forest sums `rawForestSums (runTable ω) + runNoise ω` of run $\omega$. -/
def runForest {K T : ℕ} (ω : AoPriRun K T) : ForestIdx K T → ℝ :=
  rawForestSums (runTable ω) + runNoise ω
lemma runForest_def {K T : ℕ} (ω : AoPriRun K T) :
    runForest ω = rawForestSums (runTable ω) + runNoise ω := rfl
lemma measurable_runForest {K T : ℕ} : Measurable (runForest (K := K) (T := T)) :=
  measurable_rawForestSums_add.comp measurable_fst

/-- $T$-round draw prefix extracted from run $\omega$. -/
def runPrefix {K T : ℕ} (ω : AoPriRun K T) : RoundPrefix K T := ω.2.1
lemma runPrefix_def {K T : ℕ} (ω : AoPriRun K T) : runPrefix ω = ω.2.1 := rfl
lemma measurable_runPrefix {K T : ℕ} : Measurable (runPrefix (K := K) (T := T)) :=
  measurable_fst.comp measurable_snd

/-- Final sampled parameter $\hat{\theta}_{T+1} \in \mathbb{R}^K$ of run $\omega$. -/
def runFinal {K T : ℕ} (ω : AoPriRun K T) : Fin K → ℝ := ω.2.2
lemma runFinal_def {K T : ℕ} (ω : AoPriRun K T) : runFinal ω = ω.2.2 := rfl
lemma measurable_runFinal {K T : ℕ} : Measurable (runFinal (K := K) (T := T)) :=
  measurable_snd.comp measurable_snd

/-- Action sequence $(A_0, \dots, A_{T-1}) \in [K]^T$ of run $\omega$. -/
def runActions {K T : ℕ} (ω : AoPriRun K T) : Fin T → Fin K := prefixAction (runPrefix ω)
lemma runActions_def {K T : ℕ} (ω : AoPriRun K T) : runActions ω = prefixAction (runPrefix ω) := rfl
lemma measurable_runActions {K T : ℕ} : Measurable (runActions (K := K) (T := T)) :=
  (measurable_prefixAction_tuple T).comp measurable_runPrefix

/-- Challenger vector $\theta'_{s+1} \in \mathbb{R}^K$ at 0-indexed step $s \in \mathrm{Fin}\,T$. -/
def runChallenger {K T : ℕ} (ω : AoPriRun K T) (s : Fin T) : Fin K → ℝ :=
  prefixChallenger (runPrefix ω) s
lemma runChallenger_def {K T : ℕ} (ω : AoPriRun K T) (s : Fin T) :
    runChallenger ω s = prefixChallenger (runPrefix ω) s := rfl
lemma measurable_runChallenger {K T : ℕ} (s : Fin T) :
    Measurable fun ω : AoPriRun K T ↦ runChallenger ω s :=
  measurable_fst.comp ((measurable_prefixDraw s).comp measurable_runPrefix)

/-- Recommended arm $A_{\mathrm{out}} = \arg\max_a \hat{\theta}_{T+1, a}$ of run $\omega$. -/
noncomputable def runOutArm {K T : ℕ} [NeZero K] (ω : AoPriRun K T) : Fin K :=
  bestArm (runFinal ω)
lemma runOutArm_def {K T : ℕ} [NeZero K] (ω : AoPriRun K T) :
    runOutArm ω = bestArm (runFinal ω) := rfl
lemma measurable_runOutArm {K T : ℕ} [NeZero K] :
    Measurable (runOutArm (K := K) (T := T)) :=
  measurable_bestArm.comp measurable_runFinal

/-- Discrete bandit transcript $(A_0, \dots, A_{T-1}, A_{\mathrm{out}})$ of run $\omega$. -/
noncomputable def runTranscript {K T : ℕ} [NeZero K] (ω : AoPriRun K T) : Transcript K T :=
  (runActions ω, runOutArm ω)
lemma runTranscript_def {K T : ℕ} [NeZero K] (ω : AoPriRun K T) :
    runTranscript ω = (runActions ω, runOutArm ω) := rfl
lemma measurable_runTranscript {K T : ℕ} [NeZero K] :
    Measurable (runTranscript (K := K) (T := T)) :=
  measurable_runActions.prodMk measurable_runOutArm

/-! ### 2. Running Pull Counts, Raw/Noisy Prefix Sums, Means, and Designs -/

/-- Pull count $N_{a, t}$ of arm $a$ after $t$ rounds along run $\omega$. -/
def runPullCount {K T : ℕ} (ω : AoPriRun K T) (a : Fin K) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin T ↦ i.val < t ∧ runActions ω i = a)).card

lemma runPullCount_def {K T : ℕ} (ω : AoPriRun K T) (a : Fin K) (t : ℕ) :
    runPullCount ω a t =
      (Finset.univ.filter (fun i : Fin T ↦ i.val < t ∧ runActions ω i = a)).card := rfl

@[simp]
lemma runPullCount_zero {K T : ℕ} (ω : AoPriRun K T) (a : Fin K) : runPullCount ω a 0 = 0 := by
  simp [runPullCount]

lemma runPullCount_of_ge_horizon {K T : ℕ} (ω : AoPriRun K T) (a : Fin K) {t : ℕ} (ht : T ≤ t) :
    runPullCount ω a t = prefixPullCount (runPrefix ω) a := by
  rw [runPullCount_def, prefixPullCount_def]
  refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  rw [Finset.mem_filter, Finset.mem_filter, runActions_def]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, i.isLt.trans_le ht, h.2⟩⟩

lemma runPullCount_le {K T : ℕ} (ω : AoPriRun K T) (a : Fin K) {t : ℕ} (ht : t ≤ T) :
    runPullCount ω a t ≤ t := by
  have hsub : Finset.univ.filter (fun i : Fin T ↦ i.val < t ∧ runActions ω i = a) ⊆
      (Finset.range t).attach.map ⟨fun j ↦ ⟨j.1, (Finset.mem_range.mp j.2).trans_le ht⟩,
        fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
    intro i hi
    obtain ⟨-, hit, -⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_map.mpr ⟨⟨i.val, Finset.mem_range.mpr hit⟩, Finset.mem_attach _ _, rfl⟩
  exact (Finset.card_le_card hsub).trans (by simp)

lemma runPullCount_le_horizon {K T : ℕ} (ω : AoPriRun K T) (a : Fin K) (t : ℕ) :
    runPullCount ω a t ≤ T :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)

lemma sum_runPullCount_eq {K T : ℕ} (ω : AoPriRun K T) {t : ℕ} (ht : t ≤ T) :
    ∑ a : Fin K, runPullCount ω a t = t := by
  let S : Finset (Fin T) := Finset.univ.filter (fun i : Fin T ↦ i.val < t)
  have hpart : ∀ a : Fin K,
      Finset.univ.filter (fun i : Fin T ↦ i.val < t ∧ runActions ω i = a) =
        S.filter (fun i ↦ runActions ω i = a) := fun a ↦ by ext i; simp [S]
  simp_rw [runPullCount_def, hpart]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  have hS : S.filter (fun i ↦ runActions ω i ∈ Finset.univ) = S :=
    Finset.filter_true_of_mem fun _ _ ↦ Finset.mem_univ _
  rw [hS]
  refine (Finset.card_bij (fun (i : Fin T) _ ↦ i.val)
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le ht⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
    (Finset.card_range t)

lemma runPullCount_cast_eq_sum {K T : ℕ} (ω : AoPriRun K T) (a : Fin K) (t : ℕ) :
    (runPullCount ω a t : ℝ) =
      ∑ i : Fin T, if i.val < t then (if runActions ω i = a then 1 else 0) else 0 := by
  have hite : ∀ i : Fin T,
      (if i.val < t then (if runActions ω i = a then (1 : ℝ) else 0) else 0) =
        if i.val < t ∧ runActions ω i = a then 1 else 0 := fun i ↦ by
    by_cases ht : i.val < t <;> by_cases ha : runActions ω i = a <;> simp [ht, ha]
  simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, runPullCount_def]

lemma measurable_runPullCount {K T : ℕ} (a : Fin K) (t : ℕ) :
    Measurable fun ω : AoPriRun K T ↦ runPullCount ω a t :=
  measurable_from_fintype_addCommMonoid measurable_runActions
    (f := fun _ A ↦ (Finset.univ.filter (fun i : Fin T ↦ i.val < t ∧ A i = a)).card)
    fun _ ↦ measurable_const

/-- Empirical allocation $\bar{e}_{a, T} = N_{a, T} / T$ on run $\omega$. -/
noncomputable def runEmpDesign {K T : ℕ} (ω : AoPriRun K T) (a : Fin K) : ℝ :=
  (runPullCount ω a T : ℝ) / (T : ℝ)

lemma runEmpDesign_def {K T : ℕ} (ω : AoPriRun K T) (a : Fin K) :
    runEmpDesign ω a = (runPullCount ω a T : ℝ) / (T : ℝ) := rfl

lemma isProbDist_runEmpDesign {K T : ℕ} (ω : AoPriRun K T) (hT : 1 ≤ T) :
    IsProbDist (runEmpDesign ω) := by
  refine isProbDist_iff.mpr ⟨fun a ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  simp_rw [runEmpDesign_def, ← Finset.sum_div]
  have hsum : (∑ a : Fin K, (runPullCount ω a T : ℝ)) = (T : ℝ) := by
    exact_mod_cast sum_runPullCount_eq ω le_rfl
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum, div_self hT0]

lemma measurable_runEmpDesign {K T : ℕ} (a : Fin K) :
    Measurable fun ω : AoPriRun K T ↦ runEmpDesign ω a :=
  ((measurable_from_top (α := ℕ)).comp (measurable_runPullCount a T)).div measurable_const

/-- Raw reward sum $S_{a, t} = \sum_{s < N_{a, t}} r_{a, s}$ at round $t$ along run $\omega$. -/
def runRawSum {K T : ℕ} (ω : AoPriRun K T) (a : Fin K) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < runPullCount ω a t),
    if runTable ω (tableCell a s) then 1 else 0

lemma runRawSum_def {K T : ℕ} (ω : AoPriRun K T) (a : Fin K) (t : ℕ) :
    runRawSum ω a t =
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val < runPullCount ω a t),
        if runTable ω (tableCell a s) then 1 else 0 := rfl

/-- Noisy dyadic prefix sum $\tilde{S}_{a, t}$ of arm $a$ at round $t$ along run $\omega$. -/
def runNoisySum {K T : ℕ} (ω : AoPriRun K T) (a : Fin K) (t : ℕ) : ℝ :=
  ∑ u ∈ prefixNodes (treeDepth T) (runPullCount ω a t), runForest ω (a, u)

lemma runNoisySum_def {K T : ℕ} (ω : AoPriRun K T) (a : Fin K) (t : ℕ) :
    runNoisySum ω a t =
      ∑ u ∈ prefixNodes (treeDepth T) (runPullCount ω a t), runForest ω (a, u) := rfl

/-- Decomposition
$\tilde{S}_{a, t} = S_{a, t} + \sum_{u \in \mathrm{prefixNodes}(N_{a, t})} z_{a, u}$. -/
theorem runNoisySum_eq_runRawSum_add_noise {K T : ℕ} (ω : AoPriRun K T) (a : Fin K) (t : ℕ) :
    runNoisySum ω a t =
      runRawSum ω a t +
        ∑ u ∈ prefixNodes (treeDepth T) (runPullCount ω a t), runNoise ω (a, u) := by
  set n := runPullCount ω a t
  have hn_T : n ≤ T := runPullCount_le_horizon ω a t
  have hn_pow : n ≤ 2 ^ treeDepth T := hn_T.trans (le_treeLeaves T)
  let y (s : ℕ) : ℝ :=
    if hs : 1 ≤ s ∧ s ≤ T then (if runTable ω (tableCell a ⟨s - 1, by omega⟩) then 1 else 0)
    else 0
  have hraw_u : ∀ u : TreeNode (treeDepth T),
      rawForestSums (runTable ω) (a, u) = ∑ s ∈ Finset.Icc (nodeLeft u) (nodeRight u), y s := by
    intro u; rw [rawForestSums_def]; symm
    have hsub : (Finset.Icc (nodeLeft u) (nodeRight u)).filter (fun s ↦ 1 ≤ s ∧ s ≤ T) ⊆
        Finset.Icc (nodeLeft u) (nodeRight u) := Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub (fun s _ hnot ↦ by
      have hc' : ¬ (1 ≤ s ∧ s ≤ T) := fun hc ↦ hnot (Finset.mem_filter.mpr ⟨‹_›, hc⟩)
      simp [y, hc'])]
    refine Finset.sum_bij
      (fun s hs ↦ (⟨s - 1, by have := (Finset.mem_filter.mp hs).2; omega⟩ : Fin T))
      (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_) (fun j hj ↦ ?_) (fun s hs ↦ ?_)
    · obtain ⟨hIcc, hs1, _⟩ := Finset.mem_filter.mp hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [Nat.sub_add_cancel hs1] using Finset.mem_Icc.mp hIcc
    · have hval := congrArg Fin.val h
      have hs1 := (Finset.mem_filter.mp hs₁).2.1
      have hs2 := (Finset.mem_filter.mp hs₂).2.1
      dsimp at hval; omega
    · obtain ⟨-, hjIcc⟩ := Finset.mem_filter.mp hj
      exact ⟨j.val + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hjIcc,
        ⟨Nat.le_add_left 1 j.val, Nat.succ_le_of_lt j.isLt⟩⟩, Fin.ext (Nat.add_sub_cancel _ _)⟩
    · have hs_cond := (Finset.mem_filter.mp hs).2; simp [y, hs_cond]
  have hraw_eq : ∑ s ∈ Finset.Icc 1 n, y s = runRawSum ω a t := by
    rw [runRawSum_def]
    refine Finset.sum_bij
      (fun s hs ↦ (⟨s - 1, by have := Finset.mem_Icc.mp hs; omega⟩ : Fin T))
      (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_) (fun j hj ↦ ?_) (fun s hs ↦ ?_)
    · have := Finset.mem_Icc.mp hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · have hval := congrArg Fin.val h
      have hs1 := (Finset.mem_Icc.mp hs₁).1
      have hs2 := (Finset.mem_Icc.mp hs₂).1
      dsimp at hval; omega
    · have hjlt := (Finset.mem_filter.mp hj).2
      exact ⟨j.val + 1, Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 j.val, Nat.succ_le_of_lt hjlt⟩,
        Fin.ext (Nat.add_sub_cancel _ _)⟩
    · obtain ⟨hs1, hsn⟩ := Finset.mem_Icc.mp hs
      have hsT : s ≤ T := hsn.trans hn_T
      simp [y, hs1, hsT]
  rw [runNoisySum_def, ← hraw_eq, ← sum_prefixNodes_eq_sum_Icc hn_pow y, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [runForest_def, Pi.add_apply, hraw_u u]

/-- Private empirical mean vector $m_{\cdot, t} \in (0, 1)^K$ at step $t$ along run $\omega$. -/
noncomputable def runPrivMean {K T : ℕ} (ω : AoPriRun K T) (t : ℕ) : Fin K → ℝ :=
  forestMeanAt (runForest ω) (runPrefix ω) t

lemma runPrivMean_def {K T : ℕ} (ω : AoPriRun K T) (t : ℕ) :
    runPrivMean ω t = forestMeanAt (runForest ω) (runPrefix ω) t := rfl

lemma runPrivMean_mem_paramSpace {K T : ℕ} (ω : AoPriRun K T) (t : ℕ) :
    runPrivMean ω t ∈ paramSpace K :=
  forestMeanAt_mem_paramSpace (runForest ω) (runPrefix ω) t

private lemma forestMeanAt_eq_privMeanEst {K T : ℕ} (y : ForestIdx K T → ℝ) :
    ∀ {k : ℕ} (pre : RoundPrefix K k) {t : ℕ}, t ≤ k → ∀ (a : Fin K),
      forestMeanAt y pre t a =
        privMeanEst
          (∑ u ∈ prefixNodes (treeDepth T)
            (Finset.univ.filter (fun i : Fin k ↦ i.val < t ∧ prefixAction pre i = a)).card,
            y (a, u))
          (Finset.univ.filter (fun i : Fin k ↦ i.val < t ∧ prefixAction pre i = a)).card
  | 0, (), t, ht, a => by
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
    rw [forestMeanAt_zero]
    simp [privMeanEst_eq, clipToCount_def]
  | k + 1, (pre, d), t, ht, a => by
    rcases lt_or_eq_of_le ht with hlt | rfl
    · have htk : t ≤ k := Nat.lt_succ_iff.mp hlt
      rw [forestMeanAt_snoc_of_le y pre d htk, forestMeanAt_eq_privMeanEst y pre htk a]
      have hcard :
          (Finset.univ.filter (fun i : Fin (k + 1) ↦
              i.val < t ∧ prefixAction (k := k + 1) (pre, d) i = a)).card =
            (Finset.univ.filter (fun i : Fin k ↦ i.val < t ∧ prefixAction pre i = a)).card := by
        refine Finset.card_bij
          (fun (i : Fin (k + 1)) hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2.1.trans_le htk⟩ : Fin k))
          (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun j hj ↦ ?_)
        · obtain ⟨-, hit, hia⟩ := Finset.mem_filter.mp hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit, ?_⟩
          have hcast : i = (⟨i.val, hit.trans_le htk⟩ : Fin k).castSucc := rfl
          rwa [hcast, prefixAction_snoc_castSucc] at hia
        · obtain ⟨-, hjt, hja⟩ := Finset.mem_filter.mp hj
          exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjt,
            by simpa [prefixAction_snoc_castSucc] using hja⟩, rfl⟩
      rw [hcard]
    · rw [forestMeanAt_self, forestPrivMean_def, forestNoisySum_def]
      have hcard : (Finset.univ.filter (fun i : Fin (k + 1) ↦
          i.val < k + 1 ∧ prefixAction (k := k + 1) (pre, d) i = a)).card =
          prefixPullCount (k := k + 1) (pre, d) a := by
        rw [prefixPullCount_def]
        refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨i.isLt, h⟩⟩
      rw [hcard]

/-- Exact formula `runPrivMean ω t a = privMeanEst (runNoisySum ω a t) (runPullCount ω a t)`
for every $t \le T$. -/
theorem runPrivMean_eq_privMeanEst {K T : ℕ} (ω : AoPriRun K T) {t : ℕ} (ht : t ≤ T) (a : Fin K) :
    runPrivMean ω t a = privMeanEst (runNoisySum ω a t) (runPullCount ω a t) :=
  forestMeanAt_eq_privMeanEst (runForest ω) (runPrefix ω) ht a

@[simp]
lemma runPrivMean_zero {K T : ℕ} (ω : AoPriRun K T) (a : Fin K) :
    runPrivMean ω 0 a = 1 / 2 := by
  rw [runPrivMean_eq_privMeanEst ω (Nat.zero_le T) a]
  simp [runNoisySum_def, privMeanEst_eq, clipToCount_def]

lemma measurable_runPrivMean {K T : ℕ} (t : ℕ) (a : Fin K) :
    Measurable fun ω : AoPriRun K T ↦ runPrivMean ω t a :=
  measurable_comp₂ (f := fun y pre ↦ forestMeanAt y pre t a)
    (measurable_forestMeanAt T t a) measurable_runForest measurable_runPrefix

/-- Private empirical leader $\hat{a}_t = \arg\max_a m_{a, t-1}$ at 1-indexed round $t$. -/
noncomputable def runEmpLeader {K T : ℕ} [NeZero K] (ω : AoPriRun K T) (t : ℕ) : Fin K :=
  bestArm (runPrivMean ω (t - 1))

lemma runEmpLeader_def {K T : ℕ} [NeZero K] (ω : AoPriRun K T) (t : ℕ) :
    runEmpLeader ω t = bestArm (runPrivMean ω (t - 1)) := rfl

lemma measurable_runEmpLeader {K T : ℕ} [NeZero K] (t : ℕ) :
    Measurable fun ω : AoPriRun K T ↦ runEmpLeader ω t :=
  measurable_bestArm.comp (Measurable.of_eval fun a ↦ measurable_runPrivMean (t - 1) a)

/-- Normalized $[0, 1]$-valued AdaHedge loss sequence along run $\omega$. -/
noncomputable def runAdaLossSeq {K T : ℕ} (ε : ℝ) (ω : AoPriRun K T) : ℕ → Fin K → ℝ :=
  forestAdaLossSeq ε (runForest ω) (runPrefix ω)

lemma runAdaLossSeq_def {K T : ℕ} (ε : ℝ) (ω : AoPriRun K T) :
    runAdaLossSeq ε ω = forestAdaLossSeq ε (runForest ω) (runPrefix ω) := rfl

lemma runAdaLossSeq_apply_lt {K T : ℕ} (ε : ℝ) (ω : AoPriRun K T) {s : ℕ} (hs : s < T)
    (a : Fin K) :
    runAdaLossSeq ε ω s a = adaLoss ε (runChallenger ω ⟨s, hs⟩) (runPrivMean ω s) a := by
  simp [runAdaLossSeq_def, forestAdaLossSeq_def, hs, runChallenger_def, runPrivMean_def]

lemma measurable_runAdaLossSeq {K T : ℕ} (ε : ℝ) (s : ℕ) (a : Fin K) :
    Measurable fun ω : AoPriRun K T ↦ runAdaLossSeq ε ω s a :=
  measurable_comp₂ (f := fun y pre ↦ forestAdaLossSeq ε y pre s a)
    (measurable_forestAdaLossSeq (T := T) (k := T) ε s a)
    measurable_runForest measurable_runPrefix

/-- AdaHedge sampling design $\lambda_{s+1}$ at 0-indexed step $s$ along run $\omega$. -/
noncomputable def runAdaWeight {K T : ℕ} [NeZero K] (ε : ℝ) (ω : AoPriRun K T) (s : ℕ)
    (a : Fin K) : ℝ :=
  (adaHedgeForecaster (runAdaLossSeq ε ω) s a).toReal

lemma runAdaWeight_def {K T : ℕ} [NeZero K] (ε : ℝ) (ω : AoPriRun K T) (s : ℕ) (a : Fin K) :
    runAdaWeight ε ω s a = (adaHedgeForecaster (runAdaLossSeq ε ω) s a).toReal := rfl

lemma isProbDist_runAdaWeight {K T : ℕ} [NeZero K] (ε : ℝ) (ω : AoPriRun K T) (s : ℕ) :
    IsProbDist (runAdaWeight ε ω s) :=
  isProbDist_iff.mpr ⟨fun _ ↦ ENNReal.toReal_nonneg,
    (adaHedgeForecaster (runAdaLossSeq ε ω) s).sum_toReal_eq_one⟩

lemma measurable_runAdaWeight {K T : ℕ} [NeZero K] (ε : ℝ) (s : ℕ) (a : Fin K) :
    Measurable fun ω : AoPriRun K T ↦ runAdaWeight ε ω s a :=
  measurable_adaHedgeForecaster_toReal (measurable_runAdaLossSeq ε) s a

/-- Mixed played design $\hat{\lambda}_{s+1} = (1 - \gamma_{s+1}) \lambda_{s+1} + \gamma_{s+1} / K$
at 0-indexed step $s$ along run $\omega$. -/
noncomputable def runPlayedWeight {K T : ℕ} [NeZero K] (ε α : ℝ) (ω : AoPriRun K T) (s : ℕ)
    (a : Fin K) : ℝ :=
  playedWeight α (s + 1) (runAdaWeight ε ω s) a

lemma runPlayedWeight_def {K T : ℕ} [NeZero K] (ε α : ℝ) (ω : AoPriRun K T) (s : ℕ) (a : Fin K) :
    runPlayedWeight ε α ω s a = playedWeight α (s + 1) (runAdaWeight ε ω s) a := rfl

lemma isProbDist_runPlayedWeight {K T : ℕ} [NeZero K] (ε α : ℝ) (ω : AoPriRun K T) (s : ℕ) :
    IsProbDist (runPlayedWeight ε α ω s) :=
  isProbDist_playedWeight α (s + 1) (isProbDist_runAdaWeight ε ω s)

lemma measurable_runPlayedWeight {K T : ℕ} [NeZero K] (ε α : ℝ) (s : ℕ) (a : Fin K) :
    Measurable fun ω : AoPriRun K T ↦ runPlayedWeight ε α ω s a := by
  simp_rw [runPlayedWeight_def, playedWeight_def]
  exact (measurable_const.mul (measurable_runAdaWeight ε s a)).add measurable_const

/-- Final Gibbs measure $q_{\mathrm{Final}}$ constructed at the end of run $\omega$. -/
noncomputable def runFinalGibbs {K T : ℕ} (ε : ℝ) (ω : AoPriRun K T) : Measure (Fin K → ℝ) :=
  finalGibbsMeasure ε (fun a ↦ runPullCount ω a T) (runPrivMean ω T)

lemma runFinalGibbs_def {K T : ℕ} (ε : ℝ) (ω : AoPriRun K T) :
    runFinalGibbs ε ω = finalGibbsMeasure ε (fun a ↦ runPullCount ω a T) (runPrivMean ω T) := rfl

instance instIsProbabilityMeasureRunFinalGibbs {K T : ℕ} (ε : ℝ) (ω : AoPriRun K T) :
    IsProbabilityMeasure (runFinalGibbs ε ω) := by
  rw [runFinalGibbs_def]; infer_instance

lemma measurable_runFinalGibbs {K T : ℕ} (ε : ℝ) :
    Measurable (runFinalGibbs (K := K) (T := T) ε) :=
  (measurable_finalGibbsMeasure ε).comp
    ((Measurable.of_eval fun a ↦ measurable_runPullCount a T).prodMk
      (Measurable.of_eval fun a ↦ measurable_runPrivMean T a))

/-! ### 3. Joint Trajectory Probability Measure and Exact Marginals -/

/-- Clamped arm mean in `unitInterval = [0, 1]` used outside $[0, 1]^K$. -/
def clampedUnit {K : ℕ} (θ_star : Fin K → ℝ) (a : Fin K) : unitInterval :=
  ⟨min 1 (max 0 (θ_star a)),
    ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩⟩

lemma clampedUnit_eq_of_mem_Icc {K : ℕ} {θ_star : Fin K → ℝ}
    (hθ : ∀ a, θ_star a ∈ Set.Icc (0 : ℝ) 1) (a : Fin K) :
    clampedUnit θ_star a = ⟨θ_star a, hθ a⟩ := by
  ext; simp [clampedUnit, max_eq_right (hθ a).1, min_eq_right (hθ a).2]

/-- Product Bernoulli measure on `RewardTable K T` (clamped into $[0, 1]$ outside $[0, 1]^K$). -/
noncomputable def aoPriTableMeasure {K : ℕ} (θ_star : Fin K → ℝ) (T : ℕ) :
    Measure (RewardTable K T) :=
  Measure.pi fun idx : Fin (K * T) ↦
    bernoulliMeasure true false (clampedUnit θ_star (finProdFinEquiv.symm idx).1)

instance instIsProbabilityMeasureAoPriTable {K : ℕ} (θ_star : Fin K → ℝ) (T : ℕ) :
    IsProbabilityMeasure (aoPriTableMeasure θ_star T) := by
  dsimp [aoPriTableMeasure]; infer_instance

lemma aoPriTableMeasure_eq_pi {K : ℕ} {θ_star : Fin K → ℝ}
    (hθ : ∀ a, θ_star a ∈ Set.Icc (0 : ℝ) 1) (T : ℕ) :
    aoPriTableMeasure θ_star T =
      Measure.pi fun idx : Fin (K * T) ↦
        bernoulliMeasure true false ⟨θ_star (finProdFinEquiv.symm idx).1, hθ _⟩ := by
  simp_rw [aoPriTableMeasure, clampedUnit_eq_of_mem_Icc hθ]

private lemma tableRewardPMF_apply_eq {K T : ℕ} {θ_star : Fin K → ℝ}
    (hθ : ∀ a, θ_star a ∈ Set.Icc (0 : ℝ) 1) (r : RewardTable K T) :
    tableRewardPMF (T := T) θ_star hθ r = ENNReal.ofReal (tableRewardProb θ_star r) := rfl

lemma aoPriTableMeasure_eq_tableRewardPMF {K : ℕ} {θ_star : Fin K → ℝ}
    (hθ : ∀ a, θ_star a ∈ Set.Icc (0 : ℝ) 1) (T : ℕ) :
    aoPriTableMeasure θ_star T = (tableRewardPMF (T := T) θ_star hθ).toMeasure := by
  have hsing : ∀ r : RewardTable K T,
      aoPriTableMeasure θ_star T {r} = (tableRewardPMF (T := T) θ_star hθ).toMeasure {r} := by
    intro r
    have hset : ({r} : Set (RewardTable K T)) = Set.univ.pi fun idx ↦ {r idx} := by
      ext r'; simp [funext_iff]
    conv_lhs => rw [aoPriTableMeasure_eq_pi hθ T, hset, Measure.pi_pi]
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton r),
      tableRewardPMF_apply_eq hθ, tableRewardProb_def,
      ENNReal.ofReal_prod_of_nonneg fun idx _ ↦
        (isProbDist_bernoulliArmProb (hθ _)).nonneg (r idx)]
    refine Finset.prod_congr rfl fun idx _ ↦ ?_
    rw [← toMeasure_bernoulliArmProb_eq_bernoulliMeasure (hθ _),
      (isProbDist_bernoulliArmProb (hθ _)).toMeasure_toPMF_singleton]
  ext S _
  have huniv : S = ⋃ r ∈ S.toFinite.toFinset, ({r} : Set (RewardTable K T)) := by ext r; simp
  rw [huniv, measure_biUnion_finset
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun a _ ↦ MeasurableSet.singleton a),
    measure_biUnion_finset
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun a _ ↦ MeasurableSet.singleton a)]
  exact Finset.sum_congr rfl fun r _ ↦ hsing r

/-- Base product measure `(r, z) ~ aoPriTableMeasure θ_star T × laplacePiMeasure 0 b`. -/
noncomputable def aoPriBaseMeasure {K : ℕ} (ε : ℝ) (θ_star : Fin K → ℝ) (T : ℕ) :
    Measure (AoPriBase K T) :=
  (aoPriTableMeasure θ_star T).prod
    (InformationTheory.laplacePiMeasure (0 : ForestIdx K T → ℝ)
      (if 0 < ε then laplaceScale ε T else 1))

instance instIsProbabilityMeasureAoPriBase {K : ℕ} (ε : ℝ) (θ_star : Fin K → ℝ) (T : ℕ) :
    IsProbabilityMeasure (aoPriBaseMeasure ε θ_star T) := by
  have hb : 0 < (if 0 < ε then laplaceScale ε T else 1) := by
    split_ifs with hε
    · exact laplaceScale_pos hε T
    · exact one_pos
  have : IsProbabilityMeasure
      (InformationTheory.laplacePiMeasure (0 : ForestIdx K T → ℝ)
        (if 0 < ε then laplaceScale ε T else 1)) :=
    InformationTheory.isProbabilityMeasure_laplacePiMeasure hb _
  dsimp [aoPriBaseMeasure]; infer_instance

/-- Trajectory Markov kernel from `AoPriBase K T` to `RoundPrefix K T × (Fin K → ℝ)`. -/
noncomputable def baseRunKernel {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ) (T : ℕ) :
    Kernel (AoPriBase K T) (RoundPrefix K T × (Fin K → ℝ)) :=
  (forestRunKernel hK ε α β T).comap (fun b ↦ rawForestSums b.1 + b.2) measurable_rawForestSums_add

instance instIsMarkovKernelBaseRun {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (T : ℕ) : IsMarkovKernel (baseRunKernel hK ε α β T) := by
  dsimp [baseRunKernel]; infer_instance

/-- Horizon-$T$ joint trajectory probability measure of `AO-Pri-BAI` on `AoPriRun K T`. -/
noncomputable def aoPriMeasure {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (θ_star : Fin K → ℝ) (T : ℕ) : Measure (AoPriRun K T) :=
  aoPriBaseMeasure ε θ_star T ⊗ₘ baseRunKernel hK ε α β T

lemma aoPriMeasure_def {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (θ_star : Fin K → ℝ) (T : ℕ) :
    aoPriMeasure hK ε α β θ_star T =
      aoPriBaseMeasure ε θ_star T ⊗ₘ baseRunKernel hK ε α β T := rfl

instance instIsProbabilityMeasureAoPriMeasure {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ)
    (β : ℕ → ℝ) (θ_star : Fin K → ℝ) (T : ℕ) :
    IsProbabilityMeasure (aoPriMeasure hK ε α β θ_star T) := by
  rw [aoPriMeasure_def]; infer_instance

private lemma aoPriMeasure_map_fst {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (θ_star : Fin K → ℝ) (T : ℕ) :
    (aoPriMeasure hK ε α β θ_star T).map Prod.fst = aoPriBaseMeasure ε θ_star T :=
  Measure.fst_compProd _ _

/-- Marginal law of `runTable` under `aoPriMeasure`: i.i.d. product of Bernoulli arm laws. -/
theorem aoPriMeasure_map_runTable {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    {θ_star : Fin K → ℝ} (hθ : ∀ a, θ_star a ∈ Set.Icc (0 : ℝ) 1) (T : ℕ) :
    (aoPriMeasure hK ε α β θ_star T).map runTable =
      Measure.pi fun idx : Fin (K * T) ↦
        bernoulliMeasure true false ⟨θ_star (finProdFinEquiv.symm idx).1, hθ _⟩ := by
  have hb : 0 < (if 0 < ε then laplaceScale ε T else 1) := by
    split_ifs with hε
    · exact laplaceScale_pos hε T
    · exact one_pos
  have : IsProbabilityMeasure
      (InformationTheory.laplacePiMeasure (0 : ForestIdx K T → ℝ)
        (if 0 < ε then laplaceScale ε T else 1)) :=
    InformationTheory.isProbabilityMeasure_laplacePiMeasure hb _
  have hcomp : (runTable : AoPriRun K T → RewardTable K T) = Prod.fst ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_fst, aoPriMeasure_map_fst,
    ← Measure.fst, aoPriBaseMeasure, Measure.fst_prod, aoPriTableMeasure_eq_pi hθ T]

/-- Marginal law of `runNoise` under `aoPriMeasure`: i.i.d.
`laplacePiMeasure 0 (laplaceScale ε T)`. -/
theorem aoPriMeasure_map_runNoise {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε)
    (α : ℝ) (β : ℕ → ℝ) (θ_star : Fin K → ℝ) (T : ℕ) :
    (aoPriMeasure hK ε α β θ_star T).map runNoise =
      InformationTheory.laplacePiMeasure (0 : ForestIdx K T → ℝ) (laplaceScale ε T) := by
  have hb : 0 < laplaceScale ε T := laplaceScale_pos hε T
  have : IsProbabilityMeasure
      (InformationTheory.laplacePiMeasure (0 : ForestIdx K T → ℝ) (laplaceScale ε T)) :=
    InformationTheory.isProbabilityMeasure_laplacePiMeasure hb _
  have hcomp : (runNoise : AoPriRun K T → (ForestIdx K T → ℝ)) = Prod.snd ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map measurable_snd measurable_fst, aoPriMeasure_map_fst, ← Measure.snd]
  simp only [aoPriBaseMeasure, ite_eq_left hε, Measure.snd_prod]

private lemma aoPriMeasure_map_forest_prefix {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ)
    (β : ℕ → ℝ) (θ_star : Fin K → ℝ) (T : ℕ) :
    (aoPriMeasure hK ε α β θ_star T).map (fun ω ↦ (runForest ω, runPrefix ω)) =
      ((aoPriBaseMeasure ε θ_star T).map (fun b ↦ rawForestSums b.1 + b.2)) ⊗ₘ
        forestPrefixKernel hK ε α β T T := by
  ext E hE
  rw [Measure.map_apply (measurable_runForest.prodMk measurable_runPrefix) hE, aoPriMeasure_def,
    Measure.compProd_apply (hE.preimage (measurable_runForest.prodMk measurable_runPrefix)),
    Measure.compProd_apply hE,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hE) measurable_rawForestSums_add]
  refine lintegral_congr fun b ↦ ?_
  have hfst : (forestRunKernel hK ε α β T (rawForestSums b.1 + b.2)).map Prod.fst =
      forestPrefixKernel hK ε α β T T (rawForestSums b.1 + b.2) := by
    rw [forestRunKernel_def, Kernel.compProd_apply_eq_compProd_sectR]
    exact Measure.fst_compProd _ _
  have hpreim : Prod.mk b ⁻¹' ((fun ω : AoPriRun K T ↦ (runForest ω, runPrefix ω)) ⁻¹' E) =
      Prod.fst ⁻¹' (Prod.mk (rawForestSums b.1 + b.2) ⁻¹' E) := rfl
  rw [baseRunKernel, Kernel.comap_apply, hpreim,
    ← Measure.map_apply measurable_fst
      (hE.preimage (measurable_const.prodMk (f := fun _ : RoundPrefix K T ↦ rawForestSums b.1 + b.2)
        (g := fun p ↦ p) measurable_id)),
    hfst]

/-- Marginal law of `runTranscript` under `aoPriMeasure`: equals `Policy.interactionMeasure`. -/
theorem aoPriMeasure_map_runTranscript {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε)
    (α : ℝ) (β : ℕ → ℝ) {θ_star : Fin K → ℝ} (hθ : ∀ a, θ_star a ∈ Set.Icc (0 : ℝ) 1) (T : ℕ) :
    (aoPriMeasure hK ε α β θ_star T).map runTranscript =
      (aoPriPolicy hK ε α β T).interactionMeasure θ_star := by
  let ν := (aoPriBaseMeasure ε θ_star T).map (fun b ↦ rawForestSums b.1 + b.2)
  have hpair_map : (aoPriMeasure hK ε α β θ_star T).map Prod.snd =
      ν.bind (forestRunKernel hK ε α β T) := by
    ext E hE
    rw [Measure.map_apply measurable_snd hE, aoPriMeasure_def,
      Measure.compProd_apply (hE.preimage measurable_snd),
      Measure.bind_apply hE (Kernel.measurable _).aemeasurable,
      lintegral_map (Kernel.measurable_coe _ hE) measurable_rawForestSums_add]
    rfl
  have hcomp_tr : (runTranscript : AoPriRun K T → Transcript K T) =
      runPairToTranscript ∘ Prod.snd := rfl
  rw [hcomp_tr, ← Measure.map_map measurable_runPairToTranscript measurable_snd, hpair_map]
  have hb : 0 < laplaceScale ε T := laplaceScale_pos hε T
  let ν₀ := InformationTheory.laplacePiMeasure (0 : ForestIdx K T → ℝ) (laplaceScale ε T)
  have : IsProbabilityMeasure ν₀ := InformationTheory.isProbabilityMeasure_laplacePiMeasure hb _
  have hν_eq : ν = (aoPriTableMeasure θ_star T).bind (laplaceForestMechanism K T ε) := by
    ext B hB
    rw [Measure.map_apply measurable_rawForestSums_add hB, aoPriBaseMeasure]
    simp only [ite_eq_left hε]
    rw [Measure.prod_apply (hB.preimage measurable_rawForestSums_add),
      aoPriTableMeasure_eq_tableRewardPMF hθ T,
      Measure.bind_apply hB Measurable.of_discrete.aemeasurable]
    refine lintegral_congr fun r ↦ ?_
    have hmap_r : laplaceForestMechanism K T ε r = ν₀.map (fun z ↦ rawForestSums r + z) := by
      simp [ν₀, laplaceForestMechanism_def, add_comm]
    rw [hmap_r, Measure.map_apply (f := fun z ↦ rawForestSums r + z)
      (measurable_const.add measurable_id) hB]
    rfl
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_map' (aoPriBaseMeasure ε θ_star T) measurable_rawForestSums_add
  have : IsProbabilityMeasure (ν.bind (forestRunKernel hK ε α β T)) :=
    isProbabilityMeasure_bind (Kernel.measurable _).aemeasurable
      (ae_of_all _ fun _ ↦ inferInstance)
  have : IsProbabilityMeasure ((ν.bind (forestRunKernel hK ε α β T)).map runPairToTranscript) :=
    isProbabilityMeasure_map' _ measurable_runPairToTranscript
  have : IsProbabilityMeasure ((aoPriPolicy hK ε α β T).interactionMeasure θ_star) :=
    (aoPriPolicy hK ε α β T).isProbabilityMeasure_interactionMeasure_of_mem_Icc hθ
  have hsing : ∀ tr : Transcript K T,
      ((ν.bind (forestRunKernel hK ε α β T)).map runPairToTranscript).real {tr} =
        ((aoPriPolicy hK ε α β T).interactionMeasure θ_star).real {tr} := by
    intro tr
    rw [(aoPriPolicy hK ε α β T).interactionMeasure_real_eq_sum_tableTranscriptMeasure hθ {tr},
      measureReal_def,
      Measure.map_apply measurable_runPairToTranscript (MeasurableSet.singleton tr),
      Measure.bind_apply ((MeasurableSet.singleton tr).preimage measurable_runPairToTranscript)
        (Kernel.measurable _).aemeasurable,
      hν_eq, Measure.lintegral_bind Measurable.of_discrete.aemeasurable
        (Kernel.measurable_coe _
          ((MeasurableSet.singleton tr).preimage measurable_runPairToTranscript)).aemeasurable,
      aoPriTableMeasure_eq_tableRewardPMF hθ T, lintegral_fintype]
    simp_rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      tableRewardPMF_apply_eq hθ]
    rw [ENNReal.toReal_sum fun r _ ↦ ENNReal.mul_ne_top (by
      have : IsProbabilityMeasure (laplaceForestMechanism K T ε r) :=
        InformationTheory.isProbabilityMeasure_laplacePiMeasure hb _
      have hlt : ∫⁻ y, forestRunKernel hK ε α β T y (runPairToTranscript ⁻¹' {tr})
          ∂laplaceForestMechanism K T ε r ≤ 1 :=
        (lintegral_mono fun _ ↦ prob_le_one).trans_eq (by simp)
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hlt) ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((isProbDist_tableRewardProb hθ).nonneg r),
      mul_comm, aoPriPolicy_tableTranscriptMeasure_eq_bind hK hε α β T r, measureReal_def,
      Measure.bind_apply (MeasurableSet.singleton tr)
        (measurable_forestTranscriptMeasure hK ε α β T).aemeasurable]
    congr 1; refine congrArg ENNReal.toReal (lintegral_congr fun y ↦ ?_)
    rw [forestTranscriptMeasure_def, Measure.map_apply measurable_runPairToTranscript
      (MeasurableSet.singleton tr)]
  ext S _
  have huniv : S = ⋃ tr ∈ S.toFinite.toFinset, ({tr} : Set (Transcript K T)) := by ext tr; simp
  rw [huniv, measure_biUnion_finset
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun a _ ↦ MeasurableSet.singleton a),
    measure_biUnion_finset
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun a _ ↦ MeasurableSet.singleton a)]
  refine Finset.sum_congr rfl fun tr _ ↦ ?_
  have htr := hsing tr
  rw [measureReal_def, measureReal_def] at htr
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp htr

/-! ### 4. Good Event 2 -/

/-- Good Event 2: every running private mean $m_{\cdot, t}$ ($t \le T$), every sampled challenger
$\theta'_t \in \mathrm{Alt}(\hat{\theta}_t) \subseteq (0, 1)^K$, and the final recommendation draw
$\hat{\theta}_{T+1}$ lie in $(0, 1)^K$. -/
def goodEvent2 (K T : ℕ) [NeZero K] : Set (AoPriRun K T) :=
  {ω | (∀ t ≤ T, runPrivMean ω t ∈ paramSpace K) ∧
       (∀ s : Fin T, runChallenger ω s ∈ altForArm K (bestArm (runPrivMean ω s.val))) ∧
       runFinal ω ∈ paramSpace K}

lemma mem_goodEvent2_iff {K T : ℕ} [NeZero K] {ω : AoPriRun K T} :
    ω ∈ goodEvent2 K T ↔
      (∀ t ≤ T, runPrivMean ω t ∈ paramSpace K) ∧
      (∀ s : Fin T, runChallenger ω s ∈ altForArm K (bestArm (runPrivMean ω s.val))) ∧
      runFinal ω ∈ paramSpace K := Iff.rfl

lemma runChallenger_mem_paramSpace_of_goodEvent2 {K T : ℕ} [NeZero K] {ω : AoPriRun K T}
    (hω : ω ∈ goodEvent2 K T) (s : Fin T) : runChallenger ω s ∈ paramSpace K :=
  (mem_altForArm_iff.mp (hω.2.1 s)).1

private lemma measurableSet_prefixChallengers_mem_alt {K T : ℕ} [NeZero K] (y : ForestIdx K T → ℝ)
    (k : ℕ) :
    MeasurableSet {pre : RoundPrefix K k |
      ∀ i : Fin k, prefixChallenger pre i ∈ altForArm K (bestArm (forestMeanAt y pre i.val))} := by
  have heq : {pre : RoundPrefix K k |
      ∀ i : Fin k, prefixChallenger pre i ∈ altForArm K (bestArm (forestMeanAt y pre i.val))} =
      ⋂ i : Fin k, ⋃ h : Fin K,
        {pre | bestArm (forestMeanAt y pre i.val) = h} ∩
          {pre | prefixChallenger pre i ∈ altForArm K h} := by ext pre; simp
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun h ↦ ?_
  have hm : Measurable fun pre : RoundPrefix K k ↦ forestMeanAt y pre i.val :=
    Measurable.of_eval fun a ↦
      measurable_comp₂ (f := fun y' pre ↦ forestMeanAt y' pre i.val a)
        (g₁ := fun _ ↦ y) (g₂ := fun pre ↦ pre)
        (measurable_forestMeanAt k i.val a) measurable_const measurable_id
  exact ((MeasurableSet.singleton h).preimage (measurable_bestArm.comp hm)).inter
    ((measurableSet_altForArm K h).preimage (measurable_fst.comp (measurable_prefixDraw i)))

private lemma ae_forestPrefixKernel_challengers {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ)
    (β : ℕ → ℝ) (T : ℕ) (y : ForestIdx K T → ℝ) :
    ∀ (k : ℕ), ∀ᵐ pre ∂forestPrefixKernel hK ε α β T k y,
      ∀ i : Fin k, prefixChallenger pre i ∈ altForArm K (bestArm (forestMeanAt y pre i.val))
  | 0 => ae_of_all _ fun _ i ↦ i.elim0
  | k + 1 => by
    rw [forestPrefixKernel_succ, Kernel.compProd_apply_eq_compProd_sectR]
    have ih := ae_forestPrefixKernel_challengers hK ε α β T y k
    have hstep : ∀ pre : RoundPrefix K k,
        ∀ᵐ d ∂Kernel.sectR (forestRoundStepKernel hK ε α β T k) y pre,
          d.1 ∈ altForArm K (bestArm (forestPrivMean y pre)) := fun pre ↦ by
      have hprob : Kernel.sectR (forestRoundStepKernel hK ε α β T k) y pre
          (altForArm K (bestArm (forestPrivMean y pre)) ×ˢ Set.univ) = 1 := by
        rw [Kernel.sectR_apply, forestRoundStepKernel_apply, Measure.prod_prod,
          challengerGibbsMeasure_altForArm, measure_univ, mul_one]
      have hmeas : MeasurableSet
          (altForArm K (bestArm (forestPrivMean y pre)) ×ˢ (Set.univ : Set (Fin K))) :=
        (measurableSet_altForArm K _).prod MeasurableSet.univ
      filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff hmeas).mpr hprob)] with d hd
      exact hd.1
    have hmeas_prod : MeasurableSet {p : RoundPrefix K k × RoundDraw K |
        (∀ i : Fin k,
          prefixChallenger p.1 i ∈ altForArm K (bestArm (forestMeanAt y p.1 i.val))) ∧
        p.2.1 ∈ altForArm K (bestArm (forestPrivMean y p.1))} := by
      have h2 : MeasurableSet {p : RoundPrefix K k × RoundDraw K |
          p.2.1 ∈ altForArm K (bestArm (forestPrivMean y p.1))} := by
        have heq : {p : RoundPrefix K k × RoundDraw K |
            p.2.1 ∈ altForArm K (bestArm (forestPrivMean y p.1))} =
            ⋃ h : Fin K, {p | bestArm (forestPrivMean y p.1) = h} ∩
              {p | p.2.1 ∈ altForArm K h} := by ext p; simp
        rw [heq]
        refine MeasurableSet.iUnion fun h ↦ ?_
        have hm : Measurable fun p : RoundPrefix K k × RoundDraw K ↦ forestPrivMean y p.1 :=
          Measurable.of_eval fun a ↦
            measurable_comp₂ (f := fun y' pre ↦ forestPrivMean y' pre a)
              (measurable_forestPrivMean (T := T) (k := k) a)
              measurable_const measurable_fst
        exact ((MeasurableSet.singleton h).preimage (measurable_bestArm.comp hm)).inter
          ((measurableSet_altForArm K h).preimage (measurable_fst.comp measurable_snd))
      exact ((measurableSet_prefixChallengers_mem_alt y k).preimage measurable_fst).inter h2
    have hprod := Measure.ae_compProd_of_ae_ae hmeas_prod (by
      filter_upwards [ih] with pre hpre
      filter_upwards [hstep pre] with d hd
      exact ⟨hpre, hd⟩)
    filter_upwards [hprod] with ⟨pre, d⟩ ⟨hpre, hd⟩ i
    refine Fin.lastCases ?_ ?_ i
    · simpa [prefixChallenger_snoc_last, forestMeanAt_snoc_of_le, forestMeanAt_self] using hd
    · intro j
      simpa [prefixChallenger_snoc_castSucc, forestMeanAt_snoc_of_le _ _ _ j.isLt.le] using hpre j

lemma measurableSet_goodEvent2 (K T : ℕ) [NeZero K] : MeasurableSet (goodEvent2 K T) := by
  have h1 : MeasurableSet {ω : AoPriRun K T | ∀ t ≤ T, runPrivMean ω t ∈ paramSpace K} := by
    have heq : {ω : AoPriRun K T | ∀ t ≤ T, runPrivMean ω t ∈ paramSpace K} = Set.univ :=
      Set.eq_univ_of_forall fun ω t _ ↦ runPrivMean_mem_paramSpace ω t
    rw [heq]; exact MeasurableSet.univ
  have h2 : MeasurableSet {ω : AoPriRun K T |
      ∀ s : Fin T, runChallenger ω s ∈ altForArm K (bestArm (runPrivMean ω s.val))} := by
    have heq : {ω : AoPriRun K T |
        ∀ s : Fin T, runChallenger ω s ∈ altForArm K (bestArm (runPrivMean ω s.val))} =
        ⋂ s : Fin T, ⋃ h : Fin K,
          {ω | bestArm (runPrivMean ω s.val) = h} ∩
            {ω | runChallenger ω s ∈ altForArm K h} := by ext ω; simp
    rw [heq]
    refine MeasurableSet.iInter fun s ↦ MeasurableSet.iUnion fun h ↦ ?_
    exact ((MeasurableSet.singleton h).preimage
      (measurable_bestArm.comp (Measurable.of_eval fun a ↦ measurable_runPrivMean s.val a))).inter
      ((measurableSet_altForArm K h).preimage (measurable_runChallenger s))
  exact h1.inter (h2.inter ((measurableSet_paramSpace K).preimage measurable_runFinal))

/-- Almost every trajectory under `aoPriMeasure` satisfies `goodEvent2 K T`. -/
theorem ae_aoPriMeasure_goodEvent2 {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (θ_star : Fin K → ℝ) (T : ℕ) :
    ∀ᵐ ω ∂aoPriMeasure hK ε α β θ_star T, ω ∈ goodEvent2 K T := by
  have hstep : ∀ b : AoPriBase K T, ∀ᵐ p ∂baseRunKernel hK ε α β T b,
      (∀ s : Fin T, prefixChallenger p.1 s ∈
        altForArm K (bestArm (forestMeanAt (rawForestSums b.1 + b.2) p.1 s.val))) ∧
      p.2 ∈ paramSpace K := fun b ↦ by
    set y := rawForestSums b.1 + b.2
    change ∀ᵐ p ∂forestRunKernel hK ε α β T y, _
    rw [forestRunKernel_def, Kernel.compProd_apply_eq_compProd_sectR]
    have h1 := ae_forestPrefixKernel_challengers hK ε α β T y T
    have h2 : ∀ pre : RoundPrefix K T,
        ∀ᵐ θf ∂Kernel.sectR (forestFinalKernel ε T) y pre, θf ∈ paramSpace K := fun pre ↦ by
      have hprob : Kernel.sectR (forestFinalKernel ε T) y pre (paramSpace K) = 1 := by
        rw [Kernel.sectR_apply, forestFinalKernel_apply, finalGibbsMeasure_paramSpace]
      exact ae_iff.mpr ((prob_compl_eq_zero_iff (measurableSet_paramSpace K)).mpr hprob)
    exact Measure.ae_compProd_of_ae_ae
      (((measurableSet_prefixChallengers_mem_alt y T).preimage measurable_fst).inter
        ((measurableSet_paramSpace K).preimage measurable_snd))
      (by filter_upwards [h1] with pre hpre; filter_upwards [h2 pre] with θf hθf; exact ⟨hpre, hθf⟩)
  have hmeas : MeasurableSet {ω : AoPriRun K T |
      (∀ s : Fin T, runChallenger ω s ∈ altForArm K (bestArm (runPrivMean ω s.val))) ∧
      runFinal ω ∈ paramSpace K} := by
    have hc : MeasurableSet {ω : AoPriRun K T |
        ∀ s : Fin T, runChallenger ω s ∈ altForArm K (bestArm (runPrivMean ω s.val))} := by
      have heq : {ω : AoPriRun K T |
          ∀ s : Fin T, runChallenger ω s ∈ altForArm K (bestArm (runPrivMean ω s.val))} =
          ⋂ s : Fin T, ⋃ h : Fin K,
            {ω | bestArm (runPrivMean ω s.val) = h} ∩
              {ω | runChallenger ω s ∈ altForArm K h} := by ext ω; simp
      rw [heq]
      refine MeasurableSet.iInter fun s ↦ MeasurableSet.iUnion fun h ↦ ?_
      exact ((MeasurableSet.singleton h).preimage
        (measurable_bestArm.comp (Measurable.of_eval fun a ↦ measurable_runPrivMean s.val a))).inter
        ((measurableSet_altForArm K h).preimage (measurable_runChallenger s))
    exact hc.inter ((measurableSet_paramSpace K).preimage measurable_runFinal)
  rw [aoPriMeasure_def]
  have hprod := Measure.ae_compProd_of_ae_ae (μ := aoPriBaseMeasure ε θ_star T)
    hmeas (ae_of_all _ hstep)
  filter_upwards [hprod] with ω ⟨hc, hf⟩
  exact ⟨fun t _ ↦ runPrivMean_mem_paramSpace ω t, hc, hf⟩

/-- Under `aoPriMeasure hK ε α β θ_star T`, `goodEvent2 K T` holds with probability $1$. -/
theorem aoPriMeasure_goodEvent2 {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (θ_star : Fin K → ℝ) (T : ℕ) :
    (aoPriMeasure hK ε α β θ_star T).real (goodEvent2 K T) = 1 := by
  have h1 : aoPriMeasure hK ε α β θ_star T (goodEvent2 K T) = 1 :=
    (prob_compl_eq_zero_iff (measurableSet_goodEvent2 K T)).mp
      (ae_iff.mp (ae_aoPriMeasure_goodEvent2 hK ε α β θ_star T))
  rw [measureReal_def, h1, ENNReal.toReal_one]

/-! ### 5. Martingale-Difference Sub-Gaussian MGF Bounds -/

private lemma adaHedgeCumGap_congr_prefix {E : Type*} [Fintype E] [Nonempty E]
    {ℓ ℓ' : ℕ → E → ℝ} :
    ∀ {k : ℕ}, (∀ j < k, ℓ j = ℓ' j) → adaHedgeCumGap ℓ k = adaHedgeCumGap ℓ' k
  | 0, _ => by rw [adaHedgeCumGap_zero, adaHedgeCumGap_zero]
  | k + 1, h => by
    have ih := adaHedgeCumGap_congr_prefix (ℓ := ℓ) (ℓ' := ℓ') fun j hj ↦
      h j (Nat.lt_succ_of_lt hj)
    have hcum : cumExpertLoss ℓ k = cumExpertLoss ℓ' k := by
      ext e; simp only [cumExpertLoss_def]
      exact Finset.sum_congr rfl fun j hj ↦
        congrFun (h j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))) e
    simp only [adaHedgeCumGap_succ, ih, hcum, h k (Nat.lt_succ_self k)]

private lemma adaHedgeForecaster_congr_prefix {E : Type*} [Fintype E] [Nonempty E]
    {ℓ ℓ' : ℕ → E → ℝ} {k : ℕ} (h : ∀ j < k, ℓ j = ℓ' j) :
    adaHedgeForecaster ℓ k = adaHedgeForecaster ℓ' k := by
  have hcum : cumExpertLoss ℓ k = cumExpertLoss ℓ' k := by
    ext e; simp only [cumExpertLoss_def]
    exact Finset.sum_congr rfl fun j hj ↦ congrFun (h j (Finset.mem_range.mp hj)) e
  rw [adaHedgeForecaster_def, adaHedgeForecaster_def, adaHedgeCumGap_congr_prefix h, hcum]

private noncomputable def prefixAdaWeight {K T k : ℕ} [NeZero K] (ε : ℝ)
    (y : ForestIdx K T → ℝ) (pre : RoundPrefix K k) (i : ℕ) (a : Fin K) : ℝ :=
  (adaHedgeForecaster (forestAdaLossSeq ε y pre) i a).toReal

private lemma prefixAdaWeight_self {K T k : ℕ} [NeZero K] (ε : ℝ) (y : ForestIdx K T → ℝ)
    (pre : RoundPrefix K k) :
    prefixAdaWeight ε y pre k = forestAdaWeight ε y pre := rfl

private lemma prefixAdaWeight_snoc_of_le {K T k : ℕ} [NeZero K] (ε : ℝ) (y : ForestIdx K T → ℝ)
    (pre : RoundPrefix K k) (d : RoundDraw K) {i : ℕ} (hi : i ≤ k) :
    prefixAdaWeight ε y (k := k + 1) (pre, d) i = prefixAdaWeight ε y pre i := by
  ext a
  simp only [prefixAdaWeight]
  rw [adaHedgeForecaster_congr_prefix]
  intro j hj
  have hjk : j < k := hj.trans_le hi
  have hjk1 : j < k + 1 := Nat.lt_succ_of_lt hjk
  ext b
  simp only [forestAdaLossSeq_def, hjk, hjk1, ↓reduceDIte]
  have hch : prefixChallenger (k := k + 1) (pre, d) ⟨j, hjk1⟩ = prefixChallenger pre ⟨j, hjk⟩ :=
    prefixChallenger_snoc_castSucc pre d ⟨j, hjk⟩
  rw [hch, forestMeanAt_snoc_of_le y pre d hjk.le]

private lemma isProbDist_prefixAdaWeight {K T k : ℕ} [NeZero K] (ε : ℝ) (y : ForestIdx K T → ℝ)
    (pre : RoundPrefix K k) (i : ℕ) : IsProbDist (prefixAdaWeight ε y pre i) :=
  isProbDist_iff.mpr ⟨fun _ ↦ ENNReal.toReal_nonneg,
    (adaHedgeForecaster (forestAdaLossSeq ε y pre) i).sum_toReal_eq_one⟩

/-- Step distribution $q_{s+1} \otimes \hat{\lambda}_{s+1}$ given step-$s$ mean $m$ and AdaHedge
design $\lambda$. -/
noncomputable def stepDrawMeasure {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (s : ℕ) (m lam : Fin K → ℝ) (hlam : IsProbDist lam) : Measure (RoundDraw K) :=
  (challengerGibbsMeasure hK ε (β (s + 1)) (bestArm m) lam m).prod
    (playedPMF α (s + 1) lam hlam).toMeasure

instance instIsProbabilityMeasureStepDraw {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (s : ℕ) (m lam : Fin K → ℝ) (hlam : IsProbDist lam) :
    IsProbabilityMeasure (stepDrawMeasure hK ε α β s m lam hlam) := by
  dsimp [stepDrawMeasure]; infer_instance

private lemma stepDrawMeasure_congr_lam {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (s : ℕ) (m : Fin K → ℝ) {lam₁ lam₂ : Fin K → ℝ} (hlam₁ : IsProbDist lam₁)
    (hlam₂ : IsProbDist lam₂) (heq : lam₁ = lam₂) :
    stepDrawMeasure hK ε α β s m lam₁ hlam₁ = stepDrawMeasure hK ε α β s m lam₂ hlam₂ := by
  subst heq; rfl

private noncomputable def stepSumInc {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (T : ℕ) (g : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → RoundDraw K → ℝ)
    (y : ForestIdx K T → ℝ) (k : ℕ) (hk : k < T) (pre : RoundPrefix K k) (d : RoundDraw K) : ℝ :=
  let m := forestPrivMean y pre
  let lam := forestAdaWeight ε y pre
  g ⟨k, hk⟩ m lam d -
    ∫ d', g ⟨k, hk⟩ m lam d' ∂stepDrawMeasure hK ε α β k m lam (isProbDist_forestAdaWeight ε y pre)

private noncomputable def stepPartSum {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (T : ℕ) (g : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → RoundDraw K → ℝ)
    (y : ForestIdx K T → ℝ) (k : ℕ) (hk : k ≤ T) (pre : RoundPrefix K k) : ℝ :=
  ∑ i : Fin k,
    let m := forestMeanAt y pre i.val
    let lam := prefixAdaWeight ε y pre i.val
    g ⟨i.val, i.isLt.trans_le hk⟩ m lam (prefixDraw pre i) -
      ∫ d', g ⟨i.val, i.isLt.trans_le hk⟩ m lam d'
        ∂stepDrawMeasure hK ε α β i.val m lam (isProbDist_prefixAdaWeight ε y pre i.val)

/-- General martingale-difference sub-Gaussian MGF theorem along `aoPriMeasure`: if at each step
$s < T$, `g s m lam d` lies almost surely in `[a s m lam, a s m lam + C s]` under
`stepDrawMeasure`, then the sum of conditionally centered increments has sub-Gaussian MGF with
variance proxy `∑ s, (C s / 2) ^ 2`. -/
theorem hasSubgaussianMGF_aoPriMeasure_sum {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (θ_star : Fin K → ℝ) (T : ℕ)
    (g : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → RoundDraw K → ℝ)
    (hg : ∀ s : Fin T,
      Measurable fun x : ↑(paramSpace K) × (Fin K → ℝ) × RoundDraw K ↦ g s x.1.1 x.2.1 x.2.2)
    (a : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → ℝ) (C : Fin T → ℝ≥0)
    (hbdd : ∀ (s : Fin T) (m : Fin K → ℝ) (_ : m ∈ paramSpace K) (lam : Fin K → ℝ)
      (hlam : IsProbDist lam),
      ∀ᵐ d ∂stepDrawMeasure hK ε α β s.val m lam hlam,
        g s m lam d ∈ Set.Icc (a s m lam) (a s m lam + C s)) :
    HasSubgaussianMGF
      (fun ω : AoPriRun K T ↦ ∑ s : Fin T,
        (g s (runPrivMean ω s.val) (runAdaWeight ε ω s.val) (runChallenger ω s, runActions ω s) -
          ∫ d, g s (runPrivMean ω s.val) (runAdaWeight ε ω s.val) d
            ∂stepDrawMeasure hK ε α β s.val (runPrivMean ω s.val) (runAdaWeight ε ω s.val)
              (isProbDist_runAdaWeight ε ω s.val)))
      (∑ s : Fin T, (C s / 2) ^ 2)
      (aoPriMeasure hK ε α β θ_star T) := by
  have hpart_succ : ∀ (y : ForestIdx K T → ℝ) (k : ℕ) (hk1 : k + 1 ≤ T) (pre : RoundPrefix K k)
      (d : RoundDraw K),
      stepPartSum hK ε α β T g y (k + 1) hk1 (pre, d) =
        stepPartSum hK ε α β T g y k (Nat.le_of_succ_le hk1) pre +
          stepSumInc hK ε α β T g y k hk1 pre d := by
    intro y k hk1 pre d
    dsimp only [stepPartSum]
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_le : i.val ≤ k := i.isLt.le
      have hdr : prefixDraw (k := k + 1) (pre, d) i.castSucc = prefixDraw pre i :=
        Prod.ext (prefixChallenger_snoc_castSucc pre d i) (prefixAction_snoc_castSucc pre d i)
      have hm_eq : forestMeanAt y (k := k + 1) (pre, d) i.val = forestMeanAt y pre i.val :=
        forestMeanAt_snoc_of_le y pre d hi_le
      have hlam_eq : prefixAdaWeight ε y (k := k + 1) (pre, d) i.val =
          prefixAdaWeight ε y pre i.val := prefixAdaWeight_snoc_of_le ε y pre d hi_le
      simp only [Fin.val_castSucc, hdr]
      congr 1
      · rw [hm_eq, hlam_eq]
      · have hstep_eq : stepDrawMeasure hK ε α β i.val
            (forestMeanAt y (k := k + 1) (pre, d) i.val)
            (prefixAdaWeight ε y (k := k + 1) (pre, d) i.val)
            (isProbDist_prefixAdaWeight ε y (k := k + 1) (pre, d) i.val) =
          stepDrawMeasure hK ε α β i.val (forestMeanAt y pre i.val)
            (prefixAdaWeight ε y pre i.val) (isProbDist_prefixAdaWeight ε y pre i.val) := by
          rw [hm_eq]
          exact stepDrawMeasure_congr_lam hK ε α β i.val _ _ _ hlam_eq
        rw [hstep_eq]
        exact integral_congr_ae (ae_of_all _ fun d' ↦ by rw [hm_eq, hlam_eq])
    · have hdr : prefixDraw (k := k + 1) (pre, d) (Fin.last k) = d :=
        Prod.ext (prefixChallenger_snoc_last pre d) (prefixAction_snoc_last pre d)
      have hm_eq : forestMeanAt y (k := k + 1) (pre, d) k = forestPrivMean y pre :=
        (forestMeanAt_snoc_of_le y pre d le_rfl).trans (forestMeanAt_self y pre)
      have hlam_eq : prefixAdaWeight ε y (k := k + 1) (pre, d) k = forestAdaWeight ε y pre :=
        (prefixAdaWeight_snoc_of_le ε y pre d le_rfl).trans (prefixAdaWeight_self ε y pre)
      simp only [Fin.val_last, hdr, stepSumInc]
      congr 1
      · rw [hm_eq, hlam_eq]
      · have hstep_eq : stepDrawMeasure hK ε α β k
            (forestMeanAt y (k := k + 1) (pre, d) k)
            (prefixAdaWeight ε y (k := k + 1) (pre, d) k)
            (isProbDist_prefixAdaWeight ε y (k := k + 1) (pre, d) k) =
          stepDrawMeasure hK ε α β k (forestPrivMean y pre)
            (forestAdaWeight ε y pre) (isProbDist_forestAdaWeight ε y pre) := by
          rw [hm_eq]
          exact stepDrawMeasure_congr_lam hK ε α β k _ _ _ hlam_eq
        rw [hstep_eq]
        exact integral_congr_ae (ae_of_all _ fun d' ↦ by rw [hm_eq, hlam_eq])
  -- Joint measurability of `stepSumInc` and `stepPartSum` in `(y, pre, d)` / `(y, pre)`
  have hmeas_inc : ∀ (k : ℕ) (hk : k < T),
      Measurable fun p : ((ForestIdx K T → ℝ) × RoundPrefix K k) × RoundDraw K ↦
        stepSumInc hK ε α β T g p.1.1 k hk p.1.2 p.2 := fun k hk ↦ by
    have hm_sub : Measurable fun q : (ForestIdx K T → ℝ) × RoundPrefix K k ↦
        (⟨forestPrivMean q.1 q.2, forestPrivMean_mem_paramSpace q.1 q.2⟩ : ↑(paramSpace K)) :=
      Measurable.subtype_mk (Measurable.of_eval fun b ↦ measurable_forestPrivMean b)
    have hlam_q : Measurable fun q : (ForestIdx K T → ℝ) × RoundPrefix K k ↦
        forestAdaWeight ε q.1 q.2 :=
      Measurable.of_eval fun b ↦ measurable_forestAdaWeight ε b
    let rawG (q : (ForestIdx K T → ℝ) × RoundPrefix K k) (d : RoundDraw K) : ℝ :=
      g ⟨k, hk⟩ (forestPrivMean q.1 q.2) (forestAdaWeight ε q.1 q.2) d
    have hrawG : Measurable (Function.uncurry rawG) :=
      (hg ⟨k, hk⟩).comp
        ((hm_sub.comp measurable_fst).prodMk ((hlam_q.comp measurable_fst).prodMk measurable_snd))
    have hexp : Measurable fun q : (ForestIdx K T → ℝ) × RoundPrefix K k ↦
        ∫ d', rawG q d' ∂forestRoundStepKernel hK ε α β T k q :=
      (hrawG.stronglyMeasurable.integral_kernel_prod_right).measurable
    exact measurable_comp₂ (f := (· - ·)) measurable_sub hrawG (hexp.comp measurable_fst)
  have hmeas_part : ∀ (k : ℕ),
      ∀ hk : k ≤ T, Measurable fun q : (ForestIdx K T → ℝ) × RoundPrefix K k ↦
        stepPartSum hK ε α β T g q.1 k hk q.2 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (fun q : (ForestIdx K T → ℝ) × RoundPrefix K 0 ↦
          stepPartSum hK ε α β T g q.1 0 hk q.2) = fun _ ↦ 0 := by ext; simp [stepPartSum]
      rw [h0]; exact measurable_const
    | succ k ih =>
      intro hk1
      let Q := (ForestIdx K T → ℝ) × (RoundPrefix K k × RoundDraw K)
      have heq : (fun q : Q ↦ stepPartSum hK ε α β T g q.1 (k + 1) hk1 q.2) =
          fun q : Q ↦ stepPartSum hK ε α β T g q.1 k (Nat.le_of_succ_le hk1) q.2.1 +
            stepSumInc hK ε α β T g q.1 k hk1 q.2.1 q.2.2 := by
        ext ⟨y, pre, d⟩; exact hpart_succ y k hk1 pre d
      rw [heq]
      refine measurable_comp₂ (α := Q) (f := (· + ·))
        (g₁ := fun q : Q ↦ stepPartSum hK ε α β T g q.1 k (Nat.le_of_succ_le hk1) q.2.1)
        (g₂ := fun q : Q ↦ stepSumInc hK ε α β T g q.1 k hk1 q.2.1 q.2.2)
        measurable_add ?_ ?_
      · exact measurable_comp₂ (α := Q)
          (f := fun y pre ↦ stepPartSum hK ε α β T g y k (Nat.le_of_succ_le hk1) pre)
          (g₁ := fun q : Q ↦ q.1) (g₂ := fun q : Q ↦ q.2.1)
          (ih (Nat.le_of_succ_le hk1)) measurable_fst (measurable_fst.comp measurable_snd)
      · exact measurable_comp₃ (α := Q)
          (f := fun y pre d ↦ stepSumInc hK ε α β T g y k hk1 pre d)
          (g₁ := fun q : Q ↦ q.1) (g₂ := fun q : Q ↦ q.2.1) (g₃ := fun q : Q ↦ q.2.2)
          (hmeas_inc k hk1)
          measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  -- For every fixed noisy forest `y`, prove boundedness and sub-Gaussian MGF by induction on `k`
  have hind : ∀ (y : ForestIdx K T → ℝ) (k : ℕ) (hk : k ≤ T),
      (∀ᵐ pre ∂forestPrefixKernel hK ε α β T k y,
        |stepPartSum hK ε α β T g y k hk pre| ≤ ∑ i : Fin k, (C ⟨i.val, i.isLt.trans_le hk⟩ : ℝ)) ∧
      HasSubgaussianMGF (stepPartSum hK ε α β T g y k hk)
        (∑ i : Fin k, (C ⟨i.val, i.isLt.trans_le hk⟩ / 2) ^ 2)
        (forestPrefixKernel hK ε α β T k y) := by
    intro y k
    induction k with
    | zero =>
      intro hk
      have hprob0 : IsProbabilityMeasure (forestPrefixKernel hK ε α β T 0 y) :=
        (instIsMarkovKernelForestPrefix hK ε α β T 0).isProbabilityMeasure y
      have h0 : stepPartSum hK ε α β T g y 0 hk = fun _ ↦ 0 := by ext; simp [stepPartSum]
      rw [h0]
      exact ⟨ae_of_all _ fun _ ↦ by simp, by simp⟩
    | succ k ih =>
      intro hk1
      have hk := Nat.le_of_succ_le hk1
      obtain ⟨hbdd_k, hsub_k⟩ := ih hk
      have hprob_k : IsProbabilityMeasure (forestPrefixKernel hK ε α β T k y) :=
        (instIsMarkovKernelForestPrefix hK ε α β T k).isProbabilityMeasure y
      have hprob_k1 : IsProbabilityMeasure (forestPrefixKernel hK ε α β T (k + 1) y) :=
        (instIsMarkovKernelForestPrefix hK ε α β T (k + 1)).isProbabilityMeasure y
      let η_y := Kernel.sectR (forestRoundStepKernel hK ε α β T k) y
      have hker_eq : forestPrefixKernel hK ε α β T (k + 1) y =
          forestPrefixKernel hK ε α β T k y ⊗ₘ η_y := by
        rw [forestPrefixKernel_succ, Kernel.compProd_apply_eq_compProd_sectR]
      have hinc_step : ∀ pre : RoundPrefix K k,
          (∀ᵐ d ∂η_y pre, |stepSumInc hK ε α β T g y k hk1 pre d| ≤ (C ⟨k, hk1⟩ : ℝ)) ∧
          ∀ t : ℝ, ∫ d, Real.exp (t * stepSumInc hK ε α β T g y k hk1 pre d) ∂(η_y pre) ≤
            Real.exp ((((C ⟨k, hk1⟩ / 2) ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
        intro pre
        set m := forestPrivMean y pre
        set lam := forestAdaWeight ε y pre
        have hm : m ∈ paramSpace K := forestPrivMean_mem_paramSpace y pre
        have hlam : IsProbDist lam := isProbDist_forestAdaWeight ε y pre
        have hη : η_y pre = stepDrawMeasure hK ε α β k m lam hlam := by
          simp [η_y, Kernel.sectR_apply, forestRoundStepKernel_apply, stepDrawMeasure, m, lam]
        have hae_Icc := hbdd ⟨k, hk1⟩ m hm lam hlam
        rw [← hη] at hae_Icc
        have hg_meas : Measurable (g ⟨k, hk1⟩ m lam) :=
          (hg ⟨k, hk1⟩).comp
            ((measurable_const (a := (⟨m, hm⟩ : ↑(paramSpace K)))).prodMk
              ((measurable_const (a := lam)).prodMk measurable_id))
        have hg_int : Integrable (g ⟨k, hk1⟩ m lam) (η_y pre) :=
          Integrable.of_mem_Icc _ _ hg_meas.aemeasurable hae_Icc
        have hmean_Icc : (∫ d', g ⟨k, hk1⟩ m lam d' ∂(η_y pre)) ∈
            Set.Icc (a ⟨k, hk1⟩ m lam) (a ⟨k, hk1⟩ m lam + C ⟨k, hk1⟩) := by
          refine ⟨?_, ?_⟩
          · have hle := integral_mono_ae (integrable_const (a ⟨k, hk1⟩ m lam)) hg_int
              (by filter_upwards [hae_Icc] with d hd; exact hd.1)
            simpa using hle
          · have hle := integral_mono_ae hg_int
              (integrable_const (a ⟨k, hk1⟩ m lam + C ⟨k, hk1⟩))
              (by filter_upwards [hae_Icc] with d hd; exact hd.2)
            simpa using hle
        have hae_abs : ∀ᵐ d ∂(η_y pre),
            |stepSumInc hK ε α β T g y k hk1 pre d| ≤ (C ⟨k, hk1⟩ : ℝ) := by
          filter_upwards [hae_Icc] with d hd
          change |g ⟨k, hk1⟩ m lam d -
            ∫ d', g ⟨k, hk1⟩ m lam d' ∂stepDrawMeasure hK ε α β k m lam hlam| ≤ _
          rw [← hη]
          exact abs_le.mpr ⟨by linarith [hd.1, hmean_Icc.2], by linarith [hd.2, hmean_Icc.1]⟩
        have hsub_step := hasSubgaussianMGF_of_mem_Icc (μ := η_y pre) hg_meas.aemeasurable hae_Icc
        have hnorm_eq : ((‖(a ⟨k, hk1⟩ m lam + C ⟨k, hk1⟩) - a ⟨k, hk1⟩ m lam‖₊ / 2) ^ 2 : ℝ≥0) =
            (C ⟨k, hk1⟩ / 2) ^ 2 := by ext; simp [add_sub_cancel_left]
        rw [hnorm_eq] at hsub_step
        refine ⟨hae_abs, fun t ↦ ?_⟩
        have hmgf := hsub_step.mgf_le t
        rw [ProbabilityTheory.mgf] at hmgf
        simpa only [stepSumInc, m, lam, ← hη] using hmgf
      have hmeas_part_y : Measurable (stepPartSum hK ε α β T g y k hk) :=
        measurable_comp₂ (α := RoundPrefix K k)
          (f := fun y' pre ↦ stepPartSum hK ε α β T g y' k hk pre)
          (g₁ := fun _ ↦ y) (g₂ := fun pre ↦ pre)
          (hmeas_part k hk) measurable_const measurable_id
      have hmeas_inc_y : Measurable fun p : RoundPrefix K k × RoundDraw K ↦
          stepSumInc hK ε α β T g y k hk1 p.1 p.2 :=
        measurable_comp₃ (α := RoundPrefix K k × RoundDraw K)
          (f := fun y' pre d ↦ stepSumInc hK ε α β T g y' k hk1 pre d)
          (g₁ := fun _ : RoundPrefix K k × RoundDraw K ↦ y)
          (g₂ := fun p : RoundPrefix K k × RoundDraw K ↦ p.1)
          (g₃ := fun p : RoundPrefix K k × RoundDraw K ↦ p.2)
          (hmeas_inc k hk1) measurable_const measurable_fst measurable_snd
      have hmeas_part_y1 : Measurable (stepPartSum hK ε α β T g y (k + 1) hk1) :=
        measurable_comp₂ (α := RoundPrefix K (k + 1))
          (f := fun y' pre1 ↦ stepPartSum hK ε α β T g y' (k + 1) hk1 pre1)
          (g₁ := fun _ ↦ y) (g₂ := fun pre1 ↦ pre1)
          (hmeas_part (k + 1) hk1) measurable_const measurable_id
      have hbdd_k1 : ∀ᵐ pre1 ∂forestPrefixKernel hK ε α β T (k + 1) y,
          |stepPartSum hK ε α β T g y (k + 1) hk1 pre1| ≤
            ∑ i : Fin (k + 1), (C ⟨i.val, i.isLt.trans_le hk1⟩ : ℝ) := by
        rw [hker_eq]
        have hmeas_set : MeasurableSet {p : RoundPrefix K k × RoundDraw K |
            |stepPartSum hK ε α β T g y k hk p.1| ≤
              (∑ i : Fin k, (C ⟨i.val, i.isLt.trans_le hk⟩ : ℝ)) ∧
            |stepSumInc hK ε α β T g y k hk1 p.1 p.2| ≤ (C ⟨k, hk1⟩ : ℝ)} :=
          (measurableSet_le (hmeas_part_y.comp measurable_fst).norm measurable_const).inter
            (measurableSet_le hmeas_inc_y.norm measurable_const)
        have hprod := Measure.ae_compProd_of_ae_ae hmeas_set (by
          filter_upwards [hbdd_k] with pre hpre
          filter_upwards [(hinc_step pre).1] with d hd
          exact ⟨hpre, hd⟩)
        filter_upwards [hprod] with ⟨pre, d⟩ ⟨hpre, hd⟩
        rw [hpart_succ y k hk1 pre d, Fin.sum_univ_castSucc]
        exact (abs_add_le _ _).trans (add_le_add hpre hd)
      have hint_k1 : ∀ t : ℝ, Integrable
          (fun pre1 ↦ Real.exp (t * stepPartSum hK ε α β T g y (k + 1) hk1 pre1))
          (forestPrefixKernel hK ε α β T (k + 1) y) := fun t ↦ by
        let B := ∑ i : Fin (k + 1), (C ⟨i.val, i.isLt.trans_le hk1⟩ : ℝ)
        refine Integrable.of_mem_Icc 0 (Real.exp (|t| * B))
          (Real.measurable_exp.comp (measurable_const.mul hmeas_part_y1)).aemeasurable ?_
        filter_upwards [hbdd_k1] with pre1 hpre1
        refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
        calc t * stepPartSum hK ε α β T g y (k + 1) hk1 pre1
            ≤ |t * stepPartSum hK ε α β T g y (k + 1) hk1 pre1| := le_abs_self _
          _ = |t| * |stepPartSum hK ε α β T g y (k + 1) hk1 pre1| := abs_mul _ _
          _ ≤ |t| * B := mul_le_mul_of_nonneg_left hpre1 (abs_nonneg t)
      refine ⟨hbdd_k1, ⟨hint_k1, fun t ↦ ?_⟩⟩
      rw [ProbabilityTheory.mgf, hker_eq, Measure.integral_compProd (hker_eq ▸ hint_k1 t)]
      have hpoint : ∀ pre : RoundPrefix K k,
          (∫ d, Real.exp (t * stepPartSum hK ε α β T g y (k + 1) hk1 (pre, d)) ∂(η_y pre)) ≤
          Real.exp (t * stepPartSum hK ε α β T g y k hk pre) *
            Real.exp ((((C ⟨k, hk1⟩ / 2) ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) := fun pre ↦ by
        simp_rw [hpart_succ y k hk1 pre, mul_add, Real.exp_add]
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ((hinc_step pre).2 t) (Real.exp_pos _).le
      have hmgf_k := hsub_k.mgf_le t
      rw [ProbabilityTheory.mgf] at hmgf_k
      calc ∫ pre, ∫ d, Real.exp (t * stepPartSum hK ε α β T g y (k + 1) hk1 (pre, d))
              ∂(η_y pre) ∂forestPrefixKernel hK ε α β T k y
          ≤ ∫ pre, Real.exp (t * stepPartSum hK ε α β T g y k hk pre) *
              Real.exp ((((C ⟨k, hk1⟩ / 2) ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2)
              ∂forestPrefixKernel hK ε α β T k y := by
            refine integral_mono_of_nonneg
              (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
              ((hsub_k.integrable_exp_mul t).mul_const _) (ae_of_all _ hpoint)
        _ = (∫ pre, Real.exp (t * stepPartSum hK ε α β T g y k hk pre)
              ∂forestPrefixKernel hK ε α β T k y) *
              Real.exp ((((C ⟨k, hk1⟩ / 2) ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) :=
            integral_mul_const _ _
        _ ≤ Real.exp (((∑ i : Fin k, (C ⟨i.val, i.isLt.trans_le hk⟩ / 2) ^ 2 : ℝ≥0) : ℝ) *
              t ^ 2 / 2) *
              Real.exp ((((C ⟨k, hk1⟩ / 2) ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hmgf_k (Real.exp_pos _).le
        _ = Real.exp (((∑ i : Fin (k + 1),
              (C ⟨i.val, i.isLt.trans_le hk1⟩ / 2) ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
            rw [← Real.exp_add, Fin.sum_univ_castSucc, NNReal.coe_add, add_mul, add_div]
            rfl
  -- Integrate the horizon-`T` bound over `y ~ ν_y` via `aoPriMeasure_map_forest_prefix`
  let ν_y := (aoPriBaseMeasure ε θ_star T).map (fun b ↦ rawForestSums b.1 + b.2)
  have : IsProbabilityMeasure ν_y :=
    isProbabilityMeasure_map' (aoPriBaseMeasure ε θ_star T) measurable_rawForestSums_add
  let S_pair : (ForestIdx K T → ℝ) × RoundPrefix K T → ℝ :=
    fun q ↦ stepPartSum hK ε α β T g q.1 T le_rfl q.2
  have hS_meas : Measurable S_pair := hmeas_part T le_rfl
  have hbdd_pair : ∀ᵐ q ∂(ν_y ⊗ₘ forestPrefixKernel hK ε α β T T),
      |S_pair q| ≤ ∑ s : Fin T, (C s : ℝ) := by
    have hmeas_set : MeasurableSet {q : (ForestIdx K T → ℝ) × RoundPrefix K T |
        |S_pair q| ≤ ∑ s : Fin T, (C s : ℝ)} :=
      measurableSet_le hS_meas.norm measurable_const
    exact Measure.ae_compProd_of_ae_ae hmeas_set (ae_of_all _ fun y ↦ (hind y T le_rfl).1)
  have hsub_pair : HasSubgaussianMGF S_pair (∑ s : Fin T, (C s / 2) ^ 2)
      (ν_y ⊗ₘ forestPrefixKernel hK ε α β T T) := by
    have hint_pair : ∀ t : ℝ, Integrable (fun q ↦ Real.exp (t * S_pair q))
        (ν_y ⊗ₘ forestPrefixKernel hK ε α β T T) := fun t ↦ by
      let B := ∑ s : Fin T, (C s : ℝ)
      refine Integrable.of_mem_Icc 0 (Real.exp (|t| * B))
        (Real.measurable_exp.comp (measurable_const.mul hS_meas)).aemeasurable ?_
      filter_upwards [hbdd_pair] with q hq
      refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
      calc t * S_pair q ≤ |t * S_pair q| := le_abs_self _
        _ = |t| * |S_pair q| := abs_mul _ _
        _ ≤ |t| * B := mul_le_mul_of_nonneg_left hq (abs_nonneg t)
    refine ⟨hint_pair, fun t ↦ ?_⟩
    rw [ProbabilityTheory.mgf, Measure.integral_compProd (hint_pair t)]
    calc ∫ y, ∫ pre, Real.exp (t * S_pair (y, pre)) ∂forestPrefixKernel hK ε α β T T y ∂ν_y
        ≤ ∫ _, Real.exp (((∑ s : Fin T, (C s / 2) ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) ∂ν_y := by
          refine integral_mono_of_nonneg
            (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
            (integrable_const _) (ae_of_all _ fun y ↦ ?_)
          have hmgf := (hind y T le_rfl).2.mgf_le t
          rwa [ProbabilityTheory.mgf] at hmgf
      _ = Real.exp (((∑ s : Fin T, (C s / 2) ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
          rw [integral_const, probReal_univ, one_smul]
  rw [← aoPriMeasure_map_forest_prefix hK ε α β θ_star T] at hsub_pair
  refine (hsub_pair.of_map (measurable_runForest.prodMk measurable_runPrefix).aemeasurable).congr
    (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Function.comp_apply, S_pair, stepPartSum]
  exact Finset.sum_congr rfl fun s _ ↦ rfl

/-- Sub-Gaussian MGF bound for `(runPullCount ω a t : ℝ) - ∑ s ∈ range t, runPlayedWeight ε α ω s a`
with variance proxy `t * (1 / 4)` for every $t \le T$. -/
theorem hasSubgaussianMGF_pullCount_sub_playedWeight {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ)
    (β : ℕ → ℝ) (θ_star : Fin K → ℝ) {T t : ℕ} (ht : t ≤ T) (a : Fin K) :
    HasSubgaussianMGF
      (fun ω : AoPriRun K T ↦
        (runPullCount ω a t : ℝ) - ∑ s ∈ Finset.range t, runPlayedWeight ε α ω s a)
      ((t : ℝ≥0) * (1 / 4 : ℝ≥0))
      (aoPriMeasure hK ε α β θ_star T) := by
  let g : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → RoundDraw K → ℝ :=
    fun s _ _ d ↦ if s.val < t then (if d.2 = a then 1 else 0) else 0
  let C : Fin T → ℝ≥0 := fun s ↦ if s.val < t then 1 else 0
  have hg : ∀ s : Fin T,
      Measurable fun x : ↑(paramSpace K) × (Fin K → ℝ) × RoundDraw K ↦ g s x.1.1 x.2.1 x.2.2 := by
    intro s; dsimp only [g]
    split_ifs
    · exact Measurable.ite ((MeasurableSet.singleton a).preimage
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        measurable_const measurable_const
    · exact measurable_const
  have hsub := hasSubgaussianMGF_aoPriMeasure_sum hK ε α β θ_star T g hg
    (fun _ _ _ ↦ 0) C fun s _ _ _ _ ↦ ae_of_all _ fun d ↦ by
      dsimp only [g, C]; split_ifs <;> norm_num
  have hvar : (∑ s : Fin T, (C s / 2) ^ 2) = (t : ℝ≥0) * (1 / 4 : ℝ≥0) := by
    have hterm : ∀ s : Fin T, (C s / 2) ^ 2 = if s.val < t then (1 / 4 : ℝ≥0) else 0 := fun s ↦ by
      dsimp only [C]; split_ifs <;> norm_num
    simp_rw [hterm, ← Finset.sum_filter]
    have hcard : (Finset.univ.filter (fun s : Fin T ↦ s.val < t)).card = t :=
      (Finset.card_bij (fun (s : Fin T) _ ↦ s.val)
        (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le ht⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
        (Finset.card_range t)
    simp [hcard]
  rw [hvar] at hsub
  refine hsub.congr (ae_of_all _ fun ω ↦ ?_)
  have hexp : ∀ (s : Fin T) (m lam : Fin K → ℝ) (hlam : IsProbDist lam),
      (∫ d, g s m lam d ∂stepDrawMeasure hK ε α β s.val m lam hlam) =
        if s.val < t then playedWeight α (s.val + 1) lam a else 0 := by
    intro s m lam hlam
    dsimp only [g]
    split_ifs
    · rw [stepDrawMeasure]
      have hprod_eq : ∀ d : RoundDraw K,
          (if d.2 = a then (1 : ℝ) else 0) =
            Set.indicator (Set.univ ×ˢ ({a} : Set (Fin K))) (fun _ ↦ (1 : ℝ)) d := by
        intro ⟨_, b⟩
        by_cases hba : b = a <;> simp [Set.indicator, hba]
      simp_rw [hprod_eq]
      rw [integral_indicator (MeasurableSet.univ.prod (MeasurableSet.singleton a)),
        integral_const, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ,
        Measure.prod_prod, measure_univ, one_mul,
        PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton a), toReal_playedPMF_apply]
    · simp
  simp_rw [hexp, Finset.sum_sub_distrib]
  congr 1
  · exact (runPullCount_cast_eq_sum ω a t).symm
  · rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun (s : Fin T) _ ↦ s.val)
      (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le ht⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      (fun _ _ ↦ rfl)

/-- Sub-Gaussian MGF bound for challenger-function martingale differences along `aoPriMeasure`. -/
theorem hasSubgaussianMGF_challenger_fn {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (θ_star : Fin K → ℝ) (T : ℕ)
    (f : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → (Fin K → ℝ) → ℝ)
    (hf : ∀ s : Fin T,
      Measurable fun x : ↑(paramSpace K) × (Fin K → ℝ) × (Fin K → ℝ) ↦ f s x.1.1 x.2.1 x.2.2)
    (C : Fin T → ℝ≥0)
    (hbdd : ∀ (s : Fin T) (m : Fin K → ℝ), m ∈ paramSpace K → ∀ (lam : Fin K → ℝ),
      IsProbDist lam → ∀ θ ∈ altForArm K (bestArm m), f s m lam θ ∈ Set.Icc (0 : ℝ) (C s)) :
    HasSubgaussianMGF
      (fun ω : AoPriRun K T ↦ ∑ s : Fin T,
        (f s (runPrivMean ω s.val) (runAdaWeight ε ω s.val) (runChallenger ω s) -
          ∫ θ, f s (runPrivMean ω s.val) (runAdaWeight ε ω s.val) θ
            ∂challengerGibbsMeasure hK ε (β (s.val + 1)) (bestArm (runPrivMean ω s.val))
              (runAdaWeight ε ω s.val) (runPrivMean ω s.val)))
      (∑ s : Fin T, (C s / 2) ^ 2)
      (aoPriMeasure hK ε α β θ_star T) := by
  let g : Fin T → (Fin K → ℝ) → (Fin K → ℝ) → RoundDraw K → ℝ :=
    fun s m lam d ↦ f s m lam d.1
  have hg : ∀ s : Fin T,
      Measurable fun x : ↑(paramSpace K) × (Fin K → ℝ) × RoundDraw K ↦ g s x.1.1 x.2.1 x.2.2 :=
    fun s ↦ (hf s).comp
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have hg_bdd : ∀ (s : Fin T) (m : Fin K → ℝ) (hm : m ∈ paramSpace K) (lam : Fin K → ℝ)
      (hlam : IsProbDist lam),
      ∀ᵐ d ∂stepDrawMeasure hK ε α β s.val m lam hlam,
        g s m lam d ∈ Set.Icc (0 : ℝ) (0 + C s) := by
    intro s m hm lam hlam
    have hprob : stepDrawMeasure hK ε α β s.val m lam hlam
        (altForArm K (bestArm m) ×ˢ Set.univ) = 1 := by
      rw [stepDrawMeasure, Measure.prod_prod, challengerGibbsMeasure_altForArm,
        measure_univ, mul_one]
    have hmeas : MeasurableSet (altForArm K (bestArm m) ×ˢ (Set.univ : Set (Fin K))) :=
      (measurableSet_altForArm K _).prod MeasurableSet.univ
    filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff hmeas).mpr hprob)] with d hd
    simpa [g] using hbdd s m hm lam hlam d.1 hd.1
  have hsub := hasSubgaussianMGF_aoPriMeasure_sum hK ε α β θ_star T g hg (fun _ _ _ ↦ 0) C hg_bdd
  refine hsub.congr (ae_of_all _ fun ω ↦ Finset.sum_congr rfl fun s _ ↦ ?_)
  congr 1
  have hfst : (stepDrawMeasure hK ε α β s.val (runPrivMean ω s.val) (runAdaWeight ε ω s.val)
      (isProbDist_runAdaWeight ε ω s.val)).map Prod.fst =
    challengerGibbsMeasure hK ε (β (s.val + 1)) (bestArm (runPrivMean ω s.val))
      (runAdaWeight ε ω s.val) (runPrivMean ω s.val) := by
    rw [stepDrawMeasure]; exact Measure.fst_prod
  have hmeas_θ : Measurable fun θ : Fin K → ℝ ↦
      f s (runPrivMean ω s.val) (runAdaWeight ε ω s.val) θ :=
    (hf s).comp
      ((measurable_const (a := (⟨runPrivMean ω s.val, runPrivMean_mem_paramSpace ω s.val⟩ :
          ↑(paramSpace K)))).prodMk
        ((measurable_const (a := runAdaWeight ε ω s.val)).prodMk measurable_id))
  rw [← hfst, integral_map measurable_fst.aemeasurable hmeas_θ.aestronglyMeasurable]

end Papers.arxiv_2610_04600
