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

public import Papers.arxiv_2610_04600.ForestMechanism

import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Causal Policy Realization of `AO-Pri-BAI` and Theorem 5.1 ($\varepsilon$-DP)

This module constructs the causal `Policy K T` realization `aoPriPolicy` of Algorithm 1
(`AO-Pri-BAI`), establishes the exact post-processing factorization
`aoPriPolicy_tableTranscriptMeasure_eq_bind` through `laplaceForestMechanism`, and proves
Theorem 5.1 (`\label{thm:DP}`, pure $\varepsilon$-differential privacy of `AO-Pri-BAI` for every
horizon $T$) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_04600.seqArmReward`, `Papers.arxiv_2610_04600.seqNoisySum`,
  `Papers.arxiv_2610_04600.seqNoisySum_eq_privatePrefixSum`:
  sequential tree-update prefix sums and their exact identity with `LaplaceTree.privatePrefixSum`.
- `Papers.arxiv_2610_04600.seqRunKernel`, `Papers.arxiv_2610_04600.aoPriSeqMeasure`,
  `Papers.arxiv_2610_04600.aoPriPolicy`:
  causal sequential `Policy K T` realization of Algorithm 1 (`AO-Pri-BAI`).
- `Papers.arxiv_2610_04600.forestTranscriptMeasure`,
  `Papers.arxiv_2610_04600.aoPriPolicy_tableTranscriptMeasure_eq_bind`,
  `Papers.arxiv_2610_04600.isEpsDP_aoPriPolicy`:
  reward-table post-processing factorization and Theorem 5.1.

## Source correspondence

From `arXiv:2610.04600v1`:
- `Sections/methodology.tex`, Algorithm 1
  & Theorem 5.1: `aoPriPolicy`, `isEpsDP_aoPriPolicy`.
- `Appendix/privacy_proof.tex`, lines 70–189:
  `aoPriPolicy_tableTranscriptMeasure_eq_bind`, `isEpsDP_aoPriPolicy`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_04600

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-- Sequential reward of the $s$-th pull ($1 \le s \le N_{a, k}$) of arm $a$ along `(pre, x)`. -/
def seqArmReward {K T k : ℕ} (x : Fin T → Bool) (pre : RoundPrefix K k) (a : Fin K) (s : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦
      prefixAction pre i = a ∧
      (Finset.univ.filter (fun j : Fin k ↦ j.val < i.val ∧ prefixAction pre j = a)).card + 1 = s),
    if hi : i.val < T then (if x ⟨i.val, hi⟩ then 1 else 0) else 0

/-- Sequential noisy prefix sum computed by updating the Laplace forest along `(pre, x)`. -/
def seqNoisySum {K T k : ℕ} (z : ForestIdx K T → ℝ) (x : Fin T → Bool)
    (pre : RoundPrefix K k) (a : Fin K) : ℝ :=
  (∑ s ∈ Finset.Icc 1 (prefixPullCount pre a), seqArmReward x pre a s) +
    ∑ u ∈ prefixNodes (treeDepth T) (prefixPullCount pre a), z (a, u)

/-- Exact identity between `seqNoisySum` and `LaplaceTree.privatePrefixSum` on `runUpdates`. -/
theorem seqNoisySum_eq_privatePrefixSum {K T k : ℕ} (z : ForestIdx K T → ℝ) (x : Fin T → Bool)
    (hk : k ≤ T) (pre : RoundPrefix K k) (a : Fin K) :
    seqNoisySum z x pre a =
      privatePrefixSum
        (runUpdates (buildTree (treeDepth T) (fun u ↦ z (a, u)))
          (seqArmReward x pre a) (prefixPullCount pre a))
        (prefixPullCount pre a) := by
  have hn : prefixPullCount pre a ≤ 2 ^ treeDepth T := by
    calc prefixPullCount pre a ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      _ ≤ T := hk
      _ ≤ treeLeaves T := le_treeLeaves T
  exact (privatePrefixSum_runUpdates_buildTree hn (fun u ↦ z (a, u)) (seqArmReward x pre a)).symm

private lemma seqArmReward_extractSeqRewards_eq {K T k : ℕ} (r : RewardTable K T)
    (A : Fin T → Fin K) (hk : k ≤ T) (pre : RoundPrefix K k)
    (hpre : ∀ i : Fin k, prefixAction pre i = A ⟨i.val, i.isLt.trans_le hk⟩)
    (a : Fin K) {s : ℕ} (hs : s ∈ Finset.Icc 1 (prefixPullCount pre a)) :
    seqArmReward (extractSeqRewards r A) pre a s =
      if hsT : s - 1 < T then (if r (tableCell a ⟨s - 1, hsT⟩) then 1 else 0) else 0 := by
  obtain ⟨hs1, hsk⟩ := Finset.mem_Icc.mp hs
  have hsT : s - 1 < T := by
    have hle : prefixPullCount pre a ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    omega
  rw [dite_eq_left hsT]
  let pulls : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ prefixAction pre i = a)
  let rank (i : Fin k) : ℕ :=
    (Finset.univ.filter (fun j : Fin k ↦ j.val < i.val ∧ prefixAction pre j = a)).card
  have hrank_lt : ∀ i ∈ pulls, rank i < pulls.card := fun i hi ↦ by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2⟩
    · have hi' := heq ▸ hi; simp at hi'
  have hrank_mono : ∀ {i₁ i₂ : Fin k}, i₁ ∈ pulls → i₁.val < i₂.val → rank i₁ < rank i₂ :=
    fun {i₁ i₂} hi₁ hlt ↦ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        (Finset.mem_filter.mp hj).2.1.trans hlt, (Finset.mem_filter.mp hj).2.2⟩,
       fun hEq ↦ by
         have hmem : i₁ ∈ Finset.univ.filter
             (fun j : Fin k ↦ j.val < i₂.val ∧ prefixAction pre j = a) :=
           Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hlt, (Finset.mem_filter.mp hi₁).2⟩
         have h' := hEq ▸ hmem; simp at h'⟩)
  have hrank_inj : Set.InjOn rank pulls := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    rcases lt_trichotomy i₁.val i₂.val with hlt | hval | hgt
    · exact absurd heq (ne_of_lt (hrank_mono hi₁ hlt))
    · exact Fin.ext hval
    · exact absurd heq (ne_of_gt (hrank_mono hi₂ hgt))
  have himg : pulls.image rank = Finset.range pulls.card :=
    Finset.eq_of_subset_of_card_le
      (fun m hm ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_range.mpr (hrank_lt i hi))
      (by rw [Finset.card_range, Finset.card_image_of_injOn hrank_inj])
  have hmem_range : s - 1 ∈ pulls.image rank := by
    rw [himg, Finset.mem_range]; change s - 1 < prefixPullCount pre a; omega
  obtain ⟨i₀, hi₀, hrank₀⟩ := Finset.mem_image.mp hmem_range
  have hi₀_a : prefixAction pre i₀ = a := (Finset.mem_filter.mp hi₀).2
  have hfilt : Finset.univ.filter (fun i : Fin k ↦ prefixAction pre i = a ∧ rank i + 1 = s) =
      {i₀} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨hia, hr⟩ ↦ hrank_inj (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hia⟩) hi₀
      (by omega), fun h ↦ by subst h; exact ⟨hi₀_a, by omega⟩⟩
  change ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ prefixAction pre i = a ∧ rank i + 1 = s), _ = _
  have hi₀T : i₀.val < T := i₀.isLt.trans_le hk
  rw [hfilt, Finset.sum_singleton, dite_eq_left hi₀T, extractSeqRewards_apply, ← hpre i₀, hi₀_a]
  have hloc : localPullIdx A ⟨i₀.val, hi₀T⟩ = ⟨s - 1, hsT⟩ := by
    ext
    simp only [localPullIdx_val, armPullCount_def]
    have hcard_eq :
        (Finset.univ.filter (fun u : Fin T ↦ u.val < i₀.val ∧ A u = A ⟨i₀.val, hi₀T⟩)).card =
          rank i₀ := by
      refine Finset.card_bij
        (fun (u : Fin T) hu ↦ (⟨u.val, (Finset.mem_filter.mp hu).2.1.trans i₀.isLt⟩ : Fin k))
        (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun j hj ↦ ?_)
      · obtain ⟨-, hul, hua⟩ := Finset.mem_filter.mp hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hul, ?_⟩
        rw [hpre ⟨u.val, hul.trans i₀.isLt⟩, hua, ← hpre i₀, hi₀_a]
      · obtain ⟨-, hjl, hja⟩ := Finset.mem_filter.mp hj
        refine ⟨⟨j.val, hjl.trans_le (i₀.isLt.le.trans hk)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl, ?_⟩, rfl⟩
        rw [← hpre j, hja, ← hi₀_a, hpre i₀]
    rw [hcard_eq, hrank₀]
  rw [hloc]

private lemma seqNoisySum_extractSeqRewards_eq_forestNoisySum {K T k : ℕ}
    (r : RewardTable K T) (z : ForestIdx K T → ℝ) (A : Fin T → Fin K) (hk : k ≤ T)
    (pre : RoundPrefix K k)
    (hpre : ∀ i : Fin k, prefixAction pre i = A ⟨i.val, i.isLt.trans_le hk⟩) (a : Fin K) :
    seqNoisySum z (extractSeqRewards r A) pre a =
      forestNoisySum (rawForestSums r + z) pre a := by
  set n := prefixPullCount pre a
  have hn_le_T : n ≤ T :=
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k)).trans hk
  have hn_pow : n ≤ 2 ^ treeDepth T := hn_le_T.trans (le_treeLeaves T)
  let y (s : ℕ) : ℝ :=
    if hs : 1 ≤ s ∧ s ≤ T then (if r (tableCell a ⟨s - 1, by omega⟩) then 1 else 0) else 0
  have hraw_u : ∀ u : TreeNode (treeDepth T),
      rawForestSums r (a, u) = ∑ s ∈ Finset.Icc (nodeLeft u) (nodeRight u), y s := by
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
  have hsum_seq : ∑ s ∈ Finset.Icc 1 n, seqArmReward (extractSeqRewards r A) pre a s =
      ∑ s ∈ Finset.Icc 1 n, y s := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [seqArmReward_extractSeqRewards_eq r A hk pre hpre a hs]
    obtain ⟨hs1, hsn⟩ := Finset.mem_Icc.mp hs
    have hsT : s ≤ T := hsn.trans hn_le_T
    have hsT' : s - 1 < T := by omega
    simp [y, hs1, hsT, hsT']
  rw [seqNoisySum, hsum_seq, ← sum_prefixNodes_eq_sum_Icc hn_pow y, forestNoisySum_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Pi.add_apply, hraw_u u]

/-- Sequential private empirical mean $m_{a, k}$ computed along `(z, x, pre)`. -/
noncomputable def seqPrivMean {K T k : ℕ} (z : ForestIdx K T → ℝ) (x : Fin T → Bool)
    (pre : RoundPrefix K k) (a : Fin K) : ℝ :=
  privMeanEst (seqNoisySum z x pre a) (prefixPullCount pre a)

lemma seqPrivMean_mem_paramSpace {K T k : ℕ} (z : ForestIdx K T → ℝ) (x : Fin T → Bool)
    (pre : RoundPrefix K k) : seqPrivMean z x pre ∈ paramSpace K :=
  mem_paramSpace_iff.mpr fun _ ↦ privMeanEst_mem_Ioo _ _

private lemma measurable_seqPrivMean {K T k : ℕ} (x : Fin T → Bool) (a : Fin K) :
    Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K k ↦ seqPrivMean p.1 x p.2 a := by
  refine measurable_from_fintype_addCommMonoid
    (g := fun p : (ForestIdx K T → ℝ) × RoundPrefix K k ↦ prefixAction p.2)
    ((measurable_prefixAction_tuple k).comp measurable_snd)
    (f := fun p A ↦
      let N := (Finset.univ.filter (fun i : Fin k ↦ A i = a)).card
      let raw := ∑ s ∈ Finset.Icc 1 N, ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦
          A i = a ∧ (Finset.univ.filter (fun j : Fin k ↦ j.val < i.val ∧ A j = a)).card + 1 = s),
        if hi : i.val < T then (if x ⟨i.val, hi⟩ then (1 : ℝ) else 0) else 0
      privMeanEst (raw + ∑ u ∈ prefixNodes (treeDepth T) N, p.1 (a, u)) N) fun A ↦ ?_
  simp_rw [privMeanEst_eq, clipToCount_def]
  have hsum : Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K k ↦
      ∑ u ∈ prefixNodes (treeDepth T) (Finset.univ.filter (fun i : Fin k ↦ A i = a)).card,
        p.1 (a, u) :=
    Finset.measurable_sum _ fun u _ ↦ (measurable_pi_apply (a, u)).comp measurable_fst
  exact (measurable_const.add (measurable_const.min
    (measurable_const.max (measurable_const.add hsum)))).div measurable_const

/-- Running sequential private mean $m_{\cdot, i}$ at step $i \le k$ along `(z, x, pre)`. -/
noncomputable def seqMeanAt {K T : ℕ} (z : ForestIdx K T → ℝ) (x : Fin T → Bool) :
    {k : ℕ} → RoundPrefix K k → ℕ → Fin K → ℝ
  | 0, (), _ => fun _ ↦ 1 / 2
  | k + 1, (pre, d), i =>
    if i ≤ k then seqMeanAt z x pre i else seqPrivMean z x (k := k + 1) (pre, d)

@[simp]
lemma seqMeanAt_self {K T : ℕ} (z : ForestIdx K T → ℝ) (x : Fin T → Bool) :
    ∀ {k : ℕ} (pre : RoundPrefix K k), seqMeanAt z x pre k = seqPrivMean z x pre
  | 0, () => by ext a; simp [seqMeanAt, seqPrivMean, seqNoisySum, prefixPullCount]
  | k + 1, (pre, d) => by simp [seqMeanAt]

lemma seqMeanAt_mem_paramSpace {K T : ℕ} (z : ForestIdx K T → ℝ) (x : Fin T → Bool) :
    ∀ {k : ℕ} (pre : RoundPrefix K k) (i : ℕ), seqMeanAt z x pre i ∈ paramSpace K
  | 0, (), _ => mem_paramSpace_iff.mpr fun _ ↦ by simp [seqMeanAt]; norm_num
  | k + 1, (pre, d), i => by
    dsimp only [seqMeanAt]; split_ifs
    · exact seqMeanAt_mem_paramSpace z x pre i
    · exact seqPrivMean_mem_paramSpace z x (k := k + 1) (pre, d)

private lemma measurable_seqMeanAt {K T : ℕ} (x : Fin T → Bool) :
    ∀ (k i : ℕ) (a : Fin K),
      Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K k ↦ seqMeanAt p.1 x p.2 i a
  | 0, _, _ => measurable_const
  | k + 1, i, a => by
    by_cases hi : i ≤ k
    · have heq : (fun p : (ForestIdx K T → ℝ) × (RoundPrefix K k × RoundDraw K) ↦
          seqMeanAt p.1 x (k := k + 1) p.2 i a) =
          fun p ↦ seqMeanAt p.1 x p.2.1 i a := by ext ⟨z, pre, d⟩; simp [seqMeanAt, hi]
      rw [heq]; exact (measurable_seqMeanAt x k i a).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    · have heq : (fun p : (ForestIdx K T → ℝ) × (RoundPrefix K k × RoundDraw K) ↦
          seqMeanAt p.1 x (k := k + 1) p.2 i a) =
          fun p ↦ seqPrivMean p.1 x (k := k + 1) p.2 a := by
        ext ⟨z, pre, d⟩; simp [seqMeanAt, hi]
      rw [heq]; exact measurable_seqPrivMean x (k := k + 1) a

/-- Sequential AdaHedge loss sequence $\ell_0, \dots, \ell_{k-1}$ along `(z, x, pre)`. -/
noncomputable def seqAdaLossSeq {K T k : ℕ} (ε : ℝ) (z : ForestIdx K T → ℝ) (x : Fin T → Bool)
    (pre : RoundPrefix K k) (i : ℕ) (a : Fin K) : ℝ :=
  if hi : i < k then
    adaLoss ε (prefixChallenger pre ⟨i, hi⟩) (seqMeanAt z x pre i) a
  else 0

private lemma measurable_seqAdaLossSeq {K T k : ℕ} (ε : ℝ) (x : Fin T → Bool)
    (i : ℕ) (a : Fin K) :
    Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K k ↦
      seqAdaLossSeq ε p.1 x p.2 i a := by
  by_cases hi : i < k
  · simp only [seqAdaLossSeq, hi, ↓reduceDIte]
    by_cases hε : 0 < ε
    · simp_rw [adaLoss_of_pos hε]
      refine measurable_const.sub ((measurable_bernoulliDiv hε.le ?_ ?_ ?_).div measurable_const)
      · exact ((measurable_pi_apply a).comp measurable_fst).comp
          ((measurable_prefixDraw ⟨i, hi⟩).comp measurable_snd)
      · exact measurable_seqMeanAt x k i a
      · intro p; exact mem_paramSpace_iff.mp (seqMeanAt_mem_paramSpace _ _ _ _) a
    · have h0 : ∀ p : (ForestIdx K T → ℝ) × RoundPrefix K k,
          adaLoss ε (prefixChallenger p.2 ⟨i, hi⟩) (seqMeanAt p.1 x p.2 i) a = 0 :=
        fun _ ↦ ite_eq_right hε
      simp_rw [h0]; exact measurable_const
  · simp only [seqAdaLossSeq, hi, ↓reduceDIte]; exact measurable_const

/-- Sequential AdaHedge sampling design $\lambda_{k+1}$ along `(z, x, pre)`. -/
noncomputable def seqAdaWeight {K T k : ℕ} [NeZero K] (ε : ℝ) (z : ForestIdx K T → ℝ)
    (x : Fin T → Bool) (pre : RoundPrefix K k) (a : Fin K) : ℝ :=
  (adaHedgeForecaster (seqAdaLossSeq ε z x pre) k a).toReal

lemma isProbDist_seqAdaWeight {K T k : ℕ} [NeZero K] (ε : ℝ) (z : ForestIdx K T → ℝ)
    (x : Fin T → Bool) (pre : RoundPrefix K k) : IsProbDist (seqAdaWeight ε z x pre) :=
  isProbDist_iff.mpr ⟨fun _ ↦ ENNReal.toReal_nonneg,
    (adaHedgeForecaster (seqAdaLossSeq ε z x pre) k).sum_toReal_eq_one⟩

/-- One-round sequential transition kernel given reward sequence `x : Fin T → Bool`. -/
noncomputable def seqRoundStepKernel {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    {T : ℕ} (x : Fin T → Bool) (k : ℕ) :
    Kernel ((ForestIdx K T → ℝ) × RoundPrefix K k) (RoundDraw K) where
  toFun p :=
    let m := seqPrivMean p.1 x p.2
    let lam := seqAdaWeight ε p.1 x p.2
    (challengerGibbsMeasure hK ε (β (k + 1)) (bestArm m) lam m).prod
      (playedPMF α (k + 1) lam (isProbDist_seqAdaWeight ε p.1 x p.2)).toMeasure
  measurable' := by
    have hm_vec : Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K k ↦
        seqPrivMean p.1 x p.2 := Measurable.of_eval fun a ↦ measurable_seqPrivMean x a
    have hlam : ∀ a, Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K k ↦
        seqAdaWeight ε p.1 x p.2 a := fun a ↦
      measurable_adaHedgeForecaster_toReal (measurable_seqAdaLossSeq ε x) k a
    have hlam_vec : Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K k ↦
        seqAdaWeight ε p.1 x p.2 := Measurable.of_eval hlam
    have hgibbs : Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K k ↦
        challengerGibbsMeasure hK ε (β (k + 1)) (bestArm (seqPrivMean p.1 x p.2))
          (seqAdaWeight ε p.1 x p.2) (seqPrivMean p.1 x p.2) :=
      (measurable_challengerGibbsMeasure hK ε (β (k + 1))).comp
        ((measurable_bestArm.comp hm_vec).prodMk (hlam_vec.prodMk hm_vec))
    exact measurable_prod_measure_fin hgibbs
      (fun a ↦ (measurable_const.mul (hlam a)).add measurable_const)
      (fun p ↦ isProbDist_playedWeight α (k + 1) (isProbDist_seqAdaWeight ε p.1 x p.2))

instance instIsMarkovKernelSeqRoundStep {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    {T : ℕ} (x : Fin T → Bool) (k : ℕ) : IsMarkovKernel (seqRoundStepKernel hK ε α β x k) :=
  ⟨fun p ↦ by dsimp [seqRoundStepKernel]; infer_instance⟩

/-- $k$-round sequential prefix Markov kernel given reward sequence `x : Fin T → Bool`. -/
noncomputable def seqPrefixKernel {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    {T : ℕ} (x : Fin T → Bool) : (k : ℕ) → Kernel (ForestIdx K T → ℝ) (RoundPrefix K k)
  | 0 => Kernel.const _ (Measure.dirac ())
  | k + 1 => seqPrefixKernel hK ε α β x k ⊗ₖ seqRoundStepKernel hK ε α β x k

instance instIsMarkovKernelSeqPrefix {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    {T : ℕ} (x : Fin T → Bool) : (k : ℕ) → IsMarkovKernel (seqPrefixKernel hK ε α β x k)
  | 0 => by dsimp [seqPrefixKernel]; infer_instance
  | k + 1 => by
    have := instIsMarkovKernelSeqPrefix hK ε α β x k
    dsimp only [seqPrefixKernel]; infer_instance

/-- Final Gibbs sampling kernel given sequential reward sequence `x : Fin T → Bool`. -/
noncomputable def seqFinalKernel {K : ℕ} (ε : ℝ) {T : ℕ} (x : Fin T → Bool) :
    Kernel ((ForestIdx K T → ℝ) × RoundPrefix K T) (Fin K → ℝ) where
  toFun p := finalGibbsMeasure ε (prefixPullCount p.2) (seqPrivMean p.1 x p.2)
  measurable' := by
    have hm_vec : Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K T ↦
        seqPrivMean p.1 x p.2 := Measurable.of_eval fun a ↦ measurable_seqPrivMean x a
    have hN_vec : Measurable fun p : (ForestIdx K T → ℝ) × RoundPrefix K T ↦
        prefixPullCount p.2 := by
      refine Measurable.of_eval fun a ↦ measurable_from_fintype_addCommMonoid
        ((measurable_prefixAction_tuple T).comp measurable_snd)
        (f := fun _ A ↦ (Finset.univ.filter (fun i : Fin T ↦ A i = a)).card)
        fun _ ↦ measurable_const
    exact (measurable_finalGibbsMeasure ε).comp (hN_vec.prodMk hm_vec)

instance instIsMarkovKernelSeqFinal {K : ℕ} (ε : ℝ) {T : ℕ} (x : Fin T → Bool) :
    IsMarkovKernel (seqFinalKernel (K := K) ε x) :=
  ⟨fun p ↦ by dsimp [seqFinalKernel]; infer_instance⟩

/-- Full horizon-$T$ sequential trajectory kernel given reward sequence `x : Fin T → Bool`. -/
noncomputable def seqRunKernel {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    {T : ℕ} (x : Fin T → Bool) :
    Kernel (ForestIdx K T → ℝ) (RoundPrefix K T × (Fin K → ℝ)) :=
  seqPrefixKernel hK ε α β x T ⊗ₖ seqFinalKernel ε x

instance instIsMarkovKernelSeqRun {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    {T : ℕ} (x : Fin T → Bool) : IsMarkovKernel (seqRunKernel hK ε α β x) := by
  dsimp only [seqRunKernel]; infer_instance

private lemma seqPrivMean_congr_of_prefix {K T k : ℕ} (z : ForestIdx K T → ℝ)
    {x x' : Fin T → Bool} (pre : RoundPrefix K k)
    (hx : ∀ s : Fin T, s.val < k → x s = x' s) :
    seqPrivMean z x pre = seqPrivMean z x' pre := by
  ext a
  have hrew : ∀ s, seqArmReward x pre a s = seqArmReward x' pre a s := fun s ↦
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hiT : i.val < T
      · simp only [hiT, ↓reduceDIte, hx ⟨i.val, hiT⟩ i.isLt]
      · simp only [hiT, ↓reduceDIte]
  simp_rw [seqPrivMean, seqNoisySum, hrew]

private lemma seqMeanAt_congr_of_prefix {K T : ℕ} (z : ForestIdx K T → ℝ) {x x' : Fin T → Bool} :
    ∀ {k : ℕ} (pre : RoundPrefix K k) (i : ℕ), i < k →
      (∀ s : Fin T, s.val < k → x s = x' s) →
      seqMeanAt z x pre i = seqMeanAt z x' pre i
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, (pre, d), i, hi, hx => by
    simp only [seqMeanAt, Nat.lt_succ_iff.mp hi, ↓reduceIte]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
    · exact seqMeanAt_congr_of_prefix z pre i hlt fun s hs ↦ hx s (Nat.lt_succ_of_lt hs)
    · subst i
      rw [seqMeanAt_self, seqMeanAt_self]
      exact seqPrivMean_congr_of_prefix z pre fun s hs ↦ hx s (Nat.lt_succ_of_lt hs)

private lemma seqPrefixKernel_congr_of_prefix {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ)
    (β : ℕ → ℝ) {T : ℕ} {x x' : Fin T → Bool} :
    ∀ (t : ℕ), (∀ s : Fin T, s.val + 1 < t → x s = x' s) →
      seqPrefixKernel hK ε α β x t = seqPrefixKernel hK ε α β x' t
  | 0, _ => rfl
  | t + 1, hx => by
    have ih := seqPrefixKernel_congr_of_prefix hK ε α β t fun s hs ↦ hx s (Nat.lt_succ_of_lt hs)
    have hstep : seqRoundStepKernel hK ε α β x t = seqRoundStepKernel hK ε α β x' t := by
      ext ⟨z, pre⟩ E hE
      have hm := seqPrivMean_congr_of_prefix z pre fun s hs ↦ hx s (Nat.succ_lt_succ hs)
      have hloss : seqAdaLossSeq ε z x pre = seqAdaLossSeq ε z x' pre := by
        ext i a; simp only [seqAdaLossSeq]; split_ifs with hi
        · rw [seqMeanAt_congr_of_prefix z pre i hi fun s hs ↦ hx s (Nat.succ_lt_succ hs)]
        · rfl
      have hlam : seqAdaWeight ε z x pre = seqAdaWeight ε z x' pre := by
        ext a; simp [seqAdaWeight, hloss]
      simp [seqRoundStepKernel, hm, hlam]
    simp only [seqPrefixKernel, ih, hstep]

private lemma seqPrefixKernel_prefixEvent {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ)
    (β : ℕ → ℝ) {T : ℕ} (x : Fin T → Bool) (z : ForestIdx K T → ℝ) {t : ℕ}
    (aPre : Fin t → Fin K) :
    ∀ {k : ℕ} (htk : t ≤ k),
      seqPrefixKernel hK ε α β x k z
        {pre | ∀ i : Fin t, prefixAction pre ⟨i.val, i.isLt.trans_le htk⟩ = aPre i} =
      seqPrefixKernel hK ε α β x t z {pre | ∀ i : Fin t, prefixAction pre i = aPre i}
  | 0, htk => by
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero htk; rfl
  | k + 1, htk => by
    by_cases htk' : t ≤ k
    · have hset : {pre : RoundPrefix K (k + 1) |
          ∀ i : Fin t, prefixAction pre ⟨i.val, i.isLt.trans_le htk⟩ = aPre i} =
          Prod.fst ⁻¹' {pre : RoundPrefix K k |
            ∀ i : Fin t, prefixAction pre ⟨i.val, i.isLt.trans_le htk'⟩ = aPre i} := by
        ext ⟨pre, d⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        refine forall_congr' fun i ↦ ?_
        have hidx : (⟨i.val, i.isLt.trans_le htk⟩ : Fin (k + 1)) =
            (⟨i.val, i.isLt.trans_le htk'⟩ : Fin k).castSucc := rfl
        rw [hidx, prefixAction_snoc_castSucc]
      have hmeas : MeasurableSet {pre : RoundPrefix K k |
          ∀ i : Fin t, prefixAction pre ⟨i.val, i.isLt.trans_le htk'⟩ = aPre i} :=
        measurableSet_prefixAction_pred fun A ↦
          ∀ i : Fin t, A ⟨i.val, i.isLt.trans_le htk'⟩ = aPre i
      have hfst : (seqPrefixKernel hK ε α β x (k + 1) z).map Prod.fst =
          seqPrefixKernel hK ε α β x k z := by
        simp only [seqPrefixKernel, Kernel.compProd_apply_eq_compProd_sectR]
        exact Measure.fst_compProd _ _
      rw [hset, ← Measure.map_apply measurable_fst hmeas, hfst]
      exact seqPrefixKernel_prefixEvent hK ε α β x z aPre htk'
    · obtain rfl : t = k + 1 := by omega
      rfl

/-- Map a full run `(pre, θ_final)` to its discrete bandit transcript `(A, bestArm θ_final)`. -/
noncomputable def runPairToTranscript {K T : ℕ} [NeZero K]
    (p : RoundPrefix K T × (Fin K → ℝ)) : Transcript K T :=
  (prefixAction p.1, bestArm p.2)

lemma measurable_runPairToTranscript {K T : ℕ} [NeZero K] :
    Measurable (runPairToTranscript (K := K) (T := T)) :=
  ((measurable_prefixAction_tuple T).comp measurable_fst).prodMk
    (measurable_bestArm.comp measurable_snd)

/-- Sequential transcript probability measure given sequential rewards `x : Fin T → Bool`. -/
noncomputable def aoPriSeqMeasure {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    {T : ℕ} (x : Fin T → Bool) : Measure (Transcript K T) :=
  let ν := InformationTheory.laplacePiMeasure (0 : ForestIdx K T → ℝ)
    (if 0 < ε then laplaceScale ε T else 1)
  (ν.bind (seqRunKernel hK ε α β x)).map runPairToTranscript

instance instIsProbabilityMeasureAoPriSeq {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    {T : ℕ} (x : Fin T → Bool) : IsProbabilityMeasure (aoPriSeqMeasure hK ε α β x) := by
  have hb : 0 < (if 0 < ε then laplaceScale ε T else 1) := by
    split_ifs with hε
    · exact laplaceScale_pos hε T
    · exact one_pos
  have : IsProbabilityMeasure
      (InformationTheory.laplacePiMeasure (0 : ForestIdx K T → ℝ)
        (if 0 < ε then laplaceScale ε T else 1)) :=
    InformationTheory.isProbabilityMeasure_laplacePiMeasure hb _
  have : IsProbabilityMeasure
      ((InformationTheory.laplacePiMeasure (0 : ForestIdx K T → ℝ)
        (if 0 < ε then laplaceScale ε T else 1)).bind (seqRunKernel hK ε α β x)) :=
    isProbabilityMeasure_bind (Kernel.measurable _).aemeasurable
      (ae_of_all _ fun z ↦ IsMarkovKernel.isProbabilityMeasure z)
  exact ⟨by rw [aoPriSeqMeasure, Measure.map_apply measurable_runPairToTranscript
    MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

lemma isProbDist_aoPriSeqMeasure_real {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ)
    (β : ℕ → ℝ) {T : ℕ} (x : Fin T → Bool) :
    IsProbDist (fun tr : Transcript K T ↦ (aoPriSeqMeasure hK ε α β x).real {tr}) := by
  refine isProbDist_iff.mpr ⟨fun _ ↦ measureReal_nonneg, ?_⟩
  have hsum : ∑ tr : Transcript K T, (aoPriSeqMeasure hK ε α β x).real {tr} =
      (aoPriSeqMeasure hK ε α β x).real Set.univ := by
    have huniv : (Set.univ : Set (Transcript K T)) =
        ⋃ tr ∈ (Finset.univ : Finset (Transcript K T)), ({tr} : Set (Transcript K T)) := by
      ext tr; simp
    rw [huniv, measureReal_biUnion_finset
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun a _ ↦ MeasurableSet.singleton a)]
  rw [hsum, probReal_univ]

/-- Causal `Policy K T` realization of the `AO-Pri-BAI` algorithm. -/
noncomputable def aoPriPolicy {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ) (T : ℕ) :
    Policy K T where
  seqKernel x := (isProbDist_aoPriSeqMeasure_real hK ε α β x).toPMF
  causal t ht aPre x x' hx := by
    simp_rw [(isProbDist_aoPriSeqMeasure_real hK ε α β x).toReal_toPMF_apply,
      (isProbDist_aoPriSeqMeasure_real hK ε α β x').toReal_toPMF_apply]
    let S : Set (Transcript K T) :=
      {tr | ∀ i : Fin t, tr.1 ⟨i.val, i.isLt.trans_le ht⟩ = aPre i}
    have hsum_eq : ∀ y : Fin T → Bool,
        (∑ tr ∈ Finset.univ.filter
            (fun tr : Transcript K T ↦ ∀ i : Fin t, tr.1 ⟨i.val, i.isLt.trans_le ht⟩ = aPre i),
          (aoPriSeqMeasure hK ε α β y).real {tr}) =
        (aoPriSeqMeasure hK ε α β y).real S := fun y ↦ by
      have hset : S = ⋃ tr ∈ Finset.univ.filter
          (fun tr : Transcript K T ↦ ∀ i : Fin t, tr.1 ⟨i.val, i.isLt.trans_le ht⟩ = aPre i),
          ({tr} : Set (Transcript K T)) := by ext tr; simp [S]
      rw [hset, measureReal_biUnion_finset
        (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun a _ ↦ MeasurableSet.singleton a)]
    rw [hsum_eq x, hsum_eq x']
    let ST : Set (RoundPrefix K T) :=
      {pre | ∀ i : Fin t, prefixAction pre ⟨i.val, i.isLt.trans_le ht⟩ = aPre i}
    have hST : MeasurableSet ST :=
      measurableSet_prefixAction_pred fun A ↦
        ∀ i : Fin t, A ⟨i.val, i.isLt.trans_le ht⟩ = aPre i
    have hpre_eq : ∀ (y : Fin T → Bool) (z : ForestIdx K T → ℝ),
        ((seqRunKernel hK ε α β y z).map runPairToTranscript) S =
          seqPrefixKernel hK ε α β y t z {pre | ∀ i : Fin t, prefixAction pre i = aPre i} := by
      intro y z
      rw [Measure.map_apply measurable_runPairToTranscript S.toFinite.measurableSet]
      have hpreim : runPairToTranscript ⁻¹' S = Prod.fst ⁻¹' ST := by
        ext ⟨pre, θf⟩; rfl
      have hfst : (seqRunKernel hK ε α β y z).map Prod.fst = seqPrefixKernel hK ε α β y T z := by
        simp only [seqRunKernel, Kernel.compProd_apply_eq_compProd_sectR]
        exact Measure.fst_compProd _ _
      rw [hpreim, ← Measure.map_apply measurable_fst hST, hfst]
      exact seqPrefixKernel_prefixEvent hK ε α β y z aPre ht
    rw [measureReal_def, measureReal_def]
    congr 1; simp only [aoPriSeqMeasure]
    rw [Measure.map_apply measurable_runPairToTranscript S.toFinite.measurableSet,
      Measure.map_apply measurable_runPairToTranscript S.toFinite.measurableSet,
      Measure.bind_apply (S.toFinite.measurableSet.preimage measurable_runPairToTranscript)
        (Kernel.measurable _).aemeasurable,
      Measure.bind_apply (S.toFinite.measurableSet.preimage measurable_runPairToTranscript)
        (Kernel.measurable _).aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    rw [← Measure.map_apply measurable_runPairToTranscript S.toFinite.measurableSet,
      ← Measure.map_apply measurable_runPairToTranscript S.toFinite.measurableSet,
      hpre_eq x z, hpre_eq x' z, seqPrefixKernel_congr_of_prefix hK ε α β t hx]

private lemma seqMeanAt_eq_forestMeanAt {K T : ℕ} (r : RewardTable K T) (z : ForestIdx K T → ℝ)
    (A : Fin T → Fin K) :
    ∀ {k : ℕ} (hk : k ≤ T) (pre : RoundPrefix K k),
      (∀ i : Fin k, prefixAction pre i = A ⟨i.val, i.isLt.trans_le hk⟩) →
      ∀ i ≤ k, seqMeanAt z (extractSeqRewards r A) pre i = forestMeanAt (rawForestSums r + z) pre i
  | 0, _, (), _, _, _ => rfl
  | k + 1, hk1, (pre, d), hpre, i, hi => by
    rcases lt_or_eq_of_le hi with hlt | rfl
    · have hle : i ≤ k := Nat.lt_succ_iff.mp hlt
      simp only [seqMeanAt, forestMeanAt_succ, hle, ↓reduceIte]
      exact seqMeanAt_eq_forestMeanAt r z A (Nat.le_of_succ_le hk1) pre
        (fun j ↦ by simpa [prefixAction_snoc_castSucc] using hpre j.castSucc) i hle
    · simp only [seqMeanAt, forestMeanAt_succ, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]
      ext a
      rw [seqPrivMean, forestPrivMean_def,
        seqNoisySum_extractSeqRewards_eq_forestNoisySum r z A hk1 (pre, d) hpre a]

private lemma lintegral_seqPrefix_eq_forestPrefix {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ)
    (β : ℕ → ℝ) {T : ℕ} (r : RewardTable K T) (z : ForestIdx K T → ℝ) (A : Fin T → Fin K) :
    ∀ (k : ℕ) (hk : k ≤ T) {g : RoundPrefix K k → ℝ≥0∞}, Measurable g →
      (∫⁻ pre, Set.indicator
          {pre | ∀ i : Fin k, prefixAction pre i = A ⟨i.val, i.isLt.trans_le hk⟩} g pre
        ∂seqPrefixKernel hK ε α β (extractSeqRewards r A) k z) =
      ∫⁻ pre, Set.indicator
          {pre | ∀ i : Fin k, prefixAction pre i = A ⟨i.val, i.isLt.trans_le hk⟩} g pre
        ∂forestPrefixKernel hK ε α β T k (rawForestSums r + z)
  | 0, _, _, _ => by simp only [seqPrefixKernel, forestPrefixKernel_zero, Kernel.const_apply]
  | k + 1, hk1, g, hg => by
    have hk := Nat.le_of_succ_le hk1
    let E_k1 : Set (RoundPrefix K (k + 1)) :=
      {pre | ∀ i : Fin (k + 1), prefixAction pre i = A ⟨i.val, i.isLt.trans_le hk1⟩}
    let E_k : Set (RoundPrefix K k) :=
      {pre | ∀ i : Fin k, prefixAction pre i = A ⟨i.val, i.isLt.trans_le hk⟩}
    have hEk1 : MeasurableSet E_k1 :=
      measurableSet_prefixAction_pred fun B ↦
        ∀ i : Fin (k + 1), B i = A ⟨i.val, i.isLt.trans_le hk1⟩
    have hind_eq : ∀ (pre : RoundPrefix K k) (d : RoundDraw K),
        Set.indicator E_k1 g (pre, d) =
          Set.indicator E_k (fun p ↦ if d.2 = A ⟨k, hk1⟩ then g (p, d) else 0) pre := by
      intro pre d
      by_cases hp : pre ∈ E_k
      · by_cases hd : d.2 = A ⟨k, hk1⟩
        · have hp1 : (pre, d) ∈ E_k1 := by
            intro i; refine Fin.lastCases ?_ ?_ i
            · simpa [prefixAction_snoc_last] using hd
            · intro j; simpa [prefixAction_snoc_castSucc] using hp j
          simp [hp, hd, hp1]
        · have hp1 : (pre, d) ∉ E_k1 := fun h ↦
            hd (by simpa [prefixAction_snoc_last] using h (Fin.last k))
          simp [hp, hd, hp1]
      · have hp1 : (pre, d) ∉ E_k1 := fun h ↦ hp fun j ↦ by
          simpa [prefixAction_snoc_castSucc] using h j.castSucc
        simp [hp, hp1]
    have := instIsMarkovKernelSeqPrefix hK ε α β (extractSeqRewards r A) k
    have := instIsMarkovKernelForestPrefix hK ε α β T k
    simp only [seqPrefixKernel, forestPrefixKernel_succ]
    rw [Kernel.lintegral_compProd _ _ _ (hg.indicator hEk1),
      Kernel.lintegral_compProd _ _ _ (hg.indicator hEk1)]
    have hinner_eq : ∀ pre : RoundPrefix K k,
        (∫⁻ d, Set.indicator E_k1 g (pre, d)
          ∂seqRoundStepKernel hK ε α β (extractSeqRewards r A) k (z, pre)) =
        Set.indicator E_k (fun p ↦ ∫⁻ d, (if d.2 = A ⟨k, hk1⟩ then g (p, d) else 0)
          ∂forestRoundStepKernel hK ε α β T k (rawForestSums r + z, p)) pre := by
      intro pre
      by_cases hp : pre ∈ E_k
      · simp_rw [hind_eq pre, Set.indicator_of_mem hp]
        have hm_eq : seqPrivMean z (extractSeqRewards r A) pre =
            forestPrivMean (rawForestSums r + z) pre := by
          ext a
          rw [seqPrivMean, forestPrivMean_def,
            seqNoisySum_extractSeqRewards_eq_forestNoisySum r z A hk pre hp a]
        have hloss_eq : seqAdaLossSeq ε z (extractSeqRewards r A) pre =
            forestAdaLossSeq ε (rawForestSums r + z) pre := by
          ext i a; simp only [seqAdaLossSeq, forestAdaLossSeq_def]; split_ifs with hi
          · rw [seqMeanAt_eq_forestMeanAt r z A hk pre hp i hi.le]
          · rfl
        have hlam_eq : seqAdaWeight ε z (extractSeqRewards r A) pre =
            forestAdaWeight ε (rawForestSums r + z) pre := by
          ext a; simp [seqAdaWeight, forestAdaWeight_def, hloss_eq]
        have hstep_eq : seqRoundStepKernel hK ε α β (extractSeqRewards r A) k (z, pre) =
            forestRoundStepKernel hK ε α β T k (rawForestSums r + z, pre) := by
          simp [seqRoundStepKernel, forestRoundStepKernel_apply, hm_eq, hlam_eq]
        rw [hstep_eq]
      · simp_rw [hind_eq pre, Set.indicator_of_notMem hp]; simp
    have hinner_forest : ∀ pre : RoundPrefix K k,
        (∫⁻ d, Set.indicator E_k1 g (pre, d)
          ∂forestRoundStepKernel hK ε α β T k (rawForestSums r + z, pre)) =
        Set.indicator E_k (fun p ↦ ∫⁻ d, (if d.2 = A ⟨k, hk1⟩ then g (p, d) else 0)
          ∂forestRoundStepKernel hK ε α β T k (rawForestSums r + z, p)) pre := by
      intro pre
      by_cases hp : pre ∈ E_k
      · simp_rw [hind_eq pre, Set.indicator_of_mem hp]
      · simp_rw [hind_eq pre, Set.indicator_of_notMem hp]; simp
    simp_rw [hinner_eq, hinner_forest]
    let g_next (p : RoundPrefix K k) : ℝ≥0∞ :=
      ∫⁻ d, (if d.2 = A ⟨k, hk1⟩ then g (p, d) else 0)
        ∂forestRoundStepKernel hK ε α β T k (rawForestSums r + z, p)
    have hg_next : Measurable g_next := by
      let f_prod : ((ForestIdx K T → ℝ) × RoundPrefix K k) → RoundDraw K → ℝ≥0∞ :=
        fun q d ↦ if d.2 = A ⟨k, hk1⟩ then g (q.2, d) else 0
      have hf_prod : Measurable (Function.uncurry f_prod) :=
        Measurable.ite ((measurableSet_singleton _).preimage (measurable_snd.comp measurable_snd))
          (hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) measurable_const
      exact (hf_prod.lintegral_kernel_prod_right).comp
        (measurable_const.prodMk measurable_id)
    exact lintegral_seqPrefix_eq_forestPrefix hK ε α β r z A k hk hg_next

/-- Post-processing transcript measure computed solely from the noisy Laplace forest `y`. -/
noncomputable def forestTranscriptMeasure {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (T : ℕ) (y : ForestIdx K T → ℝ) : Measure (Transcript K T) :=
  (forestRunKernel hK ε α β T y).map runPairToTranscript

lemma forestTranscriptMeasure_def {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (T : ℕ) (y : ForestIdx K T → ℝ) :
    forestTranscriptMeasure hK ε α β T y =
      (forestRunKernel hK ε α β T y).map runPairToTranscript := rfl

lemma measurable_forestTranscriptMeasure {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ) (β : ℕ → ℝ)
    (T : ℕ) : Measurable (forestTranscriptMeasure hK ε α β T) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  simp_rw [forestTranscriptMeasure, Measure.map_apply measurable_runPairToTranscript hS]
  exact Kernel.measurable_coe (forestRunKernel hK ε α β T)
    (hS.preimage measurable_runPairToTranscript)

instance instIsProbabilityMeasureForestTranscript {K : ℕ} [NeZero K] (hK : 2 ≤ K) (ε α : ℝ)
    (β : ℕ → ℝ) (T : ℕ) (y : ForestIdx K T → ℝ) :
    IsProbabilityMeasure (forestTranscriptMeasure hK ε α β T y) :=
  ⟨by rw [forestTranscriptMeasure, Measure.map_apply measurable_runPairToTranscript
    MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- On every reward table $r$ and $\varepsilon > 0$,
`(aoPriPolicy hK ε α β T).tableTranscriptMeasure r` equals the post-processing mixture
`(laplaceForestMechanism K T ε r).bind (forestTranscriptMeasure hK ε α β T)`. -/
theorem aoPriPolicy_tableTranscriptMeasure_eq_bind {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ}
    (hε : 0 < ε) (α : ℝ) (β : ℕ → ℝ) (T : ℕ) (r : RewardTable K T) :
    (aoPriPolicy hK ε α β T).tableTranscriptMeasure r =
      (laplaceForestMechanism K T ε r).bind (forestTranscriptMeasure hK ε α β T) := by
  have hb : 0 < laplaceScale ε T := laplaceScale_pos hε T
  let ν₀ := InformationTheory.laplacePiMeasure (0 : ForestIdx K T → ℝ) (laplaceScale ε T)
  have : IsProbabilityMeasure ν₀ := InformationTheory.isProbabilityMeasure_laplacePiMeasure hb _
  have : IsProbabilityMeasure (laplaceForestMechanism K T ε r) :=
    InformationTheory.isProbabilityMeasure_laplacePiMeasure hb _
  have hsing : ∀ tr : Transcript K T,
      (aoPriPolicy hK ε α β T).tableTranscriptMeasure r {tr} =
        ((laplaceForestMechanism K T ε r).bind (forestTranscriptMeasure hK ε α β T)) {tr} := by
    rintro ⟨A, aOut⟩
    rw [Policy.tableTranscriptMeasure_def,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      Policy.tablePMF_apply, Policy.tableProb_def]
    change ENNReal.ofReal
        (((isProbDist_aoPriSeqMeasure_real hK ε α β (extractSeqRewards r A)).toPMF
          (A, aOut)).toReal) = _
    rw [(isProbDist_aoPriSeqMeasure_real hK ε α β (extractSeqRewards r A)).toReal_toPMF_apply,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp only [aoPriSeqMeasure, ite_eq_left hε]
    rw [Measure.map_apply measurable_runPairToTranscript (MeasurableSet.singleton _),
      Measure.bind_apply ((MeasurableSet.singleton _).preimage measurable_runPairToTranscript)
        (Kernel.measurable _).aemeasurable]
    have hmap_forest : laplaceForestMechanism K T ε r =
        ν₀.map (fun z ↦ rawForestSums r + z) := by
      simp [ν₀, laplaceForestMechanism_def, add_comm]
    rw [hmap_forest, Measure.bind_apply (MeasurableSet.singleton _)
      (measurable_forestTranscriptMeasure hK ε α β T).aemeasurable,
      lintegral_map (f := fun y ↦ forestTranscriptMeasure hK ε α β T y {(A, aOut)})
        (g := fun z ↦ rawForestSums r + z)
        ((Measure.measurable_coe (MeasurableSet.singleton _)).comp
          (measurable_forestTranscriptMeasure hK ε α β T))
        (measurable_const.add measurable_id)]
    refine lintegral_congr fun z ↦ ?_
    rw [forestTranscriptMeasure,
      Measure.map_apply measurable_runPairToTranscript (MeasurableSet.singleton _)]
    let E_T : Set (RoundPrefix K T) := {pre | ∀ i : Fin T, prefixAction pre i = A i}
    have hET : MeasurableSet E_T :=
      measurableSet_prefixAction_pred fun B ↦ ∀ i : Fin T, B i = A i
    let E_out : Set (Fin K → ℝ) := {θ | bestArm θ = aOut}
    have hEout : MeasurableSet E_out := (MeasurableSet.singleton aOut).preimage measurable_bestArm
    have hpreim : runPairToTranscript ⁻¹' {(A, aOut)} = E_T ×ˢ E_out := by
      ext ⟨pre, θf⟩; simp [runPairToTranscript, E_T, E_out, ← funext_iff]
    rw [hpreim]
    have := instIsMarkovKernelSeqPrefix hK ε α β (extractSeqRewards r A) T
    have := instIsMarkovKernelForestPrefix hK ε α β T T
    simp only [seqRunKernel, forestRunKernel_def]
    rw [Kernel.compProd_apply (hET.prod hEout), Kernel.compProd_apply (hET.prod hEout)]
    have hsect_seq : ∀ pre : RoundPrefix K T,
        seqFinalKernel ε (extractSeqRewards r A) (z, pre) (Prod.mk pre ⁻¹' (E_T ×ˢ E_out)) =
          Set.indicator E_T
            (fun p ↦ forestFinalKernel ε T (rawForestSums r + z, p) E_out) pre := by
      intro pre
      by_cases hp : pre ∈ E_T
      · have hm_eq : seqPrivMean z (extractSeqRewards r A) pre =
            forestPrivMean (rawForestSums r + z) pre := by
          ext a; rw [seqPrivMean, forestPrivMean_def,
            seqNoisySum_extractSeqRewards_eq_forestNoisySum r z A le_rfl pre hp a]
        simp [hp, seqFinalKernel, forestFinalKernel_apply, hm_eq]
      · simp [hp]
    have hsect_for : ∀ pre : RoundPrefix K T,
        forestFinalKernel ε T (rawForestSums r + z, pre) (Prod.mk pre ⁻¹' (E_T ×ˢ E_out)) =
          Set.indicator E_T
            (fun p ↦ forestFinalKernel ε T (rawForestSums r + z, p) E_out) pre := by
      intro pre; by_cases hp : pre ∈ E_T <;> simp [hp]
    simp_rw [hsect_seq, hsect_for]
    have hg_meas : Measurable fun p : RoundPrefix K T ↦
        forestFinalKernel ε T (rawForestSums r + z, p) E_out :=
      (Kernel.measurable_coe (forestFinalKernel ε T) hEout).comp
        (measurable_const.prodMk measurable_id)
    simpa [E_T] using lintegral_seqPrefix_eq_forestPrefix hK ε α β r z A T le_rfl hg_meas
  ext S _
  have huniv : S = ⋃ tr ∈ S.toFinite.toFinset, ({tr} : Set (Transcript K T)) := by ext tr; simp
  rw [huniv, measure_biUnion_finset
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun a _ ↦ MeasurableSet.singleton a),
    measure_biUnion_finset
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun a _ ↦ MeasurableSet.singleton a)]
  exact Finset.sum_congr rfl fun tr _ ↦ hsing tr

/-- For every horizon $T$ and privacy parameter $\varepsilon > 0$, `aoPriPolicy hK ε α β T`
satisfies pure $\varepsilon$-differential privacy. -/
theorem isEpsDP_aoPriPolicy {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε)
    (α : ℝ) (β : ℕ → ℝ) (T : ℕ) :
    (aoPriPolicy hK ε α β T).IsEpsDP ε := by
  rw [Policy.isEpsDP_def, InformationTheory.isDifferentiallyPrivate_iff]
  intro r r' hAdj
  have hb : 0 < laplaceScale ε T := laplaceScale_pos hε T
  have : IsProbabilityMeasure (laplaceForestMechanism K T ε r) :=
    InformationTheory.isProbabilityMeasure_laplacePiMeasure hb _
  have : IsProbabilityMeasure (laplaceForestMechanism K T ε r') :=
    InformationTheory.isProbabilityMeasure_laplacePiMeasure hb _
  rw [aoPriPolicy_tableTranscriptMeasure_eq_bind hK hε α β T r,
    aoPriPolicy_tableTranscriptMeasure_eq_bind hK hε α β T r']
  have hDP := (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp
    (isDifferentiallyPrivate_laplaceForestMechanism K T hε) r r' hAdj
  have hm := measurable_forestTranscriptMeasure hK ε α β T
  have : IsProbabilityMeasure
      ((laplaceForestMechanism K T ε r).bind (forestTranscriptMeasure hK ε α β T)) :=
    isProbabilityMeasure_bind hm.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
  have : IsProbabilityMeasure
      ((laplaceForestMechanism K T ε r').bind (forestTranscriptMeasure hK ε α β T)) :=
    isProbabilityMeasure_bind hm.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  intro E hE
  have hle : ∀ (μ₁ μ₂ : Measure (ForestIdx K T → ℝ)) [IsProbabilityMeasure μ₁]
      [IsProbabilityMeasure μ₂],
      InformationTheory.IsApproxIndistinguishable ε 0 μ₁ μ₂ →
      (μ₁.bind (forestTranscriptMeasure hK ε α β T)).real E ≤
        Real.exp ε * (μ₂.bind (forestTranscriptMeasure hK ε α β T)).real E + 0 := by
    intro μ₁ μ₂ _ _ h12
    have : IsProbabilityMeasure (μ₁.bind (forestTranscriptMeasure hK ε α β T)) :=
      isProbabilityMeasure_bind hm.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
    have : IsProbabilityMeasure (μ₂.bind (forestTranscriptMeasure hK ε α β T)) :=
      isProbabilityMeasure_bind hm.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
    have hdom : μ₁ ≤ ENNReal.ofReal (Real.exp ε) • μ₂ := by
      rw [Measure.le_iff]
      intro A hA
      have hof := ENNReal.ofReal_le_ofReal (h12.approxIndistinguishableReal hA).1
      rw [add_zero, ENNReal.ofReal_mul (Real.exp_pos ε).le, measureReal_def, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μ₁ A),
        ENNReal.ofReal_toReal (measure_ne_top μ₂ A)] at hof
      simpa [smul_apply, smul_eq_mul] using hof
    have hlin : (μ₁.bind (forestTranscriptMeasure hK ε α β T)) E ≤
        ENNReal.ofReal (Real.exp ε) * (μ₂.bind (forestTranscriptMeasure hK ε α β T)) E := by
      rw [Measure.bind_apply hE hm.aemeasurable, Measure.bind_apply hE hm.aemeasurable]
      calc ∫⁻ y, forestTranscriptMeasure hK ε α β T y E ∂μ₁
          ≤ ∫⁻ y, forestTranscriptMeasure hK ε α β T y E ∂(ENNReal.ofReal (Real.exp ε) • μ₂) :=
            lintegral_mono' hdom le_rfl
        _ = ENNReal.ofReal (Real.exp ε) * ∫⁻ y, forestTranscriptMeasure hK ε α β T y E ∂μ₂ := by
            rw [lintegral_smul_measure, smul_eq_mul]
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E)) hlin
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le] at htoReal
    simpa [measureReal_def] using htoReal
  exact (InformationTheory.approxIndistinguishableReal_iff _ _ _ _).mpr
    ⟨hle _ _ hDP, hle _ _ hDP.symm⟩

end Papers.arxiv_2610_04600
