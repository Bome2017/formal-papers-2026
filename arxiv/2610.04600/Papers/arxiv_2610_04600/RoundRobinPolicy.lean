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

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import Papers.arxiv_2610_04600.LowerBound

import Mathlib.Probability.Moments.SubGaussian

/-!
# Concrete Consistent $\varepsilon$-DP Two-Arm Round-Robin Policy Instantiating Theorem 4.1

This module constructs, under standard Lean axioms, a concrete causal two-arm bandit policy family
`roundRobinLaplacePolicy` that pulls arms deterministically in round-robin order (`s mod 2`) and
recommends an arm by thresholding a scalar Laplace perturbation of the signed empirical reward
difference `roundRobinDiff`. For every privacy budget $\varepsilon > 0$, this policy family
simultaneously satisfies pure $\varepsilon$-differential privacy
(`isEpsDP_roundRobinLaplacePolicy`), almost-sure empirical allocation convergence to
$(1 / 2, 1 / 2)$ (`ae_tendsto_roundRobinLaplacePolicy_allocation`), and consistency on every
two-arm Bernoulli instance with a unique best arm (`isConsistent_roundRobinLaplacePolicy`),
concretely instantiating Theorem 4.1 (`lowerBound`) in `lowerBound_roundRobinLaplacePolicy` and on
`twoArmBenchmark`.

## Main declarations

- `Papers.arxiv_2610_04600.roundRobinActions`,
  `Papers.arxiv_2610_04600.armPullCount_roundRobinActions_zero`,
  `Papers.arxiv_2610_04600.armPullCount_roundRobinActions_one`,
  `Papers.arxiv_2610_04600.tendsto_armPullCount_roundRobinActions`.
- `Papers.arxiv_2610_04600.roundRobinDiff`,
  `Papers.arxiv_2610_04600.abs_roundRobinDiff_extractSeqRewards_sub_le`,
  `Papers.arxiv_2610_04600.roundRobinProbZero`, `Papers.arxiv_2610_04600.roundRobinSeqProb`,
  `Papers.arxiv_2610_04600.roundRobinLaplacePolicy`.
- `Papers.arxiv_2610_04600.isEpsDP_roundRobinLaplacePolicy`,
  `Papers.arxiv_2610_04600.ae_tendsto_roundRobinLaplacePolicy_allocation`,
  `Papers.arxiv_2610_04600.isConsistent_roundRobinLaplacePolicy`.
- `Papers.arxiv_2610_04600.lowerBound_roundRobinLaplacePolicy`,
  `Papers.arxiv_2610_04600.twoArmBenchmark`,
  `Papers.arxiv_2610_04600.lowerBound_roundRobinLaplacePolicy_twoArmBenchmark`.

## Source correspondence

From `arXiv:2610.04600v1`:
- `Sections/problem_setting.tex`, lines 24–61 &
  `Sections/lower_bound.tex`, Theorem 4.1,
  lines 28–50: concrete causal consistent $\varepsilon$-DP policy family on $K = 2$ arms satisfying
  every hypothesis of `lowerBound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_04600

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Deterministic Round-Robin Schedule and Empirical Pull Proportions -/

/-- Deterministic two-arm round-robin schedule `s ↦ s mod 2` over horizon `T`. -/
def roundRobinActions (T : ℕ) : Fin T → Fin 2 :=
  fun s ↦ ⟨s.val % 2, Nat.mod_lt _ (by decide)⟩

lemma roundRobinActions_def (T : ℕ) :
    roundRobinActions T = fun s ↦ ⟨s.val % 2, Nat.mod_lt _ (by decide)⟩ := rfl

@[simp] lemma roundRobinActions_val (T : ℕ) (s : Fin T) :
    (roundRobinActions T s).val = s.val % 2 := rfl

private lemma roundRobinActions_eq_zero_iff {T : ℕ} {s : Fin T} :
    roundRobinActions T s = 0 ↔ s.val % 2 = 0 := by
  rw [Fin.ext_iff, roundRobinActions_val, Fin.val_zero]

private lemma roundRobinActions_eq_one_iff {T : ℕ} {s : Fin T} :
    roundRobinActions T s = 1 ↔ s.val % 2 = 1 := by
  rw [Fin.ext_iff, roundRobinActions_val, Fin.val_one]

private lemma eq_zero_or_eq_one (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma armPullCount_roundRobinActions_zero_le (T : ℕ) :
    ∀ {t : ℕ}, t ≤ T → armPullCount (roundRobinActions T) 0 t = (t + 1) / 2
  | 0, _ => by rw [armPullCount_zero]
  | t + 1, ht => by
    have hstep := armPullCount_succ (roundRobinActions T) 0 ⟨t, ht⟩
    simp only [armPullCount_roundRobinActions_zero_le T (Nat.le_of_succ_le ht),
      roundRobinActions_eq_zero_iff] at hstep
    rw [hstep]; split_ifs <;> omega

/-- At horizon `T`, `roundRobinActions T` pulls arm `0` exactly `(T + 1) / 2` times. -/
theorem armPullCount_roundRobinActions_zero (T : ℕ) :
    armPullCount (roundRobinActions T) 0 T = (T + 1) / 2 :=
  armPullCount_roundRobinActions_zero_le T le_rfl

/-- At horizon `T`, `roundRobinActions T` pulls arm `1` exactly `T / 2` times. -/
theorem armPullCount_roundRobinActions_one (T : ℕ) :
    armPullCount (roundRobinActions T) 1 T = T / 2 := by
  have hsum := sum_armPullCount_full (roundRobinActions T)
  rw [Fin.sum_univ_two, armPullCount_roundRobinActions_zero] at hsum; omega

/-- Uniform deviation bound `|N_{a, T} - T / 2| ≤ 1 / 2` for both arms under
`roundRobinActions T`. -/
theorem abs_armPullCount_roundRobinActions_sub_half_le (T : ℕ) (a : Fin 2) :
    |(armPullCount (roundRobinActions T) a T : ℝ) - (T : ℝ) / 2| ≤ 1 / 2 := by
  rcases eq_zero_or_eq_one a with rfl | rfl
  · rw [armPullCount_roundRobinActions_zero]
    have h1 : (T : ℝ) ≤ 2 * (((T + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : T ≤ _)
    have h2 : 2 * (((T + 1) / 2 : ℕ) : ℝ) ≤ (T : ℝ) + 1 := by exact_mod_cast (by omega : _ ≤ T + 1)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [armPullCount_roundRobinActions_one]
    have h1 : (T : ℝ) ≤ 2 * ((T / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : T ≤ _)
    have h2 : 2 * ((T / 2 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : _ ≤ T)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Deterministic convergence `N_{a, T} / T → 1 / 2` as `T → ∞` for each arm `a ∈ {0, 1}`. -/
theorem tendsto_armPullCount_roundRobinActions (a : Fin 2) :
    Tendsto (fun T : ℕ ↦ (armPullCount (roundRobinActions T) a T : ℝ) / (T : ℝ))
      atTop (𝓝 (1 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [Real.norm_eq_abs, show (armPullCount (roundRobinActions T) a T : ℝ) / (T : ℝ) - 1 / 2 =
    ((armPullCount (roundRobinActions T) a T : ℝ) - (T : ℝ) / 2) / (T : ℝ) by
      field_simp [hT_pos.ne'], abs_div, abs_of_pos hT_pos]
  exact div_le_div_of_nonneg_right
    ((abs_armPullCount_roundRobinActions_sub_half_le T a).trans (by norm_num)) hT_pos.le

/-! ### 2. Signed Empirical Difference, Sensitivity, and Laplace Policy Construction -/

/-- Signed empirical reward difference between even-round pulls (arm `0`) and odd-round pulls
(arm `1`) along sequential rewards `x : Fin T → Bool`. -/
def roundRobinDiff (T : ℕ) (x : Fin T → Bool) : ℝ :=
  ∑ s : Fin T, if s.val % 2 = 0 then (if x s then 1 else 0) else -(if x s then 1 else 0)

lemma roundRobinDiff_def (T : ℕ) (x : Fin T → Bool) :
    roundRobinDiff T x =
      ∑ s : Fin T, if s.val % 2 = 0 then (if x s then 1 else 0) else -(if x s then 1 else 0) :=
  rfl

/-- Global sensitivity `1` of `r ↦ roundRobinDiff T (extractSeqRewards r (roundRobinActions T))`
across neighboring reward tables `r, r'`. -/
theorem abs_roundRobinDiff_extractSeqRewards_sub_le {T : ℕ} {r r' : RewardTable 2 T}
    (hNb : NeighboringTables r r') :
    |roundRobinDiff T (extractSeqRewards r (roundRobinActions T)) -
      roundRobinDiff T (extractSeqRewards r' (roundRobinActions T))| ≤ 1 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [roundRobinDiff_def]
  rw [neighboringTables_def] at hNb
  obtain ⟨a₀, k₀, hEq⟩ := hNb
  let f : Fin T → Fin 2 × Fin T :=
    fun s ↦ (roundRobinActions T s, localPullIdx (roundRobinActions T) s)
  have hf_inj : Function.Injective f := injective_arm_localPullIdx (roundRobinActions T)
  classical
  let s₀ : Fin T := if h : ∃ s : Fin T, f s = (a₀, k₀) then h.choose else ⟨0, hT⟩
  rw [roundRobinDiff_def, roundRobinDiff_def, ← Finset.sum_sub_distrib, Finset.sum_eq_single s₀]
  · split_ifs <;>
      cases extractSeqRewards r (roundRobinActions T) s₀ <;>
      cases extractSeqRewards r' (roundRobinActions T) s₀ <;> norm_num
  · intro s _ hs_ne
    have hne : f s ≠ (a₀, k₀) := fun hpair ↦ by
      have hex : ∃ u : Fin T, f u = (a₀, k₀) := ⟨s, hpair⟩
      have hs₀ : s₀ = hex.choose := dite_eq_left hex
      exact hs_ne (hf_inj (hpair.trans hex.choose_spec.symm) |>.trans hs₀.symm)
    rw [extractSeqRewards_apply, extractSeqRewards_apply, hEq _ _ hne, sub_self]
  · exact fun hnot ↦ absurd (Finset.mem_univ s₀) hnot

private lemma roundRobinScale_pos (ε : ℝ) : 0 < (if 0 < ε then 1 / ε else 1) := by
  split_ifs with hε
  · exact one_div_pos.mpr hε
  · exact zero_lt_one

/-- Probability assigned by the scalar Laplace output rule to recommending arm `0` on sequential
rewards `x : Fin T → Bool`. -/
noncomputable def roundRobinProbZero (ε : ℝ) (T : ℕ) (x : Fin T → Bool) : ℝ :=
  (TauCeti.Probability.laplaceMeasure (roundRobinDiff T x)
    (if 0 < ε then 1 / ε else 1)).real (Set.Ici 0)

lemma roundRobinProbZero_def (ε : ℝ) (T : ℕ) (x : Fin T → Bool) :
    roundRobinProbZero ε T x =
      (TauCeti.Probability.laplaceMeasure (roundRobinDiff T x)
        (if 0 < ε then 1 / ε else 1)).real (Set.Ici 0) := rfl

/-- The Laplace output probability `roundRobinProbZero ε T x` lies in `[0, 1]`. -/
theorem roundRobinProbZero_mem_Icc (ε : ℝ) (T : ℕ) (x : Fin T → Bool) :
    roundRobinProbZero ε T x ∈ Set.Icc (0 : ℝ) 1 := by
  let μ := TauCeti.Probability.laplaceMeasure (roundRobinDiff T x) (if 0 < ε then 1 / ε else 1)
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (roundRobinScale_pos ε) _
  rw [roundRobinProbZero_def]
  exact ⟨measureReal_nonneg,
    (measureReal_mono (Set.subset_univ _)).trans_eq (probReal_univ (μ := μ))⟩

/-- Transcript probability mass of the two-arm round-robin Laplace policy given sequential rewards
`x : Fin T → Bool`. -/
noncomputable def roundRobinSeqProb (ε : ℝ) (T : ℕ) (x : Fin T → Bool)
    (tr : Transcript 2 T) : ℝ :=
  if tr.1 = roundRobinActions T then
    if tr.2 = 0 then roundRobinProbZero ε T x else 1 - roundRobinProbZero ε T x
  else 0

lemma roundRobinSeqProb_def (ε : ℝ) (T : ℕ) (x : Fin T → Bool) (tr : Transcript 2 T) :
    roundRobinSeqProb ε T x tr =
      if tr.1 = roundRobinActions T then
        if tr.2 = 0 then roundRobinProbZero ε T x else 1 - roundRobinProbZero ε T x
      else 0 := rfl

private lemma sum_prefix_roundRobinSeqProb (ε : ℝ) (T : ℕ) (x : Fin T → Bool)
    {t : ℕ} (ht : t ≤ T) (aPre : Fin t → Fin 2) :
    (∑ tr ∈ Finset.univ.filter
        (fun tr : Transcript 2 T ↦ ∀ i : Fin t, tr.1 ⟨i.val, i.isLt.trans_le ht⟩ = aPre i),
      roundRobinSeqProb ε T x tr) =
    if ∀ i : Fin t, roundRobinActions T ⟨i.val, i.isLt.trans_le ht⟩ = aPre i then 1 else 0 := by
  classical
  by_cases hmatch : ∀ i : Fin t, roundRobinActions T ⟨i.val, i.isLt.trans_le ht⟩ = aPre i
  · rw [ite_eq_left hmatch]
    have hsub : ({(roundRobinActions T, (0 : Fin 2)), (roundRobinActions T, (1 : Fin 2))} :
        Finset (Transcript 2 T)) ⊆
        Finset.univ.filter
          (fun tr : Transcript 2 T ↦ ∀ i : Fin t, tr.1 ⟨i.val, i.isLt.trans_le ht⟩ = aPre i) := by
      intro tr htr
      simp only [Finset.mem_insert, Finset.mem_singleton] at htr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ tr, fun i ↦ by
        rcases htr with rfl | rfl <;> exact hmatch i⟩
    rw [← Finset.sum_subset hsub, Finset.sum_pair (by simp),
      roundRobinSeqProb_def, roundRobinSeqProb_def]
    · simp
    · intro tr _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [roundRobinSeqProb_def]
      by_cases hA : tr.1 = roundRobinActions T
      · rcases tr with ⟨A, aOut⟩; dsimp only at hA; subst hA
        rcases eq_zero_or_eq_one aOut with rfl | rfl
        · exact absurd rfl hnot.1
        · exact absurd rfl hnot.2
      · exact ite_eq_right hA
  · rw [ite_eq_right hmatch]
    refine Finset.sum_eq_zero fun tr htr ↦ ?_
    rw [roundRobinSeqProb_def, ite_eq_right fun (hEq : tr.1 = roundRobinActions T) ↦
      hmatch fun i ↦ by rw [← hEq]; exact (Finset.mem_filter.mp htr).2 i]

/-- For every `ε`, `T`, and `x`, `roundRobinSeqProb ε T x` is a probability distribution on
`Transcript 2 T`. -/
theorem isProbDist_roundRobinSeqProb (ε : ℝ) (T : ℕ) (x : Fin T → Bool) :
    IsProbDist (roundRobinSeqProb ε T x) := by
  rw [isProbDist_iff]
  refine ⟨fun tr ↦ ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := roundRobinProbZero_mem_Icc ε T x
    rw [roundRobinSeqProb_def]; split_ifs <;> linarith
  · simpa using sum_prefix_roundRobinSeqProb ε T x (Nat.zero_le T) Fin.elim0

/-- Causal two-arm round-robin Laplace bandit policy over horizon `T` with privacy parameter `ε`. -/
noncomputable def roundRobinLaplacePolicy (ε : ℝ) (T : ℕ) : Policy 2 T where
  seqKernel x := (isProbDist_roundRobinSeqProb ε T x).toPMF
  causal t ht aPre x x' _ := by
    simp_rw [(isProbDist_roundRobinSeqProb ε T x).toReal_toPMF_apply,
      (isProbDist_roundRobinSeqProb ε T x').toReal_toPMF_apply]
    rw [sum_prefix_roundRobinSeqProb ε T x ht aPre, sum_prefix_roundRobinSeqProb ε T x' ht aPre]

lemma roundRobinLaplacePolicy_def (ε : ℝ) (T : ℕ) :
    (roundRobinLaplacePolicy ε T).seqKernel =
      fun x ↦ (isProbDist_roundRobinSeqProb ε T x).toPMF := rfl

@[simp] theorem toReal_seqKernel_roundRobinLaplacePolicy (ε : ℝ) (T : ℕ) (x : Fin T → Bool)
    (tr : Transcript 2 T) :
    ((roundRobinLaplacePolicy ε T).seqKernel x tr).toReal = roundRobinSeqProb ε T x tr :=
  (isProbDist_roundRobinSeqProb ε T x).toReal_toPMF_apply tr

/-! ### 3. Pure $\varepsilon$-DP, Almost-Sure Allocation Convergence, and Consistency -/

private lemma tableTranscriptMeasure_roundRobinLaplacePolicy_eq_map {ε : ℝ} (hε : 0 < ε) (T : ℕ)
    (r : RewardTable 2 T) :
    (roundRobinLaplacePolicy ε T).tableTranscriptMeasure r =
      (TauCeti.Probability.laplaceMeasure
        (roundRobinDiff T (extractSeqRewards r (roundRobinActions T))) (1 / ε)).map
        (fun z : ℝ ↦ ((roundRobinActions T, if 0 ≤ z then 0 else 1) : Transcript 2 T)) := by
  let μL := TauCeti.Probability.laplaceMeasure
    (roundRobinDiff T (extractSeqRewards r (roundRobinActions T))) (1 / ε)
  have : IsProbabilityMeasure μL :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (one_div_pos.mpr hε) _
  let post : ℝ → Transcript 2 T := fun z ↦ (roundRobinActions T, if 0 ≤ z then 0 else 1)
  have hpost : Measurable post :=
    measurable_const.prodMk (Measurable.ite measurableSet_Ici measurable_const measurable_const)
  have : IsProbabilityMeasure (μL.map post) :=
    (Measure.isProbabilityMeasure_map_iff hpost.aemeasurable).mpr inferInstance
  have hsing : ∀ tr : Transcript 2 T,
      (roundRobinLaplacePolicy ε T).tableTranscriptMeasure r {tr} = (μL.map post) {tr} := by
    intro tr
    rw [← ofReal_measureReal, ← ofReal_measureReal (μ := μL.map post)]
    congr 1
    rw [Policy.tableTranscriptMeasure_real_singleton, Policy.tableProb_def,
      toReal_seqKernel_roundRobinLaplacePolicy, roundRobinSeqProb_def,
      measureReal_def, Measure.map_apply hpost (MeasurableSet.singleton tr), ← measureReal_def]
    by_cases hA : tr.1 = roundRobinActions T
    · rw [ite_eq_left hA]
      rcases tr with ⟨A, aOut⟩; dsimp only at hA; subst hA
      rcases eq_zero_or_eq_one aOut with rfl | rfl
      · rw [ite_eq_left rfl, roundRobinProbZero_def, ite_eq_left hε,
          show post ⁻¹' {(roundRobinActions T, (0 : Fin 2))} = Set.Ici (0 : ℝ) by
            ext z; simp [post]]
      · rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), roundRobinProbZero_def, ite_eq_left hε,
          show post ⁻¹' {(roundRobinActions T, (1 : Fin 2))} = (Set.Ici (0 : ℝ))ᶜ by
            ext z; simp [post],
          measureReal_compl measurableSet_Ici, probReal_univ]
    · rw [ite_eq_right hA, show post ⁻¹' {tr} = ∅ by
        ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]; exact fun hz ↦ hA (congrArg Prod.fst hz).symm, measureReal_empty]
  ext S _
  have huniv : S = ⋃ tr ∈ S.toFinite.toFinset, ({tr} : Set (Transcript 2 T)) := by ext tr; simp
  rw [huniv, measure_biUnion_finset
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun a _ ↦ MeasurableSet.singleton a),
    measure_biUnion_finset
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun a _ ↦ MeasurableSet.singleton a)]
  exact Finset.sum_congr rfl fun tr _ ↦ hsing tr

/-- For every privacy budget `ε > 0` and horizon `T`, `roundRobinLaplacePolicy ε T` satisfies pure
`ε`-differential privacy on reward tables. -/
theorem isEpsDP_roundRobinLaplacePolicy {ε : ℝ} (hε : 0 < ε) (T : ℕ) :
    (roundRobinLaplacePolicy ε T).IsEpsDP ε := by
  rw [Policy.isEpsDP_def, funext (tableTranscriptMeasure_roundRobinLaplacePolicy_eq_map hε T)]
  refine (isDifferentiallyPrivate_laplaceScalar zero_lt_one hε fun r r' hAdj ↦
    abs_roundRobinDiff_extractSeqRewards_sub_le
      (neighboringTables_iff_adjacentDatasets.mpr hAdj)).map ?_
  exact measurable_const.prodMk (Measurable.ite measurableSet_Ici measurable_const measurable_const)

/-- Under the infinite-horizon product interaction measure of `roundRobinLaplacePolicy ε` at any
`θ ∈ paramSpace 2`, the empirical pull proportion `N_{a, T} / T` converges almost surely to
`1 / 2` for every arm `a ∈ {0, 1}`. -/
theorem ae_tendsto_roundRobinLaplacePolicy_allocation (ε : ℝ) {θ : Fin 2 → ℝ}
    (hθ : θ ∈ paramSpace 2) (a : Fin 2) :
    ∀ᵐ ω ∂Measure.infinitePi (fun T : ℕ ↦ (roundRobinLaplacePolicy ε T).interactionMeasure θ),
      Tendsto (fun T : ℕ ↦ (armPullCount (ω T).1 a T : ℝ) / (T : ℝ)) atTop (𝓝 (1 / 2)) := by
  let μ : (T : ℕ) → Measure (Transcript 2 T) :=
    fun T ↦ (roundRobinLaplacePolicy ε T).interactionMeasure θ
  have : ∀ T : ℕ, IsProbabilityMeasure (μ T) :=
    fun T ↦ (roundRobinLaplacePolicy ε T).isProbabilityMeasure_interactionMeasure hθ
  have hθ_Icc : ∀ b, θ b ∈ Set.Icc (0 : ℝ) 1 := mem_Icc_of_mem_paramSpace hθ
  have hae_T : ∀ T : ℕ, ∀ᵐ ω ∂Measure.infinitePi μ, (ω T).1 = roundRobinActions T := fun T ↦ by
    let bad : Set (Transcript 2 T) := {tr | tr.1 ≠ roundRobinActions T}
    have hbad_real : (μ T).real bad = 0 := by
      dsimp only [μ]
      rw [(roundRobinLaplacePolicy ε T).interactionMeasure_of_mem_Icc hθ_Icc,
        Policy.interactionPMF_def,
        ((roundRobinLaplacePolicy ε T).isProbDist_interactionProb
          hθ_Icc).measureReal_toMeasure_toPMF_eq_sum]
      refine Finset.sum_eq_zero fun tr _ ↦ ?_
      by_cases hne : tr ∈ bad
      · rw [Set.indicator_of_mem hne, Policy.interactionProb_def]
        exact Finset.sum_eq_zero fun x _ ↦ by
          rw [toReal_seqKernel_roundRobinLaplacePolicy, roundRobinSeqProb_def, ite_eq_right hne,
            mul_zero]
      · exact Set.indicator_of_notMem hne _
    rw [ae_iff]
    change Measure.infinitePi μ ((fun ω ↦ ω T) ⁻¹' bad) = 0
    rw [← Measure.map_apply (measurable_pi_apply T) bad.toFinite.measurableSet,
      Measure.infinitePi_map_eval μ T]
    exact (measureReal_eq_zero_iff (h := measure_ne_top (μ T) bad)).mp hbad_real
  filter_upwards [ae_all_iff.mpr hae_T] with ω hω
  simp_rw [hω]; exact tendsto_armPullCount_roundRobinActions a

private lemma errorProb_roundRobinLaplacePolicy_eq (ε : ℝ) {T : ℕ} {θ : Fin 2 → ℝ}
    (hθ : θ ∈ paramSpace 2) :
    (roundRobinLaplacePolicy ε T).errorProb θ =
      ∑ x : Fin T → Bool, seqRewardProb θ (roundRobinActions T) x *
        (if bestArm θ = 0 then 1 - roundRobinProbZero ε T x else roundRobinProbZero ε T x) := by
  have hθ_Icc : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1 := mem_Icc_of_mem_paramSpace hθ
  rw [Policy.errorProb_def, (roundRobinLaplacePolicy ε T).interactionMeasure_of_mem_Icc hθ_Icc,
    Policy.interactionPMF_def,
    ((roundRobinLaplacePolicy ε T).isProbDist_interactionProb
      hθ_Icc).measureReal_toMeasure_toPMF_eq_sum]
  let bBad : Fin 2 := if bestArm θ = 0 then 1 else 0
  have hbBad_ne : bBad ≠ bestArm θ := by
    dsimp only [bBad]; rcases eq_zero_or_eq_one (bestArm θ) with h | h <;> simp [h]
  rw [Finset.sum_eq_single (roundRobinActions T, bBad)]
  · have hmem : ((roundRobinActions T, bBad) : Transcript 2 T) ∈
        {tr : Transcript 2 T | tr.2 ≠ bestArm θ} := hbBad_ne
    rw [Set.indicator_of_mem hmem, Policy.interactionProb_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    rw [toReal_seqKernel_roundRobinLaplacePolicy, roundRobinSeqProb_def, ite_eq_left rfl]
    dsimp only [bBad]; by_cases h0 : bestArm θ = 0 <;> simp [h0]
  · intro tr _ hne
    by_cases htr_ne : tr ∈ {tr : Transcript 2 T | tr.2 ≠ bestArm θ}
    · rw [Set.indicator_of_mem htr_ne, Policy.interactionProb_def]
      have h2_eq : tr.2 = bBad := by
        dsimp only [bBad]
        rcases eq_zero_or_eq_one tr.2 with htr2 | htr2 <;>
          rcases eq_zero_or_eq_one (bestArm θ) with hbest | hbest <;> simp_all
      have h1_ne : tr.1 ≠ roundRobinActions T := fun h1 ↦ hne (Prod.ext h1 h2_eq)
      exact Finset.sum_eq_zero fun x _ ↦ by
        rw [toReal_seqKernel_roundRobinLaplacePolicy, roundRobinSeqProb_def, ite_eq_right h1_ne,
          mul_zero]
    · exact Set.indicator_of_notMem htr_ne _
  · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot

private lemma hasSubgaussianMGF_bernoulli_centered {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    HasSubgaussianMGF (fun b : Bool ↦ (if b then (1 : ℝ) else 0) - p) (1 / 4 : ℝ≥0)
      (bernoulliMeasure true false ⟨p, hp⟩) := by
  have hm : AEMeasurable (fun b : Bool ↦ (if b then (1 : ℝ) else 0) - p)
      (bernoulliMeasure true false ⟨p, hp⟩) := Measurable.of_discrete.aemeasurable
  have hbdd : ∀ᵐ b ∂bernoulliMeasure true false ⟨p, hp⟩,
      (if b then (1 : ℝ) else 0) - p ∈ Set.Icc (-p) (1 - p) :=
    ae_of_all _ fun b ↦ by cases b <;> simp
  have hint : ∫ b, ((if b then (1 : ℝ) else 0) - p) ∂bernoulliMeasure true false ⟨p, hp⟩ = 0 := by
    rw [integral_bernoulliMeasure]; simp; ring
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm hbdd hint
  rwa [show ((‖(1 - p) - (-p)‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) by ext; simp; norm_num] at hsub

private lemma exp_neg_mul_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℕ ↦ Real.exp (-c * (T : ℝ))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℕ ↦ (1 / c) * ((1 : ℝ) / (T : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      tendsto_natCast_atTop_atTop).const_mul (1 / c)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  calc Real.exp (-c * (T : ℝ))
      = (Real.exp (c * (T : ℝ)))⁻¹ := by rw [neg_mul, Real.exp_neg]
    _ ≤ (c * (T : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) (Real.add_one_le_exp _)
    _ ≤ (c * (T : ℝ))⁻¹ := inv_anti₀ (mul_pos hc hT_pos) (by linarith)
    _ = (1 / c) * ((1 : ℝ) / (T : ℝ)) := by field_simp [hc.ne', hT_pos.ne']

/-- For every privacy budget `ε > 0`, `roundRobinLaplacePolicy ε` is consistent across all two-arm
Bernoulli instances `θ ∈ paramSpace 2` admitting a unique best arm. -/
theorem isConsistent_roundRobinLaplacePolicy {ε : ℝ} (hε : 0 < ε) :
    IsConsistent (roundRobinLaplacePolicy ε) := by
  rw [isConsistent_iff]
  intro θ hθ huniq
  have hθ_Icc : ∀ a, θ a ∈ Set.Icc (0 : ℝ) 1 := mem_Icc_of_mem_paramSpace hθ
  let Δ : ℝ := |θ 0 - θ 1|
  have hΔ_pos : 0 < Δ := by
    obtain ⟨a, ha⟩ := hasUniqueBestArm_iff.mp huniq
    rcases eq_zero_or_eq_one a with rfl | rfl
    · exact abs_pos.mpr (sub_ne_zero.mpr (ha 1 (by decide)).ne')
    · exact abs_pos.mpr (sub_ne_zero.mpr (ha 0 (by decide)).ne)
  let upper (T : ℕ) : ℝ :=
    2 * Real.exp (-(Δ ^ 2 / 32) * (T : ℝ)) + (1 / 2) * Real.exp (-(ε * Δ / 8) * (T : ℝ))
  have hupper_lim : Tendsto upper atTop (𝓝 0) := by
    dsimp only [upper]
    rw [show (0 : ℝ) = 2 * 0 + (1 / 2) * 0 by norm_num]
    exact ((exp_neg_mul_tendsto_zero
      (div_pos (sq_pos_of_pos hΔ_pos) (by norm_num : (0 : ℝ) < 32))).const_mul 2).add
      ((exp_neg_mul_tendsto_zero
        (div_pos (mul_pos hε hΔ_pos) (by norm_num : (0 : ℝ) < 8))).const_mul (1 / 2))
  refine squeeze_zero' (Eventually.of_forall fun T ↦ by
      rw [Policy.errorProb_def]; exact measureReal_nonneg) ?_ hupper_lim
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (8 / Δ)))] with T hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr ((le_max_left _ _).trans hT)
  have hTΔ : 8 ≤ (T : ℝ) * Δ := (div_le_iff₀ hΔ_pos).mp
    ((Nat.le_ceil (8 / Δ)).trans (by exact_mod_cast (le_max_right 1 _).trans hT))
  let μ_s : Fin T → Measure Bool :=
    fun s ↦ bernoulliMeasure true false ⟨θ (roundRobinActions T s), hθ_Icc _⟩
  let μ_seq : Measure (Fin T → Bool) := Measure.pi μ_s
  have hseq_eq : ∀ x : Fin T → Bool, μ_seq.real {x} = seqRewardProb θ (roundRobinActions T) x := by
    intro x
    rw [measureReal_def, show ({x} : Set (Fin T → Bool)) = Set.univ.pi fun s : Fin T ↦ {x s} by
      ext y; simp [funext_iff], Measure.pi_pi, ENNReal.toReal_prod, seqRewardProb_def]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    dsimp only [μ_s]
    rw [← measureReal_def, ← toMeasure_bernoulliArmProb_eq_bernoulliMeasure (hθ_Icc _),
      (isProbDist_bernoulliArmProb (hθ_Icc _)).measureReal_toMeasure_toPMF_singleton]
  let m (s : Fin T) : ℝ := if s.val % 2 = 0 then θ 0 else -θ 1
  let μT : ℝ := ∑ s : Fin T, m s
  have hμT_approx : |μT - (T : ℝ) / 2 * (θ 0 - θ 1)| ≤ 1 := by
    have hcount : ∀ a : Fin 2, (armPullCount (roundRobinActions T) a T : ℝ) =
        ∑ s : Fin T, if roundRobinActions T s = a then (1 : ℝ) else 0 := fun a ↦ by
      rw [armPullCount_def, show Finset.univ.filter
          (fun s : Fin T ↦ s.val < T ∧ roundRobinActions T s = a) =
        Finset.univ.filter (fun s : Fin T ↦ roundRobinActions T s = a) by ext s; simp,
        Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp
    have hμT_eq : μT = (armPullCount (roundRobinActions T) 0 T : ℝ) * θ 0 -
        (armPullCount (roundRobinActions T) 1 T : ℝ) * θ 1 := by
      rw [hcount 0, hcount 1, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [m]; by_cases hs : s.val % 2 = 0
      · simp [hs, roundRobinActions_eq_zero_iff.mpr hs]
      · simp [hs, roundRobinActions_eq_one_iff.mpr (by omega : s.val % 2 = 1)]
    rw [show μT - (T : ℝ) / 2 * (θ 0 - θ 1) =
      ((armPullCount (roundRobinActions T) 0 T : ℝ) - (T : ℝ) / 2) * θ 0 -
        ((armPullCount (roundRobinActions T) 1 T : ℝ) - (T : ℝ) / 2) * θ 1 by rw [hμT_eq]; ring]
    have hb (a : Fin 2) :
        |((armPullCount (roundRobinActions T) a T : ℝ) - (T : ℝ) / 2) * θ a| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (hθ_Icc a).1]
      exact (mul_le_mul (abs_armPullCount_roundRobinActions_sub_half_le T a) (hθ_Icc a).2
        (hθ_Icc a).1 (by norm_num)).trans_eq (by ring)
    exact (abs_sub _ _).trans (by linarith [hb 0, hb 1])
  let g (s : Fin T) (b : Bool) : ℝ :=
    (if s.val % 2 = 0 then (if b then (1 : ℝ) else 0) else -(if b then (1 : ℝ) else 0)) - m s
  let Z (s : Fin T) (x : Fin T → Bool) : ℝ := g s (x s)
  have hindep : iIndepFun Z μ_seq := iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
  have hZ_sub : ∀ s : Fin T, HasSubgaussianMGF (Z s) (1 / 4 : ℝ≥0) μ_seq := fun s ↦ by
    have hg_sub : HasSubgaussianMGF (g s) (1 / 4 : ℝ≥0) (μ_s s) := by
      by_cases hs : s.val % 2 = 0
      · rw [show g s = fun b : Bool ↦ (if b then (1 : ℝ) else 0) - θ 0 by ext b; simp [g, m, hs]]
        simpa [μ_s, roundRobinActions_eq_zero_iff.mpr hs] using
          hasSubgaussianMGF_bernoulli_centered (hθ_Icc 0)
      · rw [show g s = -(fun b : Bool ↦ (if b then (1 : ℝ) else 0) - θ 1) by
          ext b; simp [g, m, hs]; ring]
        simpa [μ_s, roundRobinActions_eq_one_iff.mpr (by omega : s.val % 2 = 1)] using
          (hasSubgaussianMGF_bernoulli_centered (hθ_Icc 1)).neg
    rw [← (measurePreserving_eval μ_s s).map_eq] at hg_sub
    exact hg_sub.of_map (measurePreserving_eval μ_s s).measurable.aemeasurable
  have hsum_Z : ∀ x : Fin T → Bool, ∑ s : Fin T, Z s x = roundRobinDiff T x - μT := fun x ↦ by
    dsimp only [Z, g, μT]; rw [Finset.sum_sub_distrib, ← roundRobinDiff_def]
  let v : ℝ := (T : ℝ) * Δ / 8
  have hv_pos : 0 < v := by dsimp [v]; positivity
  let bad : Set (Fin T → Bool) := {x | v ≤ |roundRobinDiff T x - μT|}
  have hbad_prob : μ_seq.real bad ≤ 2 * Real.exp (-(Δ ^ 2 / 32) * (T : ℝ)) := by
    have hsum_sub := HasSubgaussianMGF.sum_of_iIndepFun hindep (s := Finset.univ)
      fun s _ ↦ hZ_sub s
    rw [show (∑ _ : Fin T, (1 / 4 : ℝ≥0)) = (T : ℝ≥0) * (1 / 4 : ℝ≥0) by simp] at hsum_sub
    have hsub_set : bad ⊆ {x | v ≤ ∑ s : Fin T, Z s x} ∪ {x | v ≤ -(∑ s : Fin T, Z s x)} := by
      intro x hx; rw [Set.mem_ofPred_eq, ← hsum_Z x] at hx
      exact (le_abs.mp hx).elim Or.inl Or.inr
    have h1 := hsum_sub.measure_ge_le hv_pos.le
    have h2 := hsum_sub.neg.measure_ge_le hv_pos.le
    dsimp only [Pi.neg_apply] at h2
    have hexp_eq : -v ^ 2 / (2 * (((T : ℝ≥0) * (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ)) =
        -(Δ ^ 2 / 32) * (T : ℝ) := by
      rw [show 2 * (((T : ℝ≥0) * (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ) = (T : ℝ) / 2 by push_cast; ring]
      dsimp only [v]; field_simp [hT_pos.ne']; ring
    exact ((measureReal_mono hsub_set).trans (measureReal_union_le _ _)).trans
      (by rw [← hexp_eq]; linarith [h1, h2])
  let errGivenSeq (x : Fin T → Bool) : ℝ :=
    if bestArm θ = 0 then 1 - roundRobinProbZero ε T x else roundRobinProbZero ε T x
  have herr_le_one : ∀ x : Fin T → Bool, errGivenSeq x ≤ 1 := fun x ↦ by
    obtain ⟨h0, h1⟩ := roundRobinProbZero_mem_Icc ε T x
    dsimp only [errGivenSeq]; split_ifs <;> linarith
  have herr_good : ∀ x : Fin T → Bool, x ∉ bad →
      errGivenSeq x ≤ (1 / 2) * Real.exp (-(ε * Δ / 8) * (T : ℝ)) := by
    intro x hx_good
    have hx_lt : |roundRobinDiff T x - μT| < v := not_le.mp hx_good
    have hdiff_abs := abs_lt.mp hx_lt
    have hμ_abs := abs_le.mp hμT_approx
    have hb : 0 < 1 / ε := one_div_pos.mpr hε
    let μL := roundRobinDiff T x
    have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure μL (1 / ε)) :=
      TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μL
    rcases eq_zero_or_eq_one (bestArm θ) with hbest0 | hbest1
    · have hlt : θ 1 < θ 0 := by
        have h := huniq.lt_bestArm (b := 1) (by rw [hbest0]; decide); rwa [hbest0] at h
      have hΔ_eq : Δ = θ 0 - θ 1 := abs_of_pos (sub_pos.mpr hlt)
      have hμL_ge : (T : ℝ) * Δ / 4 ≤ μL := by
        dsimp only [μL, v] at hdiff_abs ⊢; nlinarith [hdiff_abs.1, hμ_abs.1, hΔ_eq, hTΔ]
      have hcompl :
          1 - (TauCeti.Probability.laplaceMeasure μL (1 / ε)).real (Set.Ici 0) =
            (TauCeti.Probability.laplaceMeasure μL (1 / ε)).real (Set.Ici 0)ᶜ := by
        rw [measureReal_compl measurableSet_Ici, probReal_univ]
      dsimp only [errGivenSeq]
      rw [ite_eq_left hbest0, roundRobinProbZero_def, ite_eq_left hε]
      change 1 - (TauCeti.Probability.laplaceMeasure μL (1 / ε)).real (Set.Ici 0) ≤ _
      rw [hcompl]
      calc (TauCeti.Probability.laplaceMeasure μL (1 / ε)).real (Set.Ici 0)ᶜ
          ≤ (TauCeti.Probability.laplaceMeasure μL (1 / ε)).real (Set.Iic 0) :=
            measureReal_mono fun _ hz ↦ le_of_not_ge hz
        _ = Real.exp ((0 - μL) / (1 / ε)) / 2 :=
            TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hb (by linarith [hv_pos])
        _ ≤ (1 / 2) * Real.exp (-(ε * Δ / 8) * (T : ℝ)) := by
            have hexp_le : (0 - μL) / (1 / ε) ≤ -(ε * Δ / 8) * (T : ℝ) := by
              rw [show (0 - μL) / (1 / ε) = -ε * μL by field_simp [hε.ne']; ring]
              nlinarith [hμL_ge]
            linarith [Real.exp_le_exp.mpr hexp_le]
    · have hlt : θ 0 < θ 1 := by
        have h := huniq.lt_bestArm (b := 0) (by rw [hbest1]; decide); rwa [hbest1] at h
      have hΔ_eq : Δ = θ 1 - θ 0 := by
        dsimp only [Δ]; rw [abs_sub_comm]; exact abs_of_pos (sub_pos.mpr hlt)
      have hμL_le : μL ≤ -(T : ℝ) * Δ / 4 := by
        dsimp only [μL, v] at hdiff_abs ⊢; nlinarith [hdiff_abs.2, hμ_abs.2, hΔ_eq, hTΔ]
      let x₀ : ℝ := -(T : ℝ) * Δ / 8
      have hμL_x₀ : μL ≤ x₀ := by dsimp [x₀, v] at hv_pos ⊢; linarith
      dsimp only [errGivenSeq]
      rw [ite_eq_right (by rw [hbest1]; decide : bestArm θ ≠ 0),
        roundRobinProbZero_def, ite_eq_left hε]
      calc (TauCeti.Probability.laplaceMeasure μL (1 / ε)).real (Set.Ici 0)
          ≤ (TauCeti.Probability.laplaceMeasure μL (1 / ε)).real (Set.Ioi x₀) :=
            measureReal_mono fun z (hz : 0 ≤ z) ↦
              show x₀ < z by dsimp [x₀, v] at hv_pos ⊢; linarith
        _ = Real.exp (-(x₀ - μL) / (1 / ε)) / 2 :=
            TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb hμL_x₀
        _ ≤ (1 / 2) * Real.exp (-(ε * Δ / 8) * (T : ℝ)) := by
            have hexp_le : -(x₀ - μL) / (1 / ε) ≤ -(ε * Δ / 8) * (T : ℝ) := by
              rw [show -(x₀ - μL) / (1 / ε) = -ε * (x₀ - μL) by field_simp [hε.ne']]
              dsimp [x₀]; nlinarith [hμL_le]
            linarith [Real.exp_le_exp.mpr hexp_le]
  rw [errorProb_roundRobinLaplacePolicy_eq ε hθ]
  simp_rw [← hseq_eq]
  let η : ℝ := (1 / 2) * Real.exp (-(ε * Δ / 8) * (T : ℝ))
  have hη_nonneg : 0 ≤ η := by dsimp [η]; positivity
  classical
  have hpt : ∀ x : Fin T → Bool,
      μ_seq.real {x} * errGivenSeq x ≤
        (if x ∈ bad then μ_seq.real {x} else 0) + μ_seq.real {x} * η := fun x ↦ by
    have hμx : 0 ≤ μ_seq.real {x} := measureReal_nonneg
    by_cases hx : x ∈ bad
    · rw [ite_eq_left hx]; nlinarith [mul_le_mul_of_nonneg_left (herr_le_one x) hμx]
    · rw [ite_eq_right hx, zero_add]; exact mul_le_mul_of_nonneg_left (herr_good x hx) hμx
  have hset_sum : ∀ S : Set (Fin T → Bool),
      μ_seq.real S = ∑ x : Fin T → Bool, if x ∈ S then μ_seq.real {x} else 0 := fun S ↦ by
    have hS : S = ⋃ x ∈ Finset.univ.filter (· ∈ S), ({x} : Set (Fin T → Bool)) := by ext x; simp
    conv_lhs => rw [hS]
    rw [measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun a _ ↦ MeasurableSet.singleton a), Finset.sum_filter]
  have huniv_sum : (∑ x : Fin T → Bool, μ_seq.real {x}) = 1 := by
    have : IsProbabilityMeasure μ_seq := inferInstance
    have huniv := (hset_sum Set.univ).symm.trans (probReal_univ (μ := μ_seq))
    simpa only [Set.mem_univ, ↓reduceIte] using huniv
  calc ∑ x : Fin T → Bool, μ_seq.real {x} * errGivenSeq x
      ≤ ∑ x : Fin T → Bool, ((if x ∈ bad then μ_seq.real {x} else 0) + μ_seq.real {x} * η) :=
        Finset.sum_le_sum fun x _ ↦ hpt x
    _ = μ_seq.real bad + η := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hset_sum bad, huniv_sum, one_mul]
    _ ≤ upper T := by dsimp [upper, η]; linarith [hbad_prob]

/-! ### 4. Concrete Instantiation of `lowerBound` -/

private lemma isProbDist_uniformTwoArm : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  rw [isProbDist_iff]; refine ⟨fun _ ↦ by norm_num, ?_⟩; rw [Fin.sum_univ_two]; norm_num

/-- Concrete instantiation of `lowerBound` on `roundRobinLaplacePolicy`: for every `ε > 0` and
every two-arm Bernoulli instance `θ_star ∈ paramSpace 2` with a unique best arm, the asymptotic
error exponent of `roundRobinLaplacePolicy ε` is bounded above by `optExponent ε θ_star`. -/
theorem lowerBound_roundRobinLaplacePolicy {ε : ℝ} (hε : 0 < ε)
    {θ_star : Fin 2 → ℝ} (hθ : θ_star ∈ paramSpace 2) (huniq : HasUniqueBestArm θ_star) :
    limsup (fun T : ℕ ↦ -(1 / (T : ℝ)) * Real.log ((roundRobinLaplacePolicy ε T).errorProb θ_star))
      atTop ≤ optExponent ε θ_star :=
  lowerBound (by decide) hε.le (isConsistent_roundRobinLaplacePolicy hε)
    (isEpsDP_roundRobinLaplacePolicy hε) isProbDist_uniformTwoArm
    (fun _ hθ_in a ↦ ae_tendsto_roundRobinLaplacePolicy_allocation ε hθ_in a) hθ huniq

/-- Canonical two-arm Bernoulli benchmark instance `θ = (3 / 4, 1 / 4) ∈ (0, 1)^2`. -/
noncomputable def twoArmBenchmark : Fin 2 → ℝ := ![3 / 4, 1 / 4]

lemma twoArmBenchmark_def : twoArmBenchmark = ![3 / 4, 1 / 4] := rfl

@[simp] theorem twoArmBenchmark_zero : twoArmBenchmark 0 = 3 / 4 := rfl

@[simp] theorem twoArmBenchmark_one : twoArmBenchmark 1 = 1 / 4 := rfl

/-- The benchmark instance `twoArmBenchmark = (3 / 4, 1 / 4)` belongs to `paramSpace 2`. -/
theorem twoArmBenchmark_mem_paramSpace : twoArmBenchmark ∈ paramSpace 2 := by
  rw [mem_paramSpace_iff]; intro a; rcases eq_zero_or_eq_one a with rfl | rfl <;> simp <;> norm_num

/-- The benchmark instance `twoArmBenchmark = (3 / 4, 1 / 4)` has a unique best arm. -/
theorem hasUniqueBestArm_twoArmBenchmark : HasUniqueBestArm twoArmBenchmark := by
  rw [hasUniqueBestArm_iff]; refine ⟨0, fun b hb ↦ ?_⟩
  rcases eq_zero_or_eq_one b with rfl | rfl <;> [exact absurd rfl hb; (simp; norm_num)]

/-- Arm `0` is the canonical best arm of `twoArmBenchmark = (3 / 4, 1 / 4)`. -/
@[simp] theorem bestArm_twoArmBenchmark : bestArm twoArmBenchmark = 0 := by
  refine HasUniqueBestArm.bestArm_eq fun b hb ↦ ?_
  rcases eq_zero_or_eq_one b with rfl | rfl <;> [exact absurd rfl hb; (simp; norm_num)]

/-- Concrete benchmark instantiation of `lowerBound` at `twoArmBenchmark = (3 / 4, 1 / 4)` for
`roundRobinLaplacePolicy ε` (`ε > 0`). -/
theorem lowerBound_roundRobinLaplacePolicy_twoArmBenchmark {ε : ℝ} (hε : 0 < ε) :
    limsup (fun T : ℕ ↦
      -(1 / (T : ℝ)) * Real.log ((roundRobinLaplacePolicy ε T).errorProb twoArmBenchmark))
      atTop ≤ optExponent ε twoArmBenchmark :=
  lowerBound_roundRobinLaplacePolicy hε twoArmBenchmark_mem_paramSpace
    hasUniqueBestArm_twoArmBenchmark

end Papers.arxiv_2610_04600
