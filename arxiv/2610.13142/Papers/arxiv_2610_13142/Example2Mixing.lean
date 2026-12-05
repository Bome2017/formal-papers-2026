module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Inoue, Michel Mandjes, Liron
   Ravner, "Structure-Aware Online Optimization of the Age of Information with Unknown System
   Statistics", arXiv:2610.13142 (v1), https://arxiv.org/abs/2610.13142. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13142.AoIModel
public import Papers.arxiv_2610_13142.Example2TaggedBase

import PaperLib.Probability.Queueing.LindleyCycleMoment
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Non-Asymptotic Tagged-Stream Sojourn-Time Mixing Bounds for the $M+M/GI/1$ Queue

This module proves the pointwise and uniform non-asymptotic $O(1/n)$ mean-squared error mixing
bounds for centered empirical averages of bounded measurable (and uniformly
Lipschitz-differentiable parameterized) functions of the Bernoulli($p$)-thinned FIFO
$M(\lambda) + M(\lambda_{\mathrm{bg}})/GI/1$ tagged-stream sojourn-time sequence under standard
Lean axioms, together with a joint non-vacuity witness on $\mathrm{Exp}(2)$.

## Main declarations

* `Papers.arxiv_2610_13142.lem_D_mixing_part1_uniform`,
  `Papers.arxiv_2610_13142.lem_D_mixing_part1`:
  non-asymptotic $O(1/n)$ mean-squared error bound
  (`K₁ = 6 m_w (1 + (λ_max + λ_bg) / λ_min)`) for single measurable `[0, 1]` test functions
  evaluated along the tagged arrival stream, uniform over $\lambda \in \mathcal{L}$ and
  $d_0 \in [0, w]$.
* `Papers.arxiv_2610_13142.lem_D_mixing_part2`:
  non-asymptotic $O(1/n)$ uniform mean-squared error bound
  (`K₂ = 2 K₁ + 8 (ℓ₂ - ℓ₁)^2 m̄^2 K₁`) over uniformly Lipschitz-differentiable function classes
  `{f ℓ : ℓ ∈ [ℓ₁, ℓ₂]}` evaluated along the tagged arrival stream.
* `Papers.arxiv_2610_13142.mg1_sojourn_mixing_expMeasure_witness`:
  joint non-vacuity witness on $\mu_H = \mathrm{Exp}(2)$ instantiating the PASTA stationary
  sojourn identity and both tagged-stream mixing bounds.

## Source correspondence

* `arXiv:2610.13142v1`, Appendix C, Lemma 12, parts (i)
  `\eqref{eq:D_mixing}` and (ii) `\eqref{eq:D_mixing_2}`: regenerative cycle decomposition of
  tagged-stream cycles, pointwise mixing, and uniform mixing over differentiable function classes.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_13142

private local instance instIsProbabilityMeasureMg1BaseLaw
    (μH : Measure ℝ) [IsProbabilityMeasure μH] : IsProbabilityMeasure (mg1BaseLaw μH) :=
  isProbabilityMeasure_mg1BaseLaw μH

private local instance instIsProbabilityMeasureMmg1BaseLaw
    (μH : Measure ℝ) [IsProbabilityMeasure μH] : IsProbabilityMeasure (mmg1BaseLaw μH) :=
  isProbabilityMeasure_mmg1BaseLaw μH

private local instance instIsProbabilityMeasureUnitUniformMeasure :
    IsProbabilityMeasure unitUniformMeasure := isProbabilityMeasure_unitUniformMeasure

private local instance instIsProbabilityMeasureMmg1MarkLaw :
    IsProbabilityMeasure mmg1MarkLaw := isProbabilityMeasure_mmg1MarkLaw

/-! ### 1. Tagged Regenerative Cycle Decomposition and Pointwise $O(1/n)$ Mixing -/

private lemma measurable_finset_sum_nat {α : Type*} (m : MeasurableSpace α) (s : Finset ℕ)
    {f : ℕ → α → ℕ} (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  let _ : DiscreteMeasurableSpace ℕ := inferInstance
  have hadd : Measurable (fun q : ℕ × ℕ ↦ q.1 + q.2) := Measurable.of_discrete
  induction s using Finset.induction_on with
  | empty => simp [@measurable_const ℕ α _ m 0]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact hadd.comp ((hf a (Finset.mem_insert_self a s)).prodMk
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma measurableSet_sum_mmg1CycleTagCount_lt (w₁ Λ p : ℝ) {j k : ℕ} (hjk : j ≤ k + 1)
    (n : ℕ) :
    MeasurableSet[(isStoppingTime_taggedRegenTop w₁ Λ k).measurableSpace]
      {v | ∑ r ∈ Finset.range j, mmg1CycleTagCount w₁ Λ p r v < n} := by
  let _ : DiscreteMeasurableSpace ℕ := inferInstance
  exact (measurable_finset_sum_nat (isStoppingTime_taggedRegenTop w₁ Λ k).measurableSpace
    (Finset.range j) fun r hr ↦ measurable_mmg1CycleTagCount_stopped w₁ Λ p
      (Nat.le_of_lt_succ ((Finset.mem_range.mp hr).trans_le hjk))) measurableSet_Iio

private def taggedStopCycle (w₁ Λ p : ℝ) (n : ℕ) (v : mmg1EpochStepSpace) : ℕ :=
  let _ := Classical.dec (∃ r : ℕ, n ≤ ∑ s ∈ Finset.range (r + 1), mmg1CycleTagCount w₁ Λ p s v)
  if h : ∃ r : ℕ, n ≤ ∑ s ∈ Finset.range (r + 1), mmg1CycleTagCount w₁ Λ p s v
  then Nat.find h else 0

private lemma measurable_taggedStopCycle (w₁ Λ p : ℝ) (n : ℕ) :
    Measurable (taggedStopCycle w₁ Λ p n) := by
  classical
  let _ : DiscreteMeasurableSpace ℕ := inferInstance
  let S (r : ℕ) (v : mmg1EpochStepSpace) : ℕ :=
    ∑ s ∈ Finset.range (r + 1), mmg1CycleTagCount w₁ Λ p s v
  let A (r : ℕ) : Set mmg1EpochStepSpace := {v | n ≤ S r v}
  have hA (r : ℕ) : MeasurableSet (A r) :=
    (measurable_finset_sum_nat inferInstance (Finset.range (r + 1)) fun s _ ↦
      measurable_mmg1CycleTagCount w₁ Λ p s) measurableSet_Ici
  refine measurable_to_countable' fun k ↦ ?_
  rcases k with _ | k
  · rw [show taggedStopCycle w₁ Λ p n ⁻¹' {0} = A 0 ∪ (⋃ r : ℕ, A r)ᶜ from Set.ext fun v ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
        Set.mem_iUnion, A, S, Set.mem_ofPred_eq]; rw [taggedStopCycle]
      split_ifs with hex
      · exact (Nat.find_eq_zero hex).trans (by simp [hex])
      · simp [hex]]
    exact (hA 0).union (MeasurableSet.iUnion hA).compl
  · rw [show taggedStopCycle w₁ Λ p n ⁻¹' {k + 1} =
        A (k + 1) ∩ ⋂ r ∈ Finset.range (k + 1), (A r)ᶜ from Set.ext fun v ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Set.mem_compl_iff, A, S, Set.mem_ofPred_eq]; rw [taggedStopCycle]
      split_ifs with hex
      · exact ⟨fun h ↦ ⟨h ▸ Nat.find_spec hex, fun r hr ↦ Nat.find_min hex (h ▸ hr)⟩,
          fun ⟨hk, hlt⟩ ↦ (Nat.find_eq_iff hex).mpr ⟨hk, hlt⟩⟩
      · simp only [false_iff, not_and, not_forall, not_not]
        intro hk; exact absurd ⟨k + 1, hk⟩ hex]
    exact (hA (k + 1)).inter
      (MeasurableSet.biInter (Finset.range (k + 1)).countable_toSet fun r _ ↦ (hA r).compl)

private lemma sum_mmg1CycleTagCount_eq_count {w₁ Λ p : ℝ} {v : mmg1EpochStepSpace}
    (hfin : ∀ r : ℕ, taggedRegenTop w₁ Λ r v ≠ ⊤) (k : ℕ) :
    ∑ s ∈ Finset.range (k + 1), mmg1CycleTagCount w₁ Λ p s v =
      Nat.count (fun m ↦ v.2 m < p) (mg1RegenNat w₁ Λ k v.1) := by
  classical
  have hS := mg1RegenNat_pos_and_strictMono fun r ↦ (taggedRegenTop_apply w₁ Λ r v) ▸ hfin r
  induction k with
  | zero => rw [Finset.sum_range_one, mmg1CycleTagCount_zero, Nat.count_eq_card_filter_range]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, mmg1CycleTagCount_succ, Nat.count_eq_card_filter_range,
      Nat.count_eq_card_filter_range]
    simp_rw [Finset.card_filter]
    exact Finset.sum_range_add_sum_Ico (fun m ↦ if v.2 m < p then (1 : ℕ) else 0)
      (hS.2 (Nat.lt_succ_self k)).le

private lemma sum_range_count_nth {P : ℕ → Prop} [DecidablePred P] (hP : {m : ℕ | P m}.Infinite)
    (M : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (Nat.count P M), f (Nat.nth P i) =
      ∑ m ∈ Finset.range M, if P m then f m else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ Nat.nth P i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi; rw [Finset.mem_range] at hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.nth_mem_of_infinite hP i⟩
    by_contra! hle
    have hcnt := Nat.count_monotone P hle; rw [Nat.count_nth_of_infinite hP i] at hcnt; omega
  · intro _ _ _ _ heq; exact (Nat.nth_strictMono hP).injective heq
  · intro m hm; rw [Finset.mem_filter, Finset.mem_range] at hm
    refine ⟨Nat.count P m, Finset.mem_range.mpr ?_, Nat.nth_count hm.2⟩
    have hcnt := Nat.count_monotone P (Nat.succ_le_of_lt hm.1)
    rw [Nat.count_succ, ite_eq_left_iff.mpr fun hnot ↦ absurd hm.2 hnot] at hcnt; omega

private lemma taggedCycle_decomp_ae (μH : Measure ℝ) {w₁ Λ p : ℝ} {g : ℝ → ℝ}
    (hg_mem : ∀ d ≥ 0, g d ∈ Set.Icc 0 1) (hw₁ : 0 ≤ w₁)
    (hmean : mg1StationarySojournMean μH Λ g ∈ Set.Icc 0 1) {n : ℕ} (hn : 1 ≤ n)
    {v : mmg1EpochStepSpace} (hfin : ∀ r : ℕ, taggedRegenTop w₁ Λ r v ≠ ⊤)
    (hinf : Set.Infinite {m : ℕ | v.2 m < p}) :
    let C := fun r ↦ mmg1CycleTagCount w₁ Λ p r v
    let U := fun r ↦ mmg1CycleSum μH w₁ Λ p g r v
    let N := fun r ↦ mg1CycleLen w₁ Λ r v.1
    let t := taggedStopCycle w₁ Λ p n v
    let S_emp := ∑ i ∈ Finset.range n,
      (g (mmg1TaggedSojournFromWait w₁ Λ p v i) - mg1StationarySojournMean μH Λ g)
    let M_lim := ∑ j ∈ Finset.Icc 1 t, U j
    let R := U 0 + M_lim - S_emp
    let X := fun j ↦ if ∑ r ∈ Finset.range j, C r < n then U j else 0
    let Y := fun j ↦ if ∑ r ∈ Finset.range j, C r < n then (N j : ℝ) ^ 2 else 0
    (∀ M ≥ t, ∑ j ∈ Finset.Icc 1 M, X j = M_lim) ∧
      R ^ 2 ≤ (N t : ℝ) ^ 2 ∧
      (∀ M ≥ t, (N t : ℝ) ^ 2 ≤ (N 0 : ℝ) ^ 2 + ∑ j ∈ Finset.Icc 1 M, Y j) := by
  classical
  intro C U N t S_emp M_lim R X Y
  have hS := mg1RegenNat_pos_and_strictMono fun r ↦ (taggedRegenTop_apply w₁ Λ r v) ▸ hfin r
  have hS_ge (r : ℕ) : r + 1 ≤ mg1RegenNat w₁ Λ r v.1 := by
    induction r with
    | zero => exact hS.1
    | succ r ih => exact Nat.succ_le_of_lt (ih.trans_lt (hS.2 (Nat.lt_succ_self r)))
  have hex : ∃ r : ℕ, n ≤ ∑ s ∈ Finset.range (r + 1), C s := by
    let r₀ := Nat.nth (fun m ↦ v.2 m < p) n
    refine ⟨r₀, ?_⟩
    change n ≤ ∑ s ∈ Finset.range (r₀ + 1), mmg1CycleTagCount w₁ Λ p s v
    rw [sum_mmg1CycleTagCount_eq_count hfin r₀]
    have hcnt := Nat.count_monotone (fun m ↦ v.2 m < p) (hS_ge r₀)
    rw [Nat.count_succ, ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.nth_mem_of_infinite hinf n) hnot,
      Nat.count_nth_of_infinite hinf n] at hcnt
    omega
  have ht_eq : t = Nat.find hex := by
    dsimp only [t, taggedStopCycle]; split_ifs with h <;> [rfl; exact absurd hex h]
  have ht_spec : n ≤ ∑ s ∈ Finset.range (t + 1), C s := ht_eq ▸ Nat.find_spec hex
  have ht_min : ∀ r < t, ∑ s ∈ Finset.range (r + 1), C s < n := fun r hr ↦
    lt_of_not_ge (Nat.find_min hex (ht_eq ▸ hr))
  have hlt_iff {j : ℕ} (hj : 1 ≤ j) : ∑ r ∈ Finset.range j, C r < n ↔ j ≤ t := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
    refine ⟨fun hlt ↦ ?_, fun hle ↦ ht_min k (Nat.lt_of_succ_le hle)⟩
    by_contra! hgt
    have := Finset.sum_le_sum_of_subset (Finset.range_mono (show t + 1 ≤ k + 1 from hgt)) (f := C)
    omega
  have hX_sum (M : ℕ) (hMt : t ≤ M) : ∑ j ∈ Finset.Icc 1 M, X j = M_lim := by
    dsimp only [M_lim]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hMt)]
    · exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun hnot ↦
        absurd ((hlt_iff (Finset.mem_Icc.mp hj).1).mpr (Finset.mem_Icc.mp hj).2) hnot
    · intro j hj1 hj2; rw [Finset.mem_Icc] at hj1 hj2
      exact ite_eq_right_iff.mpr fun hlt ↦ absurd ((hlt_iff hj1.1).mp hlt) (by omega)
  let c_raw (m : ℕ) : ℝ := g (mg1SojournFromWait w₁ Λ v.1 m) - mg1StationarySojournMean μH Λ g
  have hU_sum_aux (k : ℕ) : U 0 + ∑ j ∈ Finset.Icc 1 k, U j =
      ∑ m ∈ Finset.range (mg1RegenNat w₁ Λ k v.1), if v.2 m < p then c_raw m else 0 := by
    induction k with
    | zero => simp [U, c_raw]
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), add_left_comm (U 0), ih, add_comm (U (k + 1))]
      simpa [U, c_raw] using Finset.sum_range_add_sum_Ico
        (fun m ↦ if v.2 m < p then c_raw m else 0) (hS.2 (Nat.lt_succ_self k)).le
  let T : ℕ := ∑ s ∈ Finset.range (t + 1), C s
  have hUM_eq : U 0 + M_lim = ∑ i ∈ Finset.range T,
      (g (mmg1TaggedSojournFromWait w₁ Λ p v i) - mg1StationarySojournMean μH Λ g) := by
    dsimp only [M_lim]
    rw [hU_sum_aux t, ← sum_range_count_nth hinf (mg1RegenNat w₁ Λ t v.1) c_raw,
      ← sum_mmg1CycleTagCount_eq_count hfin t]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [c_raw, mmg1TaggedSojournFromWait_apply, mmg1TaggedIdxFromWait_apply]
  have hR_abs : |R| ≤ (T - n : ℝ) := by
    rw [show R = ∑ i ∈ Finset.Ico n T,
        (g (mmg1TaggedSojournFromWait w₁ Λ p v i) - mg1StationarySojournMean μH Λ g) from by
      dsimp only [R, S_emp]; rw [hUM_eq, ← Finset.sum_range_add_sum_Ico _ ht_spec]; ring]
    calc |∑ i ∈ Finset.Ico n T, _|
        ≤ ∑ _ ∈ Finset.Ico n T, (1 : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            have hgi := hg_mem _ (mmg1TaggedSojournFromWait_nonneg hw₁ Λ p v i)
            exact abs_le.mpr ⟨by linarith [hgi.1, hmean.2], by linarith [hgi.2, hmean.1]⟩)
      _ = (T : ℝ) - n := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico,
          Nat.cast_sub ht_spec]
  have hT_sub_le : T - n ≤ N t := by
    by_cases ht0 : t = 0
    · have hC0 : C 0 ≤ N 0 := by
        dsimp only [C, N]
        rw [mmg1CycleTagCount_zero, mg1CycleLen_apply, lindleyCycleLen_zero, ← mg1RegenNat_apply]
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
      have hT0 : T = C 0 := by dsimp only [T]; rw [ht0, Finset.sum_range_one]
      rw [ht0]; omega
    · obtain ⟨k, hk⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)).symm⟩
      have hT_split : T = ∑ s ∈ Finset.range (k + 1), C s + C (k + 1) := by
        dsimp only [T]; rw [hk, Finset.sum_range_succ]
      have hk_lt := ht_min k (by omega)
      have hCk : C (k + 1) ≤ N (k + 1) := by
        dsimp only [C, N]
        rw [mmg1CycleTagCount_succ, mg1CycleLen_apply, lindleyCycleLen_succ,
          ← mg1RegenNat_apply, ← mg1RegenNat_apply]
        exact (Finset.card_filter_le _ _).trans_eq (Nat.card_Ico _ _)
      rw [hk]; omega
  have hR_sq : R ^ 2 ≤ (N t : ℝ) ^ 2 := by
    have hcast : ((T - n : ℕ) : ℝ) ≤ (N t : ℝ) := Nat.cast_le.mpr hT_sub_le
    rw [Nat.cast_sub ht_spec] at hcast
    rw [← sq_abs R]; exact pow_le_pow_left₀ (abs_nonneg R) (hR_abs.trans hcast) 2
  have hNt_le (M : ℕ) (hMt : t ≤ M) :
      (N t : ℝ) ^ 2 ≤ (N 0 : ℝ) ^ 2 + ∑ j ∈ Finset.Icc 1 M, Y j := by
    have hY_nn (j : ℕ) : 0 ≤ Y j := by dsimp only [Y]; split_ifs <;> positivity
    by_cases ht0 : t = 0
    · rw [ht0]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hY_nn j)
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
      have hYt : Y t = (N t : ℝ) ^ 2 := by
        dsimp only [Y]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd ((hlt_iff ht1).mpr le_rfl) hnot
      exact (hYt.symm.trans_le (Finset.single_le_sum (fun j _ ↦ hY_nn j)
        (Finset.mem_Icc.mpr ⟨ht1, hMt⟩))).trans (le_add_of_nonneg_left (sq_nonneg _))
  exact ⟨hX_sum, hR_sq, hNt_le⟩

private lemma sum_ind_mul_B_le {w₁ Λ p : ℝ} {n : ℕ} {v : mmg1EpochStepSpace}
    (hfin : ∀ r : ℕ, taggedRegenTop w₁ Λ r v ≠ ⊤) (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M,
      (if ∑ r ∈ Finset.range j, mmg1CycleTagCount w₁ Λ p r v < n then (1 : ℝ) else 0) *
        (if (taggedShiftAtRegen w₁ Λ (j - 1) v).2 0 < p then (1 : ℝ) else 0) ≤ (n : ℝ) := by
  let C (r : ℕ) : ℕ := mmg1CycleTagCount w₁ Λ p r v
  let S_part (j : ℕ) : ℕ := ∑ r ∈ Finset.range j, C r
  let I (j : ℕ) : ℝ := if S_part j < n then 1 else 0
  let B (j : ℕ) : ℝ := if (taggedShiftAtRegen w₁ Λ (j - 1) v).2 0 < p then 1 else 0
  have hS := mg1RegenNat_pos_and_strictMono fun r ↦ (taggedRegenTop_apply w₁ Λ r v) ▸ hfin r
  have hB_le_C {j : ℕ} (hj : 1 ≤ j) : B j ≤ (C j : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
    simp only [B, C, Nat.add_sub_cancel, taggedShiftAtRegen_apply, add_zero, mmg1CycleTagCount_succ]
    split_ifs with htag
    · exact_mod_cast Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨le_rfl, hS.2 (Nat.lt_succ_self m)⟩, htag⟩⟩
    · exact Nat.cast_nonneg _
  let T : Finset ℕ := (Finset.Icc 1 M).filter fun j ↦ S_part j < n
  rcases T.eq_empty_or_nonempty with hT_emp | hT_ne
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      have hjT : j ∉ T := by rw [hT_emp]; simp
      simp only [T, Finset.mem_filter, hj, true_and, C, S_part] at hjT
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjT), zero_mul]]
    exact Nat.cast_nonneg n
  · let J : ℕ := T.max' hT_ne
    have hJT : J ∈ T := Finset.max'_mem T hT_ne
    have hJ_Icc : J ∈ Finset.Icc 1 M := (Finset.mem_filter.mp hJT).1
    have hterm {j : ℕ} (hj : j ∈ Finset.Icc 1 M) :
        I j * B j ≤ (if j < J then (C j : ℝ) else 0) + (if j = J then 1 else 0) := by
      have hI : I j ≤ 1 := by dsimp only [I]; split_ifs <;> norm_num
      have hB0 : 0 ≤ B j := by dsimp only [B]; split_ifs <;> norm_num
      rcases lt_trichotomy j J with hjJ | rfl | hJj
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjJ h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hjJ.ne), add_zero]
        exact (mul_le_mul_of_nonneg_right hI hB0).trans
          ((one_mul _).trans_le (hB_le_C (Finset.mem_Icc.mp hj).1))
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
        have hB1 : B J ≤ 1 := by dsimp only [B]; split_ifs <;> norm_num
        exact (mul_le_mul_of_nonneg_right hI hB0).trans (by linarith)
      · have hjT : j ∉ T := fun hj' ↦ absurd (Finset.le_max' T j hj') (not_le_of_gt hJj)
        simp only [T, Finset.mem_filter, hj, true_and] at hjT
        simp only [I, hjT, ↓reduceIte, zero_mul]; positivity
    have hsum1 : ∑ j ∈ Finset.Icc 1 M, (if j < J then (C j : ℝ) else 0) ≤ (S_part J : ℝ) := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq
        (by dsimp only [S_part]; push_cast; rfl)
    calc ∑ j ∈ Finset.Icc 1 M, I j * B j
        ≤ ∑ j ∈ Finset.Icc 1 M, ((if j < J then (C j : ℝ) else 0) + (if j = J then 1 else 0)) :=
          Finset.sum_le_sum fun j hj ↦ hterm hj
      _ = (∑ j ∈ Finset.Icc 1 M, (if j < J then (C j : ℝ) else 0)) +
            ∑ j ∈ Finset.Icc 1 M, (if j = J then (1 : ℝ) else 0) := Finset.sum_add_distrib
      _ ≤ (S_part J : ℝ) + 1 := add_le_add hsum1 (by simp [hJ_Icc])
      _ ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_filter.mp hJT).2

private lemma integrable_and_integral_mmg1CycleLen_sq_le {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH : Integrable id μH) {w₁ Λ C : ℝ} (hΛ : 0 < Λ)
    (hrho : mg1TrafficIntensity Λ μH < 1)
    (hbound : ∀ w₀ ∈ ({w₁, (0 : ℝ)} : Set ℝ),
      let _ : IsProbabilityMeasure (mg1IncrementLaw Λ μH) := isProbabilityMeasure_mg1IncrementLaw hΛ
      Integrable (fun y : ℕ → ℝ ↦ (lindleyCycleLen (fun n y ↦ y n) 0 y : ℝ) ^ 2)
        (markovChainLaw (Measure.dirac w₀) (lindleyKernel (mg1IncrementLaw Λ μH))) ∧
      ∫ y, (lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) 0 y : ℝ) ^ 2
        ∂markovChainLaw (Measure.dirac w₀) (lindleyKernel (mg1IncrementLaw Λ μH)) ≤ C)
    (r : ℕ) :
    Integrable (fun v : mmg1EpochStepSpace ↦ (mg1CycleLen w₁ Λ r v.1 : ℝ) ^ 2)
        (mmg1BaseLaw μH) ∧
      ∫ v : mmg1EpochStepSpace, (mg1CycleLen w₁ Λ r v.1 : ℝ) ^ 2 ∂(mmg1BaseLaw μH) ≤ C := by
  have _ : IsProbabilityMeasure (mg1IncrementLaw Λ μH) := isProbabilityMeasure_mg1IncrementLaw hΛ
  let P0 := mg1BaseLaw μH
  have _ : IsProbabilityMeasure P0 := isProbabilityMeasure_mg1BaseLaw μH
  have hcyc_meas : Measurable (fun y : ℕ → ℝ ↦ (lindleyCycleLen (fun n y ↦ y n) 0 y : ℝ) ^ 2) :=
    (continuous_of_discreteTopology.measurable.comp
      (measurable_lindleyCycleLen measurable_pi_apply 0)).pow_const 2
  have hzero (w₀ : ℝ) (hw₀ : w₀ ∈ ({w₁, (0 : ℝ)} : Set ℝ)) :
      Integrable (fun u ↦ (mg1CycleLen w₀ Λ 0 u : ℝ) ^ 2) P0 ∧
        ∫ u, (mg1CycleLen w₀ Λ 0 u : ℝ) ^ 2 ∂P0 ≤ C := by
    have hlaw := hasLaw_mg1WaitFromWait_markovChainLaw hsupp w₀ hΛ
    obtain ⟨hint, hle⟩ := hbound w₀ hw₀
    rw [← hlaw.map_eq, integrable_map_measure hcyc_meas.aestronglyMeasurable
      (measurable_mg1WaitPath w₀ Λ).aemeasurable] at hint
    have heq : ∫ u, (mg1CycleLen w₀ Λ 0 u : ℝ) ^ 2 ∂P0 =
        ∫ y, (lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) 0 y : ℝ) ^ 2
          ∂markovChainLaw (Measure.dirac w₀) (lindleyKernel (mg1IncrementLaw Λ μH)) := by
      rw [← hlaw.map_eq, integral_map (measurable_mg1WaitPath w₀ Λ).aemeasurable
        hcyc_meas.aestronglyMeasurable]
      dsimp only [P0]; simp only [mg1CycleLen_apply]
    exact ⟨by simpa [mg1CycleLen_apply, Function.comp_def] using hint, heq ▸ hle⟩
  have hmg : Integrable (fun u ↦ (mg1CycleLen w₁ Λ r u : ℝ) ^ 2) P0 ∧
      ∫ u, (mg1CycleLen w₁ Λ r u : ℝ) ^ 2 ∂P0 ≤ C := by
    cases r with
    | zero => exact hzero w₁ (by simp)
    | succ k =>
      obtain ⟨hint0, hle0⟩ := hzero 0 (by simp)
      have hmp := measurePreserving_shiftAtRegen hsupp hH w₁ hΛ hrho k
      have hae : (fun u ↦ (mg1CycleLen w₁ Λ (k + 1) u : ℝ) ^ 2) =ᵐ[P0]
          fun u ↦ (mg1CycleLen 0 Λ 0 (shiftAtRegen w₁ Λ k u) : ℝ) ^ 2 := by
        filter_upwards [ae_mg1RegenTop_ne_top hsupp hH w₁ hΛ hrho] with u hfin
        rw [(mg1Cycle_succ_eq_shiftAtRegen μH (fun x ↦ x) k hfin).1]
      have h0_meas : Measurable (fun u ↦ (mg1CycleLen 0 Λ 0 u : ℝ) ^ 2) :=
        (continuous_of_discreteTopology.measurable.comp (measurable_mg1CycleLen 0 Λ 0)).pow_const 2
      have heq : ∫ u, (mg1CycleLen w₁ Λ (k + 1) u : ℝ) ^ 2 ∂P0 =
          ∫ u, (mg1CycleLen 0 Λ 0 u : ℝ) ^ 2 ∂P0 := by
        rw [integral_congr_ae hae]
        change ∫ u, (fun v ↦ (mg1CycleLen 0 Λ 0 v : ℝ) ^ 2) (shiftAtRegen w₁ Λ k u) ∂P0 = _
        rw [← integral_map hmp.measurable.aemeasurable h0_meas.aestronglyMeasurable, hmp.map_eq]
      exact ⟨(hmp.integrable_comp_of_integrable hint0).congr hae.symm, heq ▸ hle0⟩
  have hmp := measurePreserving_fst_mmg1BaseLaw μH
  have hmeas : Measurable (fun u : mg1EpochStepSpace ↦ (mg1CycleLen w₁ Λ r u : ℝ) ^ 2) :=
    (continuous_of_discreteTopology.measurable.comp (measurable_mg1CycleLen w₁ Λ r)).pow_const 2
  refine ⟨hmp.integrable_comp_of_integrable hmg.1, ?_⟩
  change ∫ v : mmg1EpochStepSpace,
    (fun u ↦ (mg1CycleLen w₁ Λ r u : ℝ) ^ 2) (Prod.fst v) ∂(mmg1BaseLaw μH) ≤ C
  rw [← integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable, hmp.map_eq]
  exact hmg.2

private lemma sum_ind_integral_le {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH : Integrable id μH) {w₁ Λ p : ℝ} (hΛ : 0 < Λ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hrho : mg1TrafficIntensity Λ μH < 1) {n : ℕ} (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, ∫ v,
      (if ∑ r ∈ Finset.range j, mmg1CycleTagCount w₁ Λ p r v < n then (1 : ℝ) else 0)
      ∂(mmg1BaseLaw μH) ≤ (n : ℝ) / p := by
  let P := mmg1BaseLaw μH
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_mmg1BaseLaw μH
  let I (j : ℕ) (v : mmg1EpochStepSpace) : ℝ :=
    if ∑ r ∈ Finset.range j, mmg1CycleTagCount w₁ Λ p r v < n then 1 else 0
  let ψB (v : mmg1EpochStepSpace) : ℝ := if v.2 0 < p then 1 else 0
  have hψB_meas : Measurable ψB := Measurable.ite
    (measurableSet_lt ((measurable_pi_apply 0).comp measurable_snd) measurable_const)
    measurable_const measurable_const
  have hψB_int_eq : ∫ v, ψB v ∂P = p := by
    have hsnd : P.map Prod.snd = mmg1MarkLaw := by
      dsimp only [P]; rw [mmg1BaseLaw_def, Measure.map_snd_prod, measure_univ, one_smul]
    have hmap : P.map (fun v : mmg1EpochStepSpace ↦ v.2 0) = unitUniformMeasure := by
      change P.map ((fun b : ℕ → ℝ ↦ b 0) ∘ Prod.snd) = unitUniformMeasure
      rw [← Measure.map_map (measurable_pi_apply 0) measurable_snd, hsnd, mmg1MarkLaw_def]
      exact (measurePreserving_eval_infinitePi _ 0).map_eq
    have hmap_int : ∫ v, (fun x : ℝ ↦ if x < p then (1 : ℝ) else 0) (v.2 0) ∂P =
        ∫ x : ℝ, (if x < p then (1 : ℝ) else 0) ∂unitUniformMeasure := by
      rw [← hmap]
      exact (integral_map ((measurable_pi_apply 0).comp measurable_snd).aemeasurable
        (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
        ).symm
    change ∫ v, (fun x : ℝ ↦ if x < p then (1 : ℝ) else 0) (v.2 0) ∂P = p
    rw [hmap_int, show (fun x : ℝ ↦ if x < p then (1 : ℝ) else 0) = (Set.Iio p).indicator 1 from
      funext fun x ↦ by simp [Set.indicator, Set.mem_Iio],
      integral_indicator_one measurableSet_Iio, unitUniformMeasure_real_Iio hp0.le hp1]
  have hI_stop {j : ℕ} (hj : 1 ≤ j) :
      Measurable[(isStoppingTime_taggedRegenTop w₁ Λ (j - 1)).measurableSpace] (I j) :=
    Measurable.ite (measurableSet_sum_mmg1CycleTagCount_lt w₁ Λ p (by omega) n)
      measurable_const measurable_const
  have hI_meas {j : ℕ} (hj : 1 ≤ j) : Measurable (I j) :=
    (hI_stop hj).mono (isStoppingTime_taggedRegenTop w₁ Λ (j - 1)).measurableSpace_le le_rfl
  have hprod_int {j : ℕ} (hj : 1 ≤ j) :
      Integrable (fun v ↦ I j v * ψB (taggedShiftAtRegen w₁ Λ (j - 1) v)) P := by
    have hmp := measurePreserving_taggedShiftAtRegen hsupp hH w₁ hΛ hrho (j - 1)
    refine (integrable_const (1 : ℝ)).mono'
      ((hI_meas hj).mul (hψB_meas.comp hmp.measurable)).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ by
        dsimp only [I, ψB]; rw [Real.norm_eq_abs, abs_mul]; split_ifs <;> norm_num)
  have hterm {j : ℕ} (hj : 1 ≤ j) :
      (∫ v, I j v ∂P) * p = ∫ v, I j v * ψB (taggedShiftAtRegen w₁ Λ (j - 1) v) ∂P := by
    have hmp := measurePreserving_taggedShiftAtRegen hsupp hH w₁ hΛ hrho (j - 1)
    have hind := indepFun_stopped_comp_taggedShiftAtRegen hsupp hH w₁ hΛ hrho (j - 1)
      (hI_stop hj) hψB_meas
    have hB_eq : ∫ v, (ψB ∘ taggedShiftAtRegen w₁ Λ (j - 1)) v ∂P = p := by
      change ∫ v, ψB (taggedShiftAtRegen w₁ Λ (j - 1) v) ∂P = p
      rw [← integral_map hmp.measurable.aemeasurable hψB_meas.aestronglyMeasurable,
        hmp.map_eq, hψB_int_eq]
    rw [← hB_eq]
    exact (hind.integral_mul_eq_mul_integral (hI_meas hj).aestronglyMeasurable
      (hψB_meas.comp hmp.measurable).aestronglyMeasurable).symm
  have hae : (fun v ↦ ∑ j ∈ Finset.Icc 1 M, I j v * ψB (taggedShiftAtRegen w₁ Λ (j - 1) v)) ≤ᵐ[P]
      fun _ ↦ (n : ℝ) :=
    (ae_taggedRegenTop_ne_top hsupp hH w₁ hΛ hrho).mono fun v hfin ↦ sum_ind_mul_B_le hfin M
  have hmul : (∑ j ∈ Finset.Icc 1 M, ∫ v, I j v ∂P) * p ≤ (n : ℝ) :=
    calc (∑ j ∈ Finset.Icc 1 M, ∫ v, I j v ∂P) * p
        = ∑ j ∈ Finset.Icc 1 M, (∫ v, I j v ∂P) * p := Finset.sum_mul _ _ _
      _ = ∑ j ∈ Finset.Icc 1 M, ∫ v, I j v * ψB (taggedShiftAtRegen w₁ Λ (j - 1) v) ∂P :=
          Finset.sum_congr rfl fun j hj ↦ hterm (Finset.mem_Icc.mp hj).1
      _ = ∫ v, ∑ j ∈ Finset.Icc 1 M, I j v * ψB (taggedShiftAtRegen w₁ Λ (j - 1) v) ∂P :=
          (integral_finsetSum _ fun j hj ↦ hprod_int (Finset.mem_Icc.mp hj).1).symm
      _ ≤ ∫ _, (n : ℝ) ∂P := integral_mono_ae
          (integrable_finsetSum _ fun j hj ↦ hprod_int (Finset.mem_Icc.mp hj).1)
          (integrable_const _) hae
      _ = (n : ℝ) := by simp
  exact (le_div_iff₀ hp0).mpr hmul

private lemma integrable_and_integral_sq_le_of_ae_liminf {α : Type*} [MeasurableSpace α]
    {P : Measure α} {f : α → ℝ} (hf : Measurable f) {g : ℕ → α → ℝ}
    (hg : ∀ M, Measurable (g M)) {B : ℝ} (hB : 0 ≤ B)
    (hBd : ∀ M, ∫⁻ x, ENNReal.ofReal (g M x) ∂P ≤ ENNReal.ofReal B)
    (hae : (fun x ↦ ENNReal.ofReal ((f x) ^ 2)) ≤ᵐ[P]
      fun x ↦ Filter.liminf (fun M ↦ ENNReal.ofReal (g M x)) atTop) :
    Integrable (fun x ↦ (f x) ^ 2) P ∧ ∫ x, (f x) ^ 2 ∂P ≤ B := by
  have hlint_le : ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂P ≤ ENNReal.ofReal B :=
    (lintegral_mono_ae hae).trans
      ((lintegral_liminf_le fun M ↦ ENNReal.measurable_ofReal.comp (hg M)).trans
        ((Filter.liminf_le_liminf (Eventually.of_forall hBd)).trans_eq (Filter.liminf_const _)))
  refine ⟨⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hf.pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hB hlint_le

private lemma integral_stopped_ind_mul_shift_le {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH : Integrable id μH) {w₁ Λ p C : ℝ} (hΛ : 0 < Λ)
    (hrho : mg1TrafficIntensity Λ μH < 1) {n m : ℕ} {f ψ : mmg1EpochStepSpace → ℝ}
    (hψ_meas : Measurable ψ) (hψ_int : ∫ v, ψ v ∂(mmg1BaseLaw μH) ≤ C)
    (hae : f =ᵐ[mmg1BaseLaw μH] fun v ↦
      (if ∑ r ∈ Finset.range (m + 1), mmg1CycleTagCount w₁ Λ p r v < n then (1 : ℝ) else 0) *
        (ψ ∘ taggedShiftAtRegen w₁ Λ m) v) :
    ∫ v, f v ∂(mmg1BaseLaw μH) ≤
      (∫ v, (if ∑ r ∈ Finset.range (m + 1), mmg1CycleTagCount w₁ Λ p r v < n
        then (1 : ℝ) else 0) ∂(mmg1BaseLaw μH)) * C := by
  let P := mmg1BaseLaw μH
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_mmg1BaseLaw μH
  let I : mmg1EpochStepSpace → ℝ :=
    fun v ↦ if ∑ r ∈ Finset.range (m + 1), mmg1CycleTagCount w₁ Λ p r v < n then 1 else 0
  have hI_stop : Measurable[(isStoppingTime_taggedRegenTop w₁ Λ m).measurableSpace] I :=
    Measurable.ite (measurableSet_sum_mmg1CycleTagCount_lt w₁ Λ p le_rfl n)
      measurable_const measurable_const
  have hmp := measurePreserving_taggedShiftAtRegen hsupp hH w₁ hΛ hrho m
  have hind := indepFun_stopped_comp_taggedShiftAtRegen hsupp hH w₁ hΛ hrho m hI_stop hψ_meas
  have hψ_shift : ∫ v, (ψ ∘ taggedShiftAtRegen w₁ Λ m) v ∂P ≤ C := by
    change ∫ v, ψ (taggedShiftAtRegen w₁ Λ m v) ∂P ≤ C
    rw [← integral_map hmp.measurable.aemeasurable hψ_meas.aestronglyMeasurable, hmp.map_eq]
    exact hψ_int
  rw [integral_congr_ae hae]
  change ∫ v, (I * (ψ ∘ taggedShiftAtRegen w₁ Λ m)) v ∂P ≤ _
  rw [hind.integral_mul_eq_mul_integral
    (hI_stop.mono (isStoppingTime_taggedRegenTop w₁ Λ m).measurableSpace_le
      le_rfl).aestronglyMeasurable
    (hψ_meas.comp hmp.measurable).aestronglyMeasurable]
  exact mul_le_mul_of_nonneg_left hψ_shift
    (integral_nonneg fun v ↦ by dsimp only [I]; split_ifs <;> positivity)

private lemma measurable_taggedCycleSum_stopped (μH : Measure ℝ) {w₁ Λ p : ℝ} {g : ℝ → ℝ}
    (hg_meas : Measurable g) (n : ℕ) :
    Measurable (fun v : mmg1EpochStepSpace ↦
      ∑ j ∈ Finset.Icc 1 (taggedStopCycle w₁ Λ p n v), mmg1CycleSum μH w₁ Λ p g j v) := by
  let _ : DiscreteMeasurableSpace ℕ := inferInstance
  exact (measurable_from_prod_countable_right
    (f := fun q : ℕ × mmg1EpochStepSpace ↦
      ∑ j ∈ Finset.Icc 1 q.1, mmg1CycleSum μH w₁ Λ p g j q.2)
    fun k ↦ Finset.measurable_sum (Finset.Icc 1 k) fun j _ ↦
      measurable_mmg1CycleSum μH w₁ Λ p hg_meas j).comp
    ((measurable_taggedStopCycle w₁ Λ p n).prodMk measurable_id)

private lemma taggedCycle_stopped_sq_integral_bounds {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {w₁ Λ p C : ℝ} (hw₁ : 0 ≤ w₁)
    (hΛ : 0 < Λ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hrho : mg1TrafficIntensity Λ μH < 1)
    (hN0 : Integrable (fun v : mmg1EpochStepSpace ↦ (mg1CycleLen 0 Λ 0 v.1 : ℝ) ^ 2)
        (mmg1BaseLaw μH) ∧
      ∫ v : mmg1EpochStepSpace, (mg1CycleLen 0 Λ 0 v.1 : ℝ) ^ 2 ∂(mmg1BaseLaw μH) ≤ C)
    (hN : ∀ r : ℕ, Integrable (fun v : mmg1EpochStepSpace ↦ (mg1CycleLen w₁ Λ r v.1 : ℝ) ^ 2)
        (mmg1BaseLaw μH) ∧
      ∫ v : mmg1EpochStepSpace, (mg1CycleLen w₁ Λ r v.1 : ℝ) ^ 2 ∂(mmg1BaseLaw μH) ≤ C)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_mem : ∀ d ≥ 0, g d ∈ Set.Icc 0 1)
    {n : ℕ} (hn : 1 ≤ n) :
    let U0 := fun v : mmg1EpochStepSpace ↦ mmg1CycleSum μH w₁ Λ p g 0 v
    let M_lim := fun v : mmg1EpochStepSpace ↦
      ∑ j ∈ Finset.Icc 1 (taggedStopCycle w₁ Λ p n v), mmg1CycleSum μH w₁ Λ p g j v
    let S_emp := fun v : mmg1EpochStepSpace ↦
      ∑ i ∈ Finset.range n,
        (g (mmg1TaggedSojournFromWait w₁ Λ p v i) - mg1StationarySojournMean μH Λ g)
    let R := fun v : mmg1EpochStepSpace ↦ U0 v + M_lim v - S_emp v
    (Integrable (fun v ↦ (M_lim v) ^ 2) (mmg1BaseLaw μH) ∧
      ∫ v, (M_lim v) ^ 2 ∂(mmg1BaseLaw μH) ≤ C * ((n : ℝ) / p)) ∧
    (Integrable (fun v ↦ (R v) ^ 2) (mmg1BaseLaw μH) ∧
      ∫ v, (R v) ^ 2 ∂(mmg1BaseLaw μH) ≤ C * (1 + (n : ℝ) / p)) := by
  intro U0 M_lim S_emp R
  let P := mmg1BaseLaw μH
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_mmg1BaseLaw μH
  have hH : Integrable id μH := hH2.integrable one_le_two
  have hmean := (mg1StationarySojournMean_mem_Icc hsupp hΛ hg_meas hg_mem).2
  let C_tag (r : ℕ) (v : mmg1EpochStepSpace) : ℕ := mmg1CycleTagCount w₁ Λ p r v
  let I (j : ℕ) (v : mmg1EpochStepSpace) : ℝ :=
    if ∑ r ∈ Finset.range j, C_tag r v < n then 1 else 0
  have hC_nn : 0 ≤ C := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hN 0).2
  have hM_part : Integrable (fun v ↦ (M_lim v) ^ 2) P ∧
      ∫ v, (M_lim v) ^ 2 ∂P ≤ C * ((n : ℝ) / p) := by
    let U (j : ℕ) (v : mmg1EpochStepSpace) : ℝ := mmg1CycleSum μH w₁ Λ p g j v
    let X (j : ℕ) (v : mmg1EpochStepSpace) : ℝ :=
      if ∑ r ∈ Finset.range j, C_tag r v < n then U j v else 0
    have hU_meas (j : ℕ) : Measurable (U j) := measurable_mmg1CycleSum μH w₁ Λ p hg_meas j
    have hX_meas (j : ℕ) : Measurable (X j) := Measurable.ite
      ((measurable_finset_sum_nat inferInstance (Finset.range j) fun r _ ↦
        measurable_mmg1CycleTagCount w₁ Λ p r) measurableSet_Iio) (hU_meas j) measurable_const
    have hU_sq_int (j : ℕ) : Integrable (fun v ↦ (U j v) ^ 2) P :=
      (hN j).1.mono' ((hU_meas j).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (U j v)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_mmg1CycleSum_le_len hsupp hw₁ hΛ p hg_meas hg_mem j v) 2)
    have hX_sq_int (j : ℕ) : Integrable (fun v ↦ (X j v) ^ 2) P :=
      (hU_sq_int j).mono' ((hX_meas j).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun v ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [X]; split_ifs
          · exact le_rfl
          · simp [sq_nonneg])
    have hX_sq_le {j : ℕ} (hj : 1 ≤ j) : ∫ v, (X j v) ^ 2 ∂P ≤ (∫ v, I j v ∂P) * C := by
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
      let ψU2 (v : mmg1EpochStepSpace) : ℝ := (mmg1CycleSum μH 0 Λ p g 0 v) ^ 2
      have hψU2_meas : Measurable ψU2 := (measurable_mmg1CycleSum μH 0 Λ p hg_meas 0).pow_const 2
      have hψU2_le (v : mmg1EpochStepSpace) : ψU2 v ≤ (mg1CycleLen 0 Λ 0 v.1 : ℝ) ^ 2 := by
        dsimp only [ψU2]; rw [← sq_abs (mmg1CycleSum μH 0 Λ p g 0 v)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_mmg1CycleSum_le_len hsupp le_rfl hΛ p hg_meas hg_mem 0 v) 2
      have hψU2_int : ∫ v, ψU2 v ∂P ≤ C :=
        (integral_mono (hN0.1.mono' hψU2_meas.aestronglyMeasurable
          (Eventually.of_forall fun v ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hψU2_le v))
          hN0.1 hψU2_le).trans hN0.2
      refine integral_stopped_ind_mul_shift_le hsupp hH hΛ hrho hψU2_meas hψU2_int ?_
      filter_upwards [ae_taggedRegenTop_ne_top hsupp hH w₁ hΛ hrho] with v hfin
      dsimp only [X, ψU2, U, C_tag, Function.comp_apply]; split_ifs
      · rw [(mmg1Cycle_succ_eq_taggedShiftAtRegen μH p g m hfin).2, one_mul]
      · simp
    have hX_memLp (j : ℕ) : MemLp (X j) 2 P :=
      (memLp_two_iff_integrable_sq (hX_meas j).aestronglyMeasurable).mpr (hX_sq_int j)
    have hcross {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) : ∫ v, X j v * X k v ∂P = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      let ind : mmg1EpochStepSpace → ℝ :=
        fun v ↦ if ∑ r ∈ Finset.range (m + 1), C_tag r v < n then 1 else 0
      have hY_stop : Measurable[(isStoppingTime_taggedRegenTop w₁ Λ m).measurableSpace]
          (fun v ↦ X j v * ind v) :=
        (Measurable.ite (measurableSet_sum_mmg1CycleTagCount_lt w₁ Λ p (by omega) n)
          (measurable_mmg1CycleSum_stopped μH w₁ Λ p hg_meas (by omega)) measurable_const).mul
          (Measurable.ite (measurableSet_sum_mmg1CycleTagCount_lt w₁ Λ p le_rfl n)
            measurable_const measurable_const)
      let ψ : mmg1EpochStepSpace → ℝ := mmg1CycleSum μH 0 Λ p g 0
      have hψ_meas : Measurable ψ := measurable_mmg1CycleSum μH 0 Λ p hg_meas 0
      have hindep := indepFun_stopped_comp_taggedShiftAtRegen hsupp hH w₁ hΛ hrho m hY_stop hψ_meas
      have hae_eq : (fun v ↦ X j v * X (m + 1) v) =ᵐ[P]
          fun v ↦ (X j v * ind v) * (ψ ∘ taggedShiftAtRegen w₁ Λ m) v := by
        filter_upwards [ae_taggedRegenTop_ne_top hsupp hH w₁ hΛ hrho] with v hfin
        dsimp only [ind, X, ψ, U, Function.comp_apply]
        by_cases hlt2 : ∑ r ∈ Finset.range (m + 1), C_tag r v < n
        · simp only [hlt2, ↓reduceIte]
          rw [(mmg1Cycle_succ_eq_taggedShiftAtRegen μH p g m hfin).2, mul_one]
        · simp only [hlt2, ↓reduceIte, mul_zero, zero_mul]
      have hmp := measurePreserving_taggedShiftAtRegen hsupp hH w₁ hΛ hrho m
      have hψ_int : ∫ v, (ψ ∘ taggedShiftAtRegen w₁ Λ m) v ∂P = 0 := by
        change ∫ v, ψ (taggedShiftAtRegen w₁ Λ m v) ∂P = 0
        rw [← integral_map hmp.measurable.aemeasurable hψ_meas.aestronglyMeasurable, hmp.map_eq]
        exact integral_mmg1CycleSum_zero_eq_zero hsupp hH2 hΛ hrho p hg_meas hg_mem
      rw [integral_congr_ae hae_eq,
        show (fun v ↦ (X j v * ind v) * (ψ ∘ taggedShiftAtRegen w₁ Λ m) v) =
          (fun v ↦ X j v * ind v) * (ψ ∘ taggedShiftAtRegen w₁ Λ m) from rfl,
        hindep.integral_mul_eq_mul_integral
          (hY_stop.mono (isStoppingTime_taggedRegenTop w₁ Λ m).measurableSpace_le le_rfl
            ).aestronglyMeasurable (hψ_meas.comp hmp.measurable).aestronglyMeasurable,
        hψ_int, mul_zero]
    have hprod_int (j k : ℕ) : Integrable (fun v ↦ X j v * X k v) P :=
      (hX_memLp j).integrable_mul (hX_memLp k)
    have hfinite_bound (M : ℕ) :
        ∫⁻ v, ENNReal.ofReal ((∑ j ∈ Finset.Icc 1 M, X j v) ^ 2) ∂P ≤
          ENNReal.ofReal (C * ((n : ℝ) / p)) := by
      have hsq_eq : (fun v ↦ (∑ j ∈ Finset.Icc 1 M, X j v) ^ 2) =
          fun v ↦ ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M, X j v * X k v := by
        ext v; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      have hint_M : Integrable (fun v ↦ (∑ j ∈ Finset.Icc 1 M, X j v) ^ 2) P := by
        rw [hsq_eq]
        exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hprod_int j k
      have hint_le : ∫ v, (∑ j ∈ Finset.Icc 1 M, X j v) ^ 2 ∂P ≤ C * ((n : ℝ) / p) := by
        rw [hsq_eq, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hprod_int j k]
        have hsum_eq : ∑ j ∈ Finset.Icc 1 M, ∫ v, ∑ k ∈ Finset.Icc 1 M, X j v * X k v ∂P =
            ∑ j ∈ Finset.Icc 1 M, ∫ v, (X j v) ^ 2 ∂P := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [integral_finsetSum _ fun k _ ↦ hprod_int j k]
          simpa only [sq] using Finset.sum_eq_single j (fun k hk hne ↦ by
            rcases lt_or_gt_of_ne hne with hkj | hjk
            · simp_rw [mul_comm (X j _) (X k _)]; exact hcross (Finset.mem_Icc.mp hk).1 hkj
            · exact hcross (Finset.mem_Icc.mp hj).1 hjk) (fun hj' ↦ absurd hj hj')
        rw [hsum_eq]
        calc ∑ j ∈ Finset.Icc 1 M, ∫ v, (X j v) ^ 2 ∂P
            ≤ ∑ j ∈ Finset.Icc 1 M, (∫ v, I j v ∂P) * C :=
              Finset.sum_le_sum fun j hj ↦ hX_sq_le (Finset.mem_Icc.mp hj).1
          _ = C * ∑ j ∈ Finset.Icc 1 M, ∫ v, I j v ∂P := by rw [← Finset.sum_mul, mul_comm]
          _ ≤ C * ((n : ℝ) / p) :=
              mul_le_mul_of_nonneg_left (sum_ind_integral_le hsupp hH hΛ hp0 hp1 hrho M) hC_nn
      rw [← ofReal_integral_eq_lintegral_ofReal hint_M (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hint_le
    have hae_le : (fun v ↦ ENNReal.ofReal ((M_lim v) ^ 2)) ≤ᵐ[P] fun v ↦
        Filter.liminf (fun M ↦ ENNReal.ofReal ((∑ j ∈ Finset.Icc 1 M, X j v) ^ 2)) atTop := by
      filter_upwards [ae_taggedRegenTop_ne_top hsupp hH w₁ hΛ hrho,
        ae_infinite_tagged_marks (μH := μH) hp0] with v hfin hinf
      have hdecomp := (taggedCycle_decomp_ae μH hg_mem hw₁ hmean hn hfin hinf).1
      exact (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨taggedStopCycle w₁ Λ p n v,
        fun M hM ↦ by rw [hdecomp M hM]⟩)).liminf_eq.symm.le
    exact integrable_and_integral_sq_le_of_ae_liminf
      (measurable_taggedCycleSum_stopped μH hg_meas n)
      (fun M ↦ (Finset.measurable_sum _ fun j _ ↦ hX_meas j).pow_const 2) (by positivity)
      hfinite_bound hae_le
  refine ⟨hM_part, ?_⟩
  let N (r : ℕ) (v : mmg1EpochStepSpace) : ℕ := mg1CycleLen w₁ Λ r v.1
  let Y (j : ℕ) (v : mmg1EpochStepSpace) : ℝ :=
    if ∑ r ∈ Finset.range j, C_tag r v < n then (N j v : ℝ) ^ 2 else 0
  have hN_meas (r : ℕ) : Measurable (fun v ↦ (N r v : ℝ) ^ 2) :=
    (continuous_of_discreteTopology.measurable.comp
      ((measurable_mg1CycleLen w₁ Λ r).comp measurable_fst)).pow_const 2
  have hY_meas (j : ℕ) : Measurable (Y j) := Measurable.ite
    ((measurable_finset_sum_nat inferInstance (Finset.range j) fun r _ ↦
      measurable_mmg1CycleTagCount w₁ Λ p r) measurableSet_Iio) (hN_meas j) measurable_const
  have hY_int (j : ℕ) : Integrable (Y j) P :=
    (hN j).1.mono' (hY_meas j).aestronglyMeasurable (Eventually.of_forall fun v ↦ by
      dsimp only [Y]; split_ifs
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
      · rw [norm_zero]; exact sq_nonneg _)
  have hY_le {j : ℕ} (hj : 1 ≤ j) : ∫ v, Y j v ∂P ≤ (∫ v, I j v ∂P) * C := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
    let ψN (v : mmg1EpochStepSpace) : ℝ := (mg1CycleLen 0 Λ 0 v.1 : ℝ) ^ 2
    have hψN_meas : Measurable ψN := (continuous_of_discreteTopology.measurable.comp
      ((measurable_mg1CycleLen 0 Λ 0).comp measurable_fst)).pow_const 2
    refine integral_stopped_ind_mul_shift_le hsupp hH hΛ hrho hψN_meas hN0.2 ?_
    filter_upwards [ae_taggedRegenTop_ne_top hsupp hH w₁ hΛ hrho] with v hfin
    have hfin1 : ∀ r : ℕ, mg1RegenTop w₁ Λ r v.1 ≠ ⊤ := fun r ↦
      (taggedRegenTop_apply w₁ Λ r v) ▸ hfin r
    dsimp only [Y, ψN, N, C_tag, Function.comp_apply]; split_ifs
    · rw [taggedShiftAtRegen_apply, (mg1Cycle_succ_eq_shiftAtRegen μH (fun x ↦ x) m hfin1).1,
        one_mul]
    · simp
  have hfinite_bound (M : ℕ) :
      ∫⁻ v, ENNReal.ofReal ((N 0 v : ℝ) ^ 2 + ∑ j ∈ Finset.Icc 1 M, Y j v) ∂P ≤
        ENNReal.ofReal (C * (1 + (n : ℝ) / p)) := by
    have hint_M : Integrable (fun v ↦ (N 0 v : ℝ) ^ 2 + ∑ j ∈ Finset.Icc 1 M, Y j v) P :=
      (hN 0).1.add (integrable_finsetSum _ fun j _ ↦ hY_int j)
    have hint_le : ∫ v, ((N 0 v : ℝ) ^ 2 + ∑ j ∈ Finset.Icc 1 M, Y j v) ∂P ≤
        C * (1 + (n : ℝ) / p) := by
      rw [integral_add (hN 0).1 (integrable_finsetSum _ fun j _ ↦ hY_int j),
        integral_finsetSum _ fun j _ ↦ hY_int j]
      calc ∫ v, (N 0 v : ℝ) ^ 2 ∂P + ∑ j ∈ Finset.Icc 1 M, ∫ v, Y j v ∂P
          ≤ C + ∑ j ∈ Finset.Icc 1 M, (∫ v, I j v ∂P) * C :=
            add_le_add (hN 0).2 (Finset.sum_le_sum fun j hj ↦ hY_le (Finset.mem_Icc.mp hj).1)
        _ = C + C * ∑ j ∈ Finset.Icc 1 M, ∫ v, I j v ∂P := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ C + C * ((n : ℝ) / p) := by
            gcongr; exact sum_ind_integral_le hsupp hH hΛ hp0 hp1 hrho M
        _ = C * (1 + (n : ℝ) / p) := by ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_M (Eventually.of_forall fun v ↦ add_nonneg
      (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦ by dsimp only [Y]; split_ifs <;> positivity))]
    exact ENNReal.ofReal_le_ofReal hint_le
  have hS_meas : Measurable S_emp := Finset.measurable_sum _ fun i _ ↦
    (hg_meas.comp (measurable_mmg1TaggedSojournFromWait w₁ Λ p i)).sub measurable_const
  have hae_le : (fun v ↦ ENNReal.ofReal ((R v) ^ 2)) ≤ᵐ[P] fun v ↦
      Filter.liminf (fun M ↦ ENNReal.ofReal ((N 0 v : ℝ) ^ 2 + ∑ j ∈ Finset.Icc 1 M, Y j v))
        atTop := by
    filter_upwards [ae_taggedRegenTop_ne_top hsupp hH w₁ hΛ hrho,
      ae_infinite_tagged_marks (μH := μH) hp0] with v hfin hinf
    obtain ⟨_, hR_sq, hNt_le⟩ := taggedCycle_decomp_ae μH hg_mem hw₁ hmean hn hfin hinf
    exact Filter.le_liminf_of_le (by isBoundedDefault) (eventually_atTop.mpr
      ⟨taggedStopCycle w₁ Λ p n v, fun M hM ↦ ENNReal.ofReal_le_ofReal (hR_sq.trans (hNt_le M hM))⟩)
  exact integrable_and_integral_sq_le_of_ae_liminf
    (((measurable_mmg1CycleSum μH w₁ Λ p hg_meas 0).add
      (measurable_taggedCycleSum_stopped μH hg_meas n)).sub hS_meas)
    (fun M ↦ (hN_meas 0).add (Finset.measurable_sum _ fun j _ ↦ hY_meas j)) (by positivity)
    hfinite_bound hae_le

private lemma taggedCenteredEmpiricalFromWait_sq_integral_le {μH : Measure ℝ}
    [IsProbabilityMeasure μH] (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH)
    {w₁ Λ p C : ℝ} (hw₁ : 0 ≤ w₁) (hΛ : 0 < Λ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrho : mg1TrafficIntensity Λ μH < 1)
    (hbound : ∀ w₀ ∈ ({w₁, (0 : ℝ)} : Set ℝ),
      let _ : IsProbabilityMeasure (mg1IncrementLaw Λ μH) := isProbabilityMeasure_mg1IncrementLaw hΛ
      Integrable (fun y : ℕ → ℝ ↦ (lindleyCycleLen (fun n y ↦ y n) 0 y : ℝ) ^ 2)
        (markovChainLaw (Measure.dirac w₀) (lindleyKernel (mg1IncrementLaw Λ μH))) ∧
      ∫ y, (lindleyCycleLen (fun n (y : ℕ → ℝ) ↦ y n) 0 y : ℝ) ^ 2
        ∂markovChainLaw (Measure.dirac w₀) (lindleyKernel (mg1IncrementLaw Λ μH)) ≤ C)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_mem : ∀ d ≥ 0, g d ∈ Set.Icc 0 1)
    {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun v ↦ (mmg1TaggedCenteredEmpiricalFromWait μH w₁ Λ p g n v) ^ 2)
        (mmg1BaseLaw μH) ∧
      ∫ v, (mmg1TaggedCenteredEmpiricalFromWait μH w₁ Λ p g n v) ^ 2 ∂(mmg1BaseLaw μH) ≤
        6 * C * (1 + 1 / p) / (n : ℝ) := by
  let P := mmg1BaseLaw μH
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_mmg1BaseLaw μH
  have hH : Integrable id μH := hH2.integrable one_le_two
  have hN0 := integrable_and_integral_mmg1CycleLen_sq_le (w₁ := 0) hsupp hH hΛ hrho
    (fun w₀ hw₀ ↦ hbound w₀ (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw₀ ⊢
      rcases hw₀ with rfl | rfl <;> simp)) 0
  have hN (r : ℕ) := integrable_and_integral_mmg1CycleLen_sq_le hsupp hH hΛ hrho hbound r
  let U0 (v : mmg1EpochStepSpace) : ℝ := mmg1CycleSum μH w₁ Λ p g 0 v
  let M_lim (v : mmg1EpochStepSpace) : ℝ :=
    ∑ j ∈ Finset.Icc 1 (taggedStopCycle w₁ Λ p n v), mmg1CycleSum μH w₁ Λ p g j v
  let S_emp (v : mmg1EpochStepSpace) : ℝ :=
    ∑ i ∈ Finset.range n,
      (g (mmg1TaggedSojournFromWait w₁ Λ p v i) - mg1StationarySojournMean μH Λ g)
  let R (v : mmg1EpochStepSpace) : ℝ := U0 v + M_lim v - S_emp v
  have hU0_sq_int : Integrable (fun v ↦ (U0 v) ^ 2) P ∧ ∫ v, (U0 v) ^ 2 ∂P ≤ C := by
    have hle (v : mmg1EpochStepSpace) : (U0 v) ^ 2 ≤ (mg1CycleLen w₁ Λ 0 v.1 : ℝ) ^ 2 := by
      rw [← sq_abs (U0 v)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_mmg1CycleSum_le_len hsupp hw₁ hΛ p hg_meas hg_mem 0 v) 2
    have hint : Integrable (fun v ↦ (U0 v) ^ 2) P := (hN 0).1.mono'
      ((measurable_mmg1CycleSum μH w₁ Λ p hg_meas 0).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle v)
    exact ⟨hint, (integral_mono hint (hN 0).1 hle).trans (hN 0).2⟩
  obtain ⟨⟨hM_int, hM_le⟩, ⟨hR_int, hR_le⟩⟩ :=
    taggedCycle_stopped_sq_integral_bounds hsupp hH2 hw₁ hΛ hp0 hp1 hrho hN0 hN hg_meas hg_mem hn
  have hS_meas : Measurable S_emp := Finset.measurable_sum _ fun i _ ↦
    (hg_meas.comp (measurable_mmg1TaggedSojournFromWait w₁ Λ p i)).sub measurable_const
  have hS_pw (v : mmg1EpochStepSpace) :
      (S_emp v) ^ 2 ≤ 3 * (U0 v) ^ 2 + 3 * (M_lim v) ^ 2 + 3 * (R v) ^ 2 := by
    have heq : S_emp v = U0 v + M_lim v - R v := by dsimp [R]; ring
    rw [heq]; nlinarith [sq_nonneg (U0 v - M_lim v), sq_nonneg (U0 v + R v),
      sq_nonneg (M_lim v + R v)]
  have h3U : Integrable (fun v ↦ 3 * (U0 v) ^ 2) P := hU0_sq_int.1.const_mul 3
  have h3M : Integrable (fun v ↦ 3 * (M_lim v) ^ 2) P := hM_int.const_mul 3
  have h3R : Integrable (fun v ↦ 3 * (R v) ^ 2) P := hR_int.const_mul 3
  have hS_sq_int : Integrable (fun v ↦ (S_emp v) ^ 2) P :=
    ((h3U.add h3M).add h3R).mono' (hS_meas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hS_pw v)
  have hC_nn : 0 ≤ C := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hN 0).2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hS_sq_le : ∫ v, (S_emp v) ^ 2 ∂P ≤ 6 * C * (1 + 1 / p) * (n : ℝ) := by
    calc ∫ v, (S_emp v) ^ 2 ∂P
        ≤ ∫ v, (3 * (U0 v) ^ 2 + 3 * (M_lim v) ^ 2 + 3 * (R v) ^ 2) ∂P :=
          integral_mono hS_sq_int ((h3U.add h3M).add h3R) hS_pw
      _ = 3 * ∫ v, (U0 v) ^ 2 ∂P + 3 * ∫ v, (M_lim v) ^ 2 ∂P + 3 * ∫ v, (R v) ^ 2 ∂P := by
          rw [integral_add (f := fun v ↦ 3 * (U0 v) ^ 2 + 3 * (M_lim v) ^ 2)
              (g := fun v ↦ 3 * (R v) ^ 2) (h3U.add h3M) h3R,
            integral_add (f := fun v ↦ 3 * (U0 v) ^ 2) (g := fun v ↦ 3 * (M_lim v) ^ 2) h3U h3M,
            integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ 3 * C + 3 * (C * ((n : ℝ) / p)) + 3 * (C * (1 + (n : ℝ) / p)) := by
          gcongr; exact hU0_sq_int.2
      _ ≤ 6 * C * (1 + 1 / p) * (n : ℝ) := by
          rw [show 6 * C * (1 + 1 / p) * (n : ℝ) = 6 * C * (n : ℝ) + 6 * C * ((n : ℝ) / p) from by
            ring]
          nlinarith
  rw [show (fun v ↦ (mmg1TaggedCenteredEmpiricalFromWait μH w₁ Λ p g n v) ^ 2) =
      fun v ↦ ((n : ℝ) ^ 2)⁻¹ * (S_emp v) ^ 2 from funext fun v ↦ by
    simp only [mmg1TaggedCenteredEmpiricalFromWait_apply, S_emp, one_div, mul_pow, inv_pow]]
  refine ⟨hS_sq_int.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hS_sq_le (inv_nonneg.mpr (sq_nonneg _))).trans_eq
    (by field_simp)

/-- **Uniform pointwise mixing bound**: under $\mathbb{E}[H^2] < \infty$ and subcritical total
arrival rate $(\lambda_{\max} + \lambda_{\mathrm{bg}})\mathbb{E}[H] < 1$, there exists a constant
$K_1 > 0$ (depending only on $\mu_H$, $\lambda_{\min}$, $\lambda_{\max}$, $\lambda_{\mathrm{bg}}$,
and $w$, and independent of $g$ and $n$) such that for every
$\lambda \in \mathcal{L} = [\lambda_{\min}, \lambda_{\max}]$, every initial delay
$d_0 \in [0, w]$, every measurable $g : \mathbb{R} \to \mathbb{R}$ mapping $[0, \infty)$ into
$[0, 1]$, and every $n \ge 1$, the squared centered empirical average along the
Bernoulli($p$)-thinned tagged stream is integrable under `mmg1BaseLaw μH` and has mean at most
$K_1 / n$. -/
theorem lem_D_mixing_part1_uniform {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH)
    {lamMin lamMax lamBg w : ℝ} (hlamMin : 0 < lamMin) (hlamLe : lamMin ≤ lamMax)
    (hlamBg : 0 ≤ lamBg) (hrho : mg1TrafficIntensity (lamMax + lamBg) μH < 1) (hw : 0 ≤ w) :
    ∃ K₁ > 0, ∀ lam ∈ allowableInterval lamMin lamMax, ∀ d₀ ∈ Set.Icc 0 w,
      ∀ g : ℝ → ℝ, Measurable g → (∀ d ≥ 0, g d ∈ Set.Icc 0 1) →
      ∀ n ≥ 1,
        Integrable (fun v ↦ (mmg1TaggedCenteredEmpiricalFromDelay μH d₀ lam lamBg g n v) ^ 2)
          (mmg1BaseLaw μH) ∧
        ∫ v, (mmg1TaggedCenteredEmpiricalFromDelay μH d₀ lam lamBg g n v) ^ 2
          ∂(mmg1BaseLaw μH) ≤ K₁ / (n : ℝ) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  obtain ⟨C, hC_pos, hC⟩ := exists_mg1_lindleyCycleLen_sq_uniform_bound hsupp hH2
    (by linarith : 0 < lamMin + lamBg) (by linarith : lamMin + lamBg ≤ lamMax + lamBg) hrho hw
  have hlamMax_pos : 0 < lamMax + lamBg := by linarith
  let K₁ : ℝ := 6 * C * (1 + (lamMax + lamBg) / lamMin)
  have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; positivity
  refine ⟨K₁, hK₁_pos, fun lam hlam d₀ hd₀ g hg_meas hg_mem n hn ↦ ?_⟩
  have hlam' := mem_allowableInterval_iff.mp hlam
  have hlam_pos : 0 < lam := hlamMin.trans_le hlam'.1
  have htot_mem : lam + lamBg ∈ Set.Icc (lamMin + lamBg) (lamMax + lamBg) :=
    ⟨by linarith [hlam'.1], by linarith [hlam'.2]⟩
  have htot_pos : 0 < lam + lamBg := by linarith [hlam'.1]
  have htot_rho : mg1TrafficIntensity (lam + lamBg) μH < 1 :=
    (mg1TrafficIntensity_mono_of_Iio_zero hsupp htot_mem.2).trans_lt hrho
  let p := mmg1TagProb lam lamBg
  have hp0 : 0 < p := mmg1TagProb_pos hlam_pos hlamBg
  have hp1 : p ≤ 1 := mmg1TagProb_le_one hlam_pos hlamBg
  have hp_inv : 1 / p ≤ (lamMax + lamBg) / lamMin := by
    dsimp only [p]; rw [mmg1TagProb_apply, one_div_div]
    exact div_le_div₀ (by linarith) (by linarith [hlam'.2]) hlamMin hlam'.1
  have hK₁_ge : 6 * C * (1 + 1 / p) / (n : ℝ) ≤ K₁ / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [K₁]; gcongr
  let P := mmg1BaseLaw μH
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_mmg1BaseLaw μH
  let ν₀ : Measure (ℝ × ℝ) := μH.prod (expMeasure 1)
  have _ : IsProbabilityMeasure ν₀ := inferInstance
  let S : mmg1EpochStepSpace → mmg1EpochStepSpace := fun v ↦ (shift (ℝ × ℝ) v.1, shift ℝ v.2)
  have hmp_S : MeasurePreserving S P P := measurePreserving_shift_mmg1BaseLaw μH
  have hcoord0_meas : Measurable (fun v : mmg1EpochStepSpace ↦ v.1 0) :=
    (measurable_pi_apply 0).comp measurable_fst
  have hprod_map : P.map (fun v : mmg1EpochStepSpace ↦ (v.1 0, S v)) = ν₀.prod P := by
    have hmap_0 : P.map (fun v : mmg1EpochStepSpace ↦ v.1 0) = ν₀ := by
      change P.map ((fun u : mg1EpochStepSpace ↦ u 0) ∘ Prod.fst) = ν₀
      rw [← Measure.map_map (measurable_pi_apply 0) measurable_fst,
        (measurePreserving_fst_mmg1BaseLaw μH).map_eq, mg1BaseLaw_def]
      exact (measurePreserving_eval_infinitePi _ 0).map_eq
    rw [(indepFun_iff_map_prod_eq_prod_map_map hcoord0_meas.aemeasurable
      hmp_S.measurable.aemeasurable).mp
      ((indepFun_coord0_shift_mmg1BaseLaw μH).comp measurable_fst measurable_id),
      hmap_0, hmp_S.map_eq]
  let φ (q : (ℝ × ℝ) × mmg1EpochStepSpace) : ℝ :=
    (mmg1TaggedCenteredEmpiricalFromWait μH (max 0 (d₀ - q.1.2 / (lam + lamBg)))
      (lam + lamBg) p g n q.2) ^ 2
  have hφ_meas : Measurable φ := by
    have hsum_meas : Measurable (fun q : (ℝ × ℝ) × mmg1EpochStepSpace ↦
        ∑ m ∈ Finset.range n,
          (g (mmg1TaggedSojournFromWait (max 0 (d₀ - q.1.2 / (lam + lamBg)))
            (lam + lamBg) p q.2 m) - mg1StationarySojournMean μH (lam + lamBg) g)) :=
      Finset.measurable_sum _ fun m _ ↦
        (hg_meas.comp ((measurable_mmg1TaggedSojournFromWait_tuple m).comp
          ((measurable_const.max (measurable_const.sub (measurable_fst.snd.div_const _))).prodMk
            (measurable_const.prodMk (measurable_const.prodMk measurable_snd))))).sub
          measurable_const
    simpa only [φ, mmg1TaggedCenteredEmpiricalFromWait_apply] using
      (hsum_meas.const_mul (1 / (n : ℝ))).pow_const 2
  have heq_comp : (fun v ↦ (mmg1TaggedCenteredEmpiricalFromDelay μH d₀ lam lamBg g n v) ^ 2) =
      fun v ↦ φ (v.1 0, S v) := by
    ext v; rw [mmg1TaggedCenteredEmpiricalFromDelay_eq_fromWait,
      show (fun j ↦ v.1 (j + 1), fun j ↦ v.2 (j + 1)) = S v from Prod.ext
        (funext fun j ↦ (shift_apply v.1 j).symm) (funext fun j ↦ (shift_apply v.2 j).symm)]
  have hpos_ae : ∀ᵐ q ∂ν₀, 0 < q.2 := by
    rw [ae_iff, show {q : ℝ × ℝ | ¬ (0 : ℝ) < q.2} = Prod.snd ⁻¹' (Set.Ioi (0 : ℝ))ᶜ by rfl,
      ← Measure.map_apply measurable_snd measurableSet_Ioi.compl, show ν₀.map Prod.snd =
        expMeasure 1 by simp [ν₀]]
    exact ae_iff.mp (ae_pos_expMeasure 1)
  have hinner_le : ∀ᵐ q ∂ν₀,
      ∫⁻ v, ENNReal.ofReal (φ (q, v)) ∂P ≤ ENNReal.ofReal (K₁ / (n : ℝ)) := by
    filter_upwards [hpos_ae] with q hq
    let w₁ := max 0 (d₀ - q.2 / (lam + lamBg))
    have hw₁_mem : w₁ ∈ Set.Icc 0 w :=
      ⟨le_max_left 0 _, max_le hw (by linarith [hd₀.2, div_nonneg hq.le htot_pos.le])⟩
    have hcw := hC (lam + lamBg) htot_mem; dsimp only at hcw
    obtain ⟨hint_w, hle_w⟩ := taggedCenteredEmpiricalFromWait_sq_integral_le hsupp hH2
      hw₁_mem.1 htot_pos hp0 hp1 htot_rho (fun w₀ hw₀ ↦ by
        rcases hw₀ with rfl | rfl <;> [exact hcw w₁ hw₁_mem; exact hcw 0 ⟨le_rfl, hw⟩])
      hg_meas hg_mem hn
    rw [← ofReal_integral_eq_lintegral_ofReal hint_w (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hle_w.trans hK₁_ge)
  have hlint_le : ∫⁻ v, ENNReal.ofReal (φ (v.1 0, S v)) ∂P ≤ ENNReal.ofReal (K₁ / (n : ℝ)) := by
    rw [← lintegral_map (f := fun q ↦ ENNReal.ofReal (φ q))
        (ENNReal.measurable_ofReal.comp hφ_meas) (hcoord0_meas.prodMk hmp_S.measurable),
      hprod_map, lintegral_prod (fun q ↦ ENNReal.ofReal (φ q))
        (ENNReal.measurable_ofReal.comp hφ_meas).aemeasurable]
    exact (lintegral_mono_ae hinner_le).trans_eq (by simp)
  have hcomp_m : AEStronglyMeasurable (fun v ↦ φ (v.1 0, S v)) P :=
    (hφ_meas.comp (hcoord0_meas.prodMk hmp_S.measurable)).aestronglyMeasurable
  refine ⟨heq_comp ▸ ⟨hcomp_m,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr
      (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [heq_comp, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hcomp_m]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint_le

/-- **Pointwise empirical sojourn-time mixing bound**: for any measurable function
$f : \mathbb{R} \times \mathcal{L} \to [0, 1]$, under $\mathbb{E}[H^2] < \infty$ and
$(\lambda_{\max} + \lambda_{\mathrm{bg}})\mathbb{E}[H] < 1$, there exists $K_1 > 0$ such that
for all $\lambda \in \mathcal{L}$, $d_0 \in [0, w]$, and $n \ge 1$, the squared centered empirical
average along the tagged stream has mean at most $K_1 / n$. -/
theorem lem_D_mixing_part1 {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH)
    {lamMin lamMax lamBg w : ℝ} (hlamMin : 0 < lamMin) (hlamLe : lamMin ≤ lamMax)
    (hlamBg : 0 ≤ lamBg) (hrho : mg1TrafficIntensity (lamMax + lamBg) μH < 1) (hw : 0 ≤ w)
    (f : ℝ → ℝ → ℝ) (hf_meas : ∀ lam ∈ allowableInterval lamMin lamMax, Measurable fun d ↦ f d lam)
    (hf_mem : ∀ lam ∈ allowableInterval lamMin lamMax, ∀ d ≥ 0, f d lam ∈ Set.Icc 0 1) :
    ∃ K₁ > 0, ∀ lam ∈ allowableInterval lamMin lamMax, ∀ d₀ ∈ Set.Icc 0 w, ∀ n ≥ 1,
      Integrable (fun v ↦
        (mmg1TaggedCenteredEmpiricalFromDelay μH d₀ lam lamBg (fun d ↦ f d lam) n v) ^ 2)
        (mmg1BaseLaw μH) ∧
      ∫ v, (mmg1TaggedCenteredEmpiricalFromDelay μH d₀ lam lamBg (fun d ↦ f d lam) n v) ^ 2
        ∂(mmg1BaseLaw μH) ≤ K₁ / (n : ℝ) := by
  obtain ⟨K₁, hK₁_pos, hK₁⟩ :=
    lem_D_mixing_part1_uniform hsupp hH2 hlamMin hlamLe hlamBg hrho hw
  exact ⟨K₁, hK₁_pos, fun lam hlam d₀ hd₀ n hn ↦
    hK₁ lam hlam d₀ hd₀ (fun d ↦ f d lam) (hf_meas lam hlam) (hf_mem lam hlam) n hn⟩

/-! ### 2. Uniform $O(1/n)$ Mixing over Differentiable Parameterized Function Classes -/

private lemma intervalIntegral_sq_le {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b) :
    (∫ x in a..b, g x) ^ 2 ≤ (b - a) * ∫ x in a..b, g x ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | _
  · simp
  · set L : ℝ := b - a; set I : ℝ := ∫ x in a..b, g x
    have hnn : 0 ≤ ∫ x in a..b, (L * g x - I) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
    have hid : (fun x ↦ (L * g x - I) ^ 2) =
        fun x ↦ L ^ 2 * g x ^ 2 - 2 * L * I * g x + I ^ 2 := by ext x; ring
    have hlin : ∫ x in a..b, (L ^ 2 * g x ^ 2 - 2 * L * I * g x + I ^ 2) =
        L ^ 2 * (∫ x in a..b, g x ^ 2) - 2 * L * I * I + L * I ^ 2 := by
      rw [intervalIntegral.integral_add ((hg2.const_mul _).sub (hg.const_mul _))
          intervalIntegrable_const,
        intervalIntegral.integral_sub (hg2.const_mul _) (hg.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
    rw [hid, hlin] at hnn; nlinarith

private lemma sSup_image_Icc_eq_dense {l₁ l₂ : ℝ} (hl₁₂ : l₁ ≤ l₂) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc l₁ l₂)) (hφ_bdd : BddAbove (φ '' Set.Icc l₁ l₂)) :
    sSup (φ '' Set.Icc l₁ l₂) =
      sSup (φ '' insert l₁ (insert l₂ (Set.Icc l₁ l₂ ∩ Set.range ((↑) : ℚ → ℝ)))) := by
  let D : Set ℝ := insert l₁ (insert l₂ (Set.Icc l₁ l₂ ∩ Set.range ((↑) : ℚ → ℝ)))
  have hD_sub : D ⊆ Set.Icc l₁ l₂ := fun _ hx ↦ by
    rcases hx with rfl | rfl | ⟨hxI, _⟩ <;> [exact Set.left_mem_Icc.mpr hl₁₂;
      exact Set.right_mem_Icc.mpr hl₁₂; exact hxI]
  have hD_bdd : BddAbove (φ '' D) := hφ_bdd.mono (Set.image_mono hD_sub)
  refine le_antisymm ?_
    (csSup_le_csSup hφ_bdd (Set.Nonempty.image φ ⟨l₁, Set.mem_insert _ _⟩) (Set.image_mono hD_sub))
  refine csSup_le ((Set.nonempty_Icc.mpr hl₁₂).image φ) ?_
  rintro _ ⟨l, hl, rfl⟩
  by_cases hl1 : l = l₁
  · rw [hl1]; exact le_csSup hD_bdd ⟨l₁, Set.mem_insert _ _, rfl⟩
  by_cases hl2 : l = l₂
  · rw [hl2]; exact le_csSup hD_bdd ⟨l₂, Set.mem_insert_of_mem _ (Set.mem_insert _ _), rfl⟩
  by_contra! hlt
  obtain ⟨δ, hδ, hdist⟩ :=
    Metric.continuousWithinAt_iff.mp (hφ_cont l hl) (φ l - sSup (φ '' D)) (sub_pos.mpr hlt)
  obtain ⟨q, hql, hqr⟩ := exists_rat_btwn
    (max_lt (lt_of_le_of_ne hl.1 (Ne.symm hl1)) (sub_lt_self l hδ))
  have hq_mem : (q : ℝ) ∈ Set.Icc l₁ l₂ :=
    ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hql), (hqr.trans (lt_of_le_of_ne hl.2 hl2)).le⟩
  have hφ_dist := hdist hq_mem (by
    rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith [le_max_right l₁ (l - δ)]⟩)
  rw [Real.dist_eq, abs_lt] at hφ_dist
  have hq_le : φ (q : ℝ) ≤ sSup (φ '' D) := le_csSup hD_bdd
    ⟨q, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hq_mem, q, rfl⟩), rfl⟩
  linarith

private lemma ofReal_sSup_image_Icc_eq_iSup {l₁ l₂ : ℝ} (hl₁₂ : l₁ ≤ l₂) {φ : ℝ → ℝ}
    (hφ_nn : ∀ l ∈ Set.Icc l₁ l₂, 0 ≤ φ l) (hφ_cont : ContinuousOn φ (Set.Icc l₁ l₂))
    (hφ_bdd : BddAbove (φ '' Set.Icc l₁ l₂)) :
    let D : Set ℝ := insert l₁ (insert l₂ (Set.Icc l₁ l₂ ∩ Set.range ((↑) : ℚ → ℝ)))
    ENNReal.ofReal (sSup (φ '' Set.Icc l₁ l₂)) = ⨆ d : D, ENNReal.ofReal (φ d.1) := by
  intro D
  have hD_sub : D ⊆ Set.Icc l₁ l₂ := fun _ hx ↦ by
    rcases hx with rfl | rfl | ⟨hxI, _⟩ <;> [exact Set.left_mem_Icc.mpr hl₁₂;
      exact Set.right_mem_Icc.mpr hl₁₂; exact hxI]
  have hD_bdd : BddAbove (φ '' D) := hφ_bdd.mono (Set.image_mono hD_sub)
  rw [sSup_image_Icc_eq_dense hl₁₂ hφ_cont hφ_bdd]
  set S_enn : ℝ≥0∞ := ⨆ d : D, ENNReal.ofReal (φ d.1)
  have hle_top : S_enn ≤ ENNReal.ofReal (sSup (φ '' D)) :=
    iSup_le fun d ↦ ENNReal.ofReal_le_ofReal (le_csSup hD_bdd ⟨d.1, d.2, rfl⟩)
  have hne_top : S_enn ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_top
  refine le_antisymm ?_ hle_top
  rw [ENNReal.ofReal_le_iff_le_toReal hne_top]
  refine csSup_le (Set.Nonempty.image φ ⟨l₁, Set.mem_insert _ _⟩) ?_
  rintro _ ⟨d, hd, rfl⟩
  calc φ d = (ENNReal.ofReal (φ d)).toReal := (ENNReal.toReal_ofReal (hφ_nn d (hD_sub hd))).symm
    _ ≤ S_enn.toReal :=
        ENNReal.toReal_mono hne_top (le_iSup (fun x : D ↦ ENNReal.ofReal (φ x.1)) ⟨d, hd⟩)

/-- **Uniform empirical sojourn-time mixing bound over Lipschitz-differentiable function classes**:
for a parameterized family $\{f_\ell : [0,\infty) \times \mathcal{L} \to [0,1] \mid \ell \in
[\ell_1, \ell_2]\}$ with uniformly bounded measurable $\ell$-derivatives $|\partial_\ell
f_\ell(d, \lambda)| \le \bar{m}$, under $\mathbb{E}[H^2] < \infty$ and
$(\lambda_{\max} + \lambda_{\mathrm{bg}})\mathbb{E}[H] < 1$, there exists a constant $K_2 > 0$
such that for all $\lambda \in \mathcal{L}$, $d_0 \in [0, w]$, and $n \ge 1$, the supremum over
$\ell \in [\ell_1, \ell_2]$ of the squared centered empirical average along the tagged stream is
integrable under `mmg1BaseLaw μH` and has mean at most $K_2 / n$. -/
theorem lem_D_mixing_part2 {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH)
    {lamMin lamMax lamBg w l₁ l₂ mBar : ℝ} (hlamMin : 0 < lamMin) (hlamLe : lamMin ≤ lamMax)
    (hlamBg : 0 ≤ lamBg) (hrho : mg1TrafficIntensity (lamMax + lamBg) μH < 1) (hw : 0 ≤ w)
    (hl₁₂ : l₁ ≤ l₂) (f df : ℝ → ℝ → ℝ → ℝ)
    (hf_meas : ∀ lam ∈ allowableInterval lamMin lamMax, ∀ l ∈ Set.Icc l₁ l₂,
      Measurable fun d ↦ f l d lam)
    (hf_mem : ∀ lam ∈ allowableInterval lamMin lamMax, ∀ l ∈ Set.Icc l₁ l₂, ∀ d ≥ 0,
      f l d lam ∈ Set.Icc 0 1)
    (hdf_meas : ∀ lam ∈ allowableInterval lamMin lamMax,
      Measurable fun p : ℝ × ℝ ↦ df p.1 p.2 lam)
    (hf_deriv : ∀ lam ∈ allowableInterval lamMin lamMax, ∀ d ≥ 0, ∀ l ∈ Set.Icc l₁ l₂,
      HasDerivWithinAt (fun t ↦ f t d lam) (df l d lam) (Set.Icc l₁ l₂) l)
    (hdf_bd : ∀ lam ∈ allowableInterval lamMin lamMax, ∀ l ∈ Set.Icc l₁ l₂, ∀ d ≥ 0,
      |df l d lam| ≤ mBar) :
    ∃ K₂ > 0, ∀ lam ∈ allowableInterval lamMin lamMax, ∀ d₀ ∈ Set.Icc 0 w, ∀ n ≥ 1,
      Integrable (fun v ↦ sSup ((fun l ↦
        (mmg1TaggedCenteredEmpiricalFromDelay μH d₀ lam lamBg
          (fun d ↦ f l d lam) n v) ^ 2) '' Set.Icc l₁ l₂)) (mmg1BaseLaw μH) ∧
      ∫ v, sSup ((fun l ↦
        (mmg1TaggedCenteredEmpiricalFromDelay μH d₀ lam lamBg
          (fun d ↦ f l d lam) n v) ^ 2) '' Set.Icc l₁ l₂) ∂(mmg1BaseLaw μH) ≤
        K₂ / (n : ℝ) := by
  obtain ⟨K₁, hK₁_pos, hK₁⟩ :=
    lem_D_mixing_part1_uniform hsupp hH2 hlamMin hlamLe hlamBg hrho hw
  have hmBar_nn : 0 ≤ mBar := (abs_nonneg _).trans (hdf_bd lamMin
    (mem_allowableInterval_iff.mpr ⟨le_rfl, hlamLe⟩) l₁ (Set.left_mem_Icc.mpr hl₁₂) 0 le_rfl)
  let K₂ : ℝ := 2 * K₁ + 8 * (l₂ - l₁) ^ 2 * mBar ^ 2 * K₁
  have hK₂_pos : 0 < K₂ := by dsimp only [K₂]; positivity
  refine ⟨K₂, hK₂_pos, fun lam hlam d₀ hd₀ n hn ↦ ?_⟩
  let Λ : ℝ := lam + lamBg
  let P : Measure mmg1EpochStepSpace := mmg1BaseLaw μH
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_mmg1BaseLaw μH
  let ν : Measure ℝ := mg1SojournLaw Λ μH
  have hlam' := mem_allowableInterval_iff.mp hlam
  have hΛ_pos : 0 < Λ := by dsimp only [Λ]; linarith [hlam'.1]
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_mg1SojournLaw hΛ_pos
  have hν_nn : ∀ᵐ d ∂ν, 0 ≤ d := by
    rw [ae_iff, show {d : ℝ | ¬ (0 : ℝ) ≤ d} = Set.Iio 0 by ext d; simp]
    exact mg1SojournLaw_Iio_zero hsupp hΛ_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let dfC (x d : ℝ) : ℝ := if x ∈ Set.Icc l₁ l₂ ∧ 0 ≤ d then df x d lam else 0
  have hdfC_meas : Measurable (Function.uncurry dfC) :=
    Measurable.ite (measurableSet_Icc.prod measurableSet_Ici) (hdf_meas lam hlam) measurable_const
  have hdfC_bd (x d : ℝ) : |dfC x d| ≤ mBar := by
    dsimp only [dfC]; split_ifs with h
    · exact hdf_bd lam hlam x h.1 d h.2
    · simpa only [abs_zero] using hmBar_nn
  have hdfC_int (d a b : ℝ) : IntervalIntegrable (fun x ↦ dfC x d) volume a b :=
    (intervalIntegrable_const (c := mBar)).mono_fun
      (hdfC_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.norm_eq_abs, Real.norm_of_nonneg hmBar_nn]; exact hdfC_bd x d)
  let meanC (x : ℝ) : ℝ := ∫ d, dfC x d ∂ν
  have hmeanC_meas : Measurable meanC :=
    (hdfC_meas.stronglyMeasurable.integral_prod_right (ν := ν)).measurable
  have hmeanC_bd (x : ℝ) : |meanC x| ≤ mBar := by
    have hint : Integrable (fun d ↦ dfC x d) ν := (integrable_const mBar).mono'
      (hdfC_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun d ↦ by rw [Real.norm_eq_abs]; exact hdfC_bd x d)
    calc |meanC x| = ‖∫ d, dfC x d ∂ν‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ d, ‖dfC x d‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _, mBar ∂ν := integral_mono hint.norm (integrable_const mBar) fun d ↦ by
          rw [Real.norm_eq_abs]; exact hdfC_bd x d
      _ = mBar := by simp
  have hmeanC_int (a b : ℝ) : IntervalIntegrable meanC volume a b :=
    (intervalIntegrable_const (c := mBar)).mono_fun hmeanC_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.norm_eq_abs, Real.norm_of_nonneg hmBar_nn]; exact hmeanC_bd x)
  have hmeanC_eq {x : ℝ} (hx : x ∈ Set.Icc l₁ l₂) :
      meanC x = mg1StationarySojournMean μH Λ (fun d ↦ df x d lam) := by
    rw [mg1StationarySojournMean_apply]
    exact integral_congr_ae (hν_nn.mono fun d hd ↦ by
      dsimp only [dfC]; exact ite_eq_left (c := x ∈ Set.Icc l₁ l₂ ∧ 0 ≤ d) ⟨hx, hd⟩)
  have hf_ftc {d : ℝ} (hd : 0 ≤ d) {l : ℝ} (hl : l ∈ Set.Icc l₁ l₂) :
      f l d lam - f l₁ d lam = ∫ x in l₁..l, dfC x d := by
    have hcont : ContinuousOn (fun t ↦ f t d lam) (Set.Icc l₁ l) :=
      fun t ht ↦ ((hf_deriv lam hlam d hd t ⟨ht.1, ht.2.trans hl.2⟩).continuousWithinAt).mono
        (Set.Icc_subset_Icc_right hl.2)
    have hderiv : ∀ x ∈ Set.Ioo l₁ l, HasDerivAt (fun t ↦ f t d lam) (df x d lam) x :=
      fun x hx ↦ (hf_deriv lam hlam d hd x ⟨hx.1.le, hx.2.le.trans hl.2⟩).hasDerivAt
        (Icc_mem_nhds hx.1 (hx.2.trans_le hl.2))
    have hint_df : IntervalIntegrable (fun x ↦ df x d lam) volume l₁ l :=
      (hdfC_int d l₁ l).congr fun x hx ↦ by
        rw [Set.uIoc_of_le hl.1] at hx; dsimp only [dfC]
        exact ite_eq_left (c := x ∈ Set.Icc l₁ l₂ ∧ 0 ≤ d) ⟨⟨hx.1.le, hx.2.trans hl.2⟩, hd⟩
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.1 hcont hderiv hint_df]
    exact intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hl.1] at hx; dsimp only [dfC]
      exact (ite_eq_left (c := x ∈ Set.Icc l₁ l₂ ∧ 0 ≤ d) ⟨⟨hx.1, hx.2.trans hl.2⟩, hd⟩).symm
  have hf_lip {l l' : ℝ} (hl : l ∈ Set.Icc l₁ l₂) (hl' : l' ∈ Set.Icc l₁ l₂)
      {d : ℝ} (hd : 0 ≤ d) : |f l d lam - f l' d lam| ≤ mBar * |l - l'| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc l₁ l₂).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht ↦ hf_deriv lam hlam d hd t ht)
        (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hdf_bd lam hlam t ht d hd) hl' hl
  have hmean_ftc {l : ℝ} (hl : l ∈ Set.Icc l₁ l₂) :
      mg1StationarySojournMean μH Λ (fun d ↦ f l d lam) -
          mg1StationarySojournMean μH Λ (fun d ↦ f l₁ d lam) =
        ∫ x in l₁..l, meanC x := by
    rw [mg1StationarySojournMean_apply, mg1StationarySojournMean_apply]
    have hint_l := (mg1StationarySojournMean_mem_Icc hsupp hΛ_pos
      (hf_meas lam hlam l hl) (hf_mem lam hlam l hl)).1
    have hint_l₁ := (mg1StationarySojournMean_mem_Icc hsupp hΛ_pos
      (hf_meas lam hlam l₁ (Set.left_mem_Icc.mpr hl₁₂))
      (hf_mem lam hlam l₁ (Set.left_mem_Icc.mpr hl₁₂))).1
    rw [← integral_sub hint_l hint_l₁]
    have hprod_int :
        Integrable (Function.uncurry dfC) ((volume.restrict (Set.Ioc l₁ l)).prod ν) := by
      have _ : Fact (volume (Set.Ioc l₁ l) < ⊤) := ⟨measure_Ioc_lt_top⟩
      exact (integrable_const mBar).mono' hdfC_meas.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hdfC_bd p.1 p.2)
    rw [intervalIntegral.integral_of_le hl.1]
    dsimp only [meanC]; rw [integral_integral_swap hprod_int]
    exact integral_congr_ae (hν_nn.mono fun d hd ↦ by
      dsimp only; rw [← intervalIntegral.integral_of_le hl.1, ← hf_ftc hd hl])
  have hmean_lip {l l' : ℝ} (hl : l ∈ Set.Icc l₁ l₂) (hl' : l' ∈ Set.Icc l₁ l₂) :
      |mg1StationarySojournMean μH Λ (fun d ↦ f l d lam) -
        mg1StationarySojournMean μH Λ (fun d ↦ f l' d lam)| ≤ mBar * |l - l'| := by
    have hint_l := (mg1StationarySojournMean_mem_Icc hsupp hΛ_pos
      (hf_meas lam hlam l hl) (hf_mem lam hlam l hl)).1
    have hint_l' := (mg1StationarySojournMean_mem_Icc hsupp hΛ_pos
      (hf_meas lam hlam l' hl') (hf_mem lam hlam l' hl')).1
    rw [mg1StationarySojournMean_apply, mg1StationarySojournMean_apply,
      ← integral_sub hint_l hint_l']
    calc |∫ d, f l d lam - f l' d lam ∂ν| = ‖∫ d, f l d lam - f l' d lam ∂ν‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ d, ‖f l d lam - f l' d lam‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _, mBar * |l - l'| ∂ν := integral_mono_ae (hint_l.sub hint_l').norm
          (integrable_const _) (hν_nn.mono fun d hd ↦ by
            dsimp only; rw [Real.norm_eq_abs]; exact hf_lip hl hl' hd)
      _ = mBar * |l - l'| := by simp
  let Z (v : mmg1EpochStepSpace) (l : ℝ) : ℝ :=
    mmg1TaggedCenteredEmpiricalFromDelay μH d₀ lam lamBg (fun d ↦ f l d lam) n v
  let Zp (v : mmg1EpochStepSpace) (x : ℝ) : ℝ :=
    (1 / (n : ℝ)) * ∑ m ∈ Finset.range n,
      (dfC x (mmg1TaggedSojournFromDelay d₀ lam lamBg v m) - meanC x)
  have hZ_sub (v : mmg1EpochStepSpace) (l l' : ℝ) :
      Z v l - Z v l' = (1 / (n : ℝ)) * ∑ m ∈ Finset.range n,
        ((f l (mmg1TaggedSojournFromDelay d₀ lam lamBg v m) lam -
            f l' (mmg1TaggedSojournFromDelay d₀ lam lamBg v m) lam) -
          (mg1StationarySojournMean μH Λ (fun d ↦ f l d lam) -
            mg1StationarySojournMean μH Λ (fun d ↦ f l' d lam))) := by
    simp only [Z, mmg1TaggedCenteredEmpiricalFromDelay_apply]
    rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hZp_meas : Measurable (Function.uncurry Zp) := by
    refine (Finset.measurable_sum (Finset.range n) fun m _ ↦ ?_).const_mul _
    exact (hdfC_meas.comp (measurable_snd.prodMk
      ((measurable_mmg1TaggedSojournFromDelay d₀ lam lamBg m).comp measurable_fst))).sub
      (hmeanC_meas.comp measurable_snd)
  have hZp_bd (v : mmg1EpochStepSpace) (x : ℝ) : |Zp v x| ≤ 2 * mBar := by
    dsimp only [Zp]; rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / (n : ℝ)) * |∑ m ∈ Finset.range n, _|
        ≤ (1 / (n : ℝ)) * ∑ _ ∈ Finset.range n, (2 * mBar) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun m _ ↦ (abs_sub _ _).trans (by
              linarith [hdfC_bd x (mmg1TaggedSojournFromDelay d₀ lam lamBg v m), hmeanC_bd x])))
            (by positivity)
      _ = 2 * mBar := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have hZp_int (v : mmg1EpochStepSpace) (a b : ℝ) : IntervalIntegrable (Zp v) volume a b :=
    (intervalIntegrable_const (c := 2 * mBar)).mono_fun
      (hZp_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg zero_le_two hmBar_nn)]
        exact hZp_bd v x)
  have hZp_sq_int (v : mmg1EpochStepSpace) (a b : ℝ) :
      IntervalIntegrable (fun x ↦ (Zp v x) ^ 2) volume a b :=
    (intervalIntegrable_const (c := (2 * mBar) ^ 2)).mono_fun
      ((hZp_meas.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _),
          ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hZp_bd v x) 2)
  have hZ_ftc (v : mmg1EpochStepSpace) {l : ℝ} (hl : l ∈ Set.Icc l₁ l₂) :
      Z v l - Z v l₁ = ∫ x in l₁..l, Zp v x := by
    rw [hZ_sub v l l₁]
    simp_rw [fun m : ℕ ↦ show
        (f l (mmg1TaggedSojournFromDelay d₀ lam lamBg v m) lam -
            f l₁ (mmg1TaggedSojournFromDelay d₀ lam lamBg v m) lam) -
            (mg1StationarySojournMean μH Λ (fun d ↦ f l d lam) -
              mg1StationarySojournMean μH Λ (fun d ↦ f l₁ d lam)) =
          ∫ x in l₁..l, (dfC x (mmg1TaggedSojournFromDelay d₀ lam lamBg v m) - meanC x) from by
      rw [hf_ftc (mmg1TaggedSojournFromDelay_nonneg d₀ lam lamBg v m) hl, hmean_ftc hl,
        ← intervalIntegral.integral_sub (hdfC_int _ l₁ l) (hmeanC_int l₁ l)]]
    rw [← intervalIntegral.integral_finsetSum fun m _ ↦ (hdfC_int _ l₁ l).sub (hmeanC_int l₁ l),
      ← intervalIntegral.integral_const_mul]
  have hZ_lip (v : mmg1EpochStepSpace) {l l' : ℝ} (hl : l ∈ Set.Icc l₁ l₂)
      (hl' : l' ∈ Set.Icc l₁ l₂) : |Z v l - Z v l'| ≤ 2 * mBar * |l - l'| := by
    rw [hZ_sub v l l', abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / (n : ℝ)) * |∑ m ∈ Finset.range n, _|
        ≤ (1 / (n : ℝ)) * ∑ _ ∈ Finset.range n, (2 * mBar * |l - l'|) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun m _ ↦ (abs_sub _ _).trans (by
              linarith [hf_lip hl hl' (mmg1TaggedSojournFromDelay_nonneg d₀ lam lamBg v m),
                hmean_lip hl hl']))) (by positivity)
      _ = 2 * mBar * |l - l'| := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have hZ_bd (v : mmg1EpochStepSpace) {l : ℝ} (hl : l ∈ Set.Icc l₁ l₂) : |Z v l| ≤ 1 := by
    dsimp only [Z]
    rw [mmg1TaggedCenteredEmpiricalFromDelay_apply, abs_mul, abs_of_nonneg (by positivity)]
    have hmean := (mg1StationarySojournMean_mem_Icc hsupp hΛ_pos
      (hf_meas lam hlam l hl) (hf_mem lam hlam l hl)).2
    calc (1 / (n : ℝ)) * |∑ m ∈ Finset.range n, _|
        ≤ (1 / (n : ℝ)) * ∑ _ ∈ Finset.range n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun m _ ↦ by
              have hfm := hf_mem lam hlam l hl _
                (mmg1TaggedSojournFromDelay_nonneg d₀ lam lamBg v m)
              exact abs_le.mpr ⟨by linarith [hfm.1, hmean.2], by linarith [hfm.2, hmean.1]⟩))
            (by positivity)
      _ = 1 := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have hZ_cont (v : mmg1EpochStepSpace) : ContinuousOn (fun l ↦ (Z v l) ^ 2) (Set.Icc l₁ l₂) :=
    (Metric.continuousOn_iff.mpr fun l hl ε hε ↦ ⟨ε / (2 * mBar + 1), by positivity,
      fun l' hl' hdist ↦ by
        rw [Real.dist_eq] at hdist ⊢
        calc |Z v l' - Z v l| ≤ 2 * mBar * |l' - l| := hZ_lip v hl' hl
          _ ≤ (2 * mBar + 1) * |l' - l| := by nlinarith [abs_nonneg (l' - l)]
          _ < (2 * mBar + 1) * (ε / (2 * mBar + 1)) := by gcongr
          _ = ε := by field_simp⟩).pow 2
  let D : Set ℝ := insert l₁ (insert l₂ (Set.Icc l₁ l₂ ∩ Set.range ((↑) : ℚ → ℝ)))
  have hD_sub : D ⊆ Set.Icc l₁ l₂ := fun _ hx ↦ by
    rcases hx with rfl | rfl | ⟨hxI, _⟩ <;> [exact Set.left_mem_Icc.mpr hl₁₂;
      exact Set.right_mem_Icc.mpr hl₁₂; exact hxI]
  have : Countable D := Set.Countable.to_subtype
    (((Set.countable_range ((↑) : ℚ → ℝ)).mono Set.inter_subset_right).insert l₂ |>.insert l₁)
  let S_sup (v : mmg1EpochStepSpace) : ℝ := sSup ((fun l ↦ (Z v l) ^ 2) '' Set.Icc l₁ l₂)
  have hS_meas : Measurable S_sup := by
    have heq (v : mmg1EpochStepSpace) :
        S_sup v = (⨆ d : D, ENNReal.ofReal ((Z v d.1) ^ 2)).toReal := by
      have hbdd : BddAbove ((fun l ↦ (Z v l) ^ 2) '' Set.Icc l₁ l₂) := ⟨1, fun _ ⟨_, hl, h⟩ ↦
        h ▸ by dsimp only; rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hZ_bd v hl)⟩
      have hnn : 0 ≤ S_sup v :=
        le_csSup_of_le hbdd ⟨l₁, Set.left_mem_Icc.mpr hl₁₂, rfl⟩ (sq_nonneg _)
      rw [← ENNReal.toReal_ofReal hnn]
      dsimp only [S_sup]
      rw [ofReal_sSup_image_Icc_eq_iSup hl₁₂ (fun _ _ ↦ sq_nonneg _) (hZ_cont v) hbdd]
    rw [show S_sup = fun v ↦ (⨆ d : D, ENNReal.ofReal ((Z v d.1) ^ 2)).toReal from funext heq]
    refine ENNReal.measurable_toReal.comp
      (Measurable.iSup fun d ↦ ENNReal.measurable_ofReal.comp ?_)
    have hZ_meas : Measurable (fun v ↦ Z v d.1) := by
      dsimp only [Z]; simp only [mmg1TaggedCenteredEmpiricalFromDelay_apply]
      exact (Finset.measurable_sum (Finset.range n) fun m _ ↦
        ((hf_meas lam hlam d.1 (hD_sub d.2)).comp
          (measurable_mmg1TaggedSojournFromDelay d₀ lam lamBg m)).sub
          measurable_const).const_mul _
    exact hZ_meas.pow_const 2
  have hS_bd (v : mmg1EpochStepSpace) : S_sup v ≤ 1 :=
    csSup_le ((Set.nonempty_Icc.mpr hl₁₂).image _) fun _ ⟨_, hl, h⟩ ↦
      h ▸ by dsimp only; rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hZ_bd v hl)
  have hS_nn (v : mmg1EpochStepSpace) : 0 ≤ S_sup v :=
    le_csSup_of_le ⟨1, fun _ ⟨_, hl, h⟩ ↦
      h ▸ by dsimp only; rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hZ_bd v hl)⟩
      ⟨l₁, Set.left_mem_Icc.mpr hl₁₂, rfl⟩ (sq_nonneg _)
  have hS_int : Integrable S_sup P := (integrable_const (1 : ℝ)).mono' hS_meas.aestronglyMeasurable
    (Eventually.of_forall fun v ↦ by rw [Real.norm_of_nonneg (hS_nn v)]; exact hS_bd v)
  refine ⟨hS_int, ?_⟩
  let I_sq (v : mmg1EpochStepSpace) : ℝ := ∫ x in l₁..l₂, (Zp v x) ^ 2
  have hS_pw (v : mmg1EpochStepSpace) : S_sup v ≤ 2 * (Z v l₁) ^ 2 + 2 * (l₂ - l₁) * I_sq v := by
    refine csSup_le ((Set.nonempty_Icc.mpr hl₁₂).image _) ?_
    rintro _ ⟨l, hl, rfl⟩
    have hsplit : Z v l = Z v l₁ + ∫ x in l₁..l, Zp v x := by rw [← hZ_ftc v hl]; ring
    have h2 : (Z v l) ^ 2 ≤ 2 * (Z v l₁) ^ 2 + 2 * (∫ x in l₁..l, Zp v x) ^ 2 := by
      rw [hsplit]; nlinarith [sq_nonneg (Z v l₁ - ∫ x in l₁..l, Zp v x)]
    have hcs : (∫ x in l₁..l, Zp v x) ^ 2 ≤ (l₂ - l₁) * I_sq v :=
      (intervalIntegral_sq_le hl.1 (hZp_int v l₁ l) (hZp_sq_int v l₁ l)).trans (mul_le_mul
        (sub_le_sub_right hl.2 l₁)
        (intervalIntegral.integral_mono_interval le_rfl hl.1 hl.2
          (Eventually.of_forall fun _ ↦ sq_nonneg _) (hZp_sq_int v l₁ l₂))
        (intervalIntegral.integral_nonneg hl.1 fun _ _ ↦ sq_nonneg _) (sub_nonneg.mpr hl₁₂))
    nlinarith
  have hZp_slice_le {x : ℝ} (hx : x ∈ Set.Icc l₁ l₂) :
      ∫ v, (Zp v x) ^ 2 ∂P ≤ 4 * mBar ^ 2 * K₁ / (n : ℝ) := by
    rcases eq_or_lt_of_le hmBar_nn with hm0 | hmpos
    · have hdf0 : ∀ d ≥ 0, df x d lam = 0 := fun d hd ↦ by
        have := hdf_bd lam hlam x hx d hd; rw [← hm0] at this; exact abs_nonpos_iff.mp this
      have hZp0 (v : mmg1EpochStepSpace) : Zp v x = 0 := by
        have hmC0 : meanC x = 0 := by
          rw [hmeanC_eq hx, mg1StationarySojournMean_apply]
          exact integral_eq_zero_of_ae (hν_nn.mono fun d hd ↦ hdf0 d hd)
        dsimp only [Zp]; rw [Finset.sum_eq_zero fun m _ ↦ ?_, mul_zero]
        dsimp only [dfC]
        rw [ite_eq_left
          (c := x ∈ Set.Icc l₁ l₂ ∧ 0 ≤ mmg1TaggedSojournFromDelay d₀ lam lamBg v m)
          ⟨hx, mmg1TaggedSojournFromDelay_nonneg d₀ lam lamBg v m⟩,
          hdf0 _ (mmg1TaggedSojournFromDelay_nonneg d₀ lam lamBg v m), hmC0, sub_zero]
      simp [hZp0, ← hm0]
    · let gv (d : ℝ) : ℝ := (df x d lam + mBar) / (2 * mBar)
      have hgv_meas : Measurable gv :=
        (((hdf_meas lam hlam).comp (measurable_const.prodMk measurable_id)).add_const _).div_const _
      have hgv_mem : ∀ d ≥ 0, gv d ∈ Set.Icc 0 1 := fun d hd ↦ by
        have hbd := abs_le.mp (hdf_bd lam hlam x hx d hd)
        exact ⟨div_nonneg (by linarith) (by positivity),
          (div_le_one (by positivity)).mpr (by linarith)⟩
      have hgv_mean : mg1StationarySojournMean μH Λ gv = (meanC x + mBar) / (2 * mBar) := by
        rw [hmeanC_eq hx, mg1StationarySojournMean_apply, mg1StationarySojournMean_apply]
        have hint_df := (mg1StationarySojournMean_mem_Icc hsupp hΛ_pos hgv_meas hgv_mem).1
        have hint_x : Integrable (fun d ↦ df x d lam) ν := by
          rw [show (fun d ↦ df x d lam) = fun d ↦ 2 * mBar * gv d - mBar from
            funext fun d ↦ by dsimp only [gv]; field_simp; ring]
          exact (hint_df.const_mul _).sub (integrable_const _)
        dsimp only [gv]; simp_rw [div_eq_mul_inv, integral_mul_const]
        rw [integral_add hint_x (integrable_const mBar), integral_const]
        simp only [ν, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      have hZp_eq (v : mmg1EpochStepSpace) :
          Zp v x = (2 * mBar) * mmg1TaggedCenteredEmpiricalFromDelay μH d₀ lam lamBg gv n v := by
        rw [mmg1TaggedCenteredEmpiricalFromDelay_apply, hgv_mean]
        dsimp only [Zp]
        have hsum : ∑ m ∈ Finset.range n,
              (dfC x (mmg1TaggedSojournFromDelay d₀ lam lamBg v m) - meanC x) =
            (2 * mBar) * ∑ m ∈ Finset.range n,
              (gv (mmg1TaggedSojournFromDelay d₀ lam lamBg v m) - (meanC x +
                mBar) / (2 * mBar)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp only [gv, dfC]
          rw [ite_eq_left
            (c := x ∈ Set.Icc l₁ l₂ ∧ 0 ≤ mmg1TaggedSojournFromDelay d₀ lam lamBg v m)
            ⟨hx, mmg1TaggedSojournFromDelay_nonneg d₀ lam lamBg v m⟩]
          field_simp; ring
        rw [hsum]; ring
      obtain ⟨_, hle_gv⟩ := hK₁ lam hlam d₀ hd₀ gv hgv_meas hgv_mem n hn
      rw [show (fun v ↦ (Zp v x) ^ 2) = fun v ↦ (4 * mBar ^ 2) *
          (mmg1TaggedCenteredEmpiricalFromDelay μH d₀ lam lamBg gv n v) ^ 2 from
        funext fun v ↦ by rw [hZp_eq v]; ring, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hle_gv (by positivity)).trans_eq (by ring)
  let μI : Measure ℝ := volume.restrict (Set.Ioc l₁ l₂)
  have _ : Fact (volume (Set.Ioc l₁ l₂) < ⊤) := ⟨measure_Ioc_lt_top⟩
  have hprod_int : Integrable (Function.uncurry fun v x ↦ (Zp v x) ^ 2) (P.prod μI) :=
    (integrable_const ((2 * mBar) ^ 2)).mono' (hZp_meas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ by
        dsimp only [Function.uncurry]; rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hZp_bd q.1 q.2) 2)
  have hI_int : Integrable I_sq P := by
    have h1 := hprod_int.integral_prod_left
    dsimp only [Function.uncurry, μI] at h1
    simpa only [I_sq, intervalIntegral.integral_of_le hl₁₂] using h1
  have hI_le : ∫ v, I_sq v ∂P ≤ (l₂ - l₁) * (4 * mBar ^ 2 * K₁ / (n : ℝ)) := by
    have hswap := integral_integral_swap (μ := P) (ν := μI) hprod_int
    dsimp only [μI] at hswap
    rw [show ∫ v, I_sq v ∂P = ∫ x in Set.Ioc l₁ l₂, ∫ v, (Zp v x) ^ 2 ∂P from by
      simpa only [I_sq, intervalIntegral.integral_of_le hl₁₂] using hswap]
    have hae : ∀ᵐ x ∂μI, ∫ v, (Zp v x) ^ 2 ∂P ≤ 4 * mBar ^ 2 * K₁ / (n : ℝ) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hZp_slice_le ⟨hx.1.le, hx.2⟩
    calc ∫ x, ∫ v, (Zp v x) ^ 2 ∂P ∂μI
        ≤ ∫ _, 4 * mBar ^ 2 * K₁ / (n : ℝ) ∂μI :=
          integral_mono_ae hprod_int.integral_prod_right (integrable_const _) hae
      _ = (l₂ - l₁) * (4 * mBar ^ 2 * K₁ / (n : ℝ)) := by
          simp [μI, Real.volume_real_Ioc_of_le hl₁₂, smul_eq_mul]
  obtain ⟨hZ1_int, hZ1_le⟩ :=
    hK₁ lam hlam d₀ hd₀ (fun d ↦ f l₁ d lam) (hf_meas lam hlam l₁ (Set.left_mem_Icc.mpr hl₁₂))
      (hf_mem lam hlam l₁ (Set.left_mem_Icc.mpr hl₁₂)) n hn
  calc ∫ v, S_sup v ∂P
      ≤ ∫ v, (2 * (Z v l₁) ^ 2 + 2 * (l₂ - l₁) * I_sq v) ∂P :=
        integral_mono hS_int ((hZ1_int.const_mul 2).add (hI_int.const_mul (2 * (l₂ - l₁)))) hS_pw
    _ = 2 * ∫ v, (Z v l₁) ^ 2 ∂P + 2 * (l₂ - l₁) * ∫ v, I_sq v ∂P := by
        rw [integral_add (hZ1_int.const_mul 2) (hI_int.const_mul (2 * (l₂ - l₁))),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (K₁ / (n : ℝ)) + 2 * (l₂ - l₁) * ((l₂ - l₁) * (4 * mBar ^ 2 * K₁ / (n : ℝ))) := by
        gcongr
    _ = K₂ / (n : ℝ) := by dsimp only [K₂]; ring

/-! ### 3. Joint Non-Vacuity Witness on $\mathrm{Exp}(2)$ -/

private lemma mul_exp_neg_mul_le_inv {s d : ℝ} (hs : 0 < s) :
    d * Real.exp (-(s * d)) ≤ (Real.exp 1 * s)⁻¹ := by
  have h1 : s * d * Real.exp (-(s * d)) ≤ (Real.exp 1)⁻¹ :=
    calc s * d * Real.exp (-(s * d))
        ≤ Real.exp (s * d - 1) * Real.exp (-(s * d)) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (s * d - 1)])
            (Real.exp_nonneg _)
      _ = (Real.exp 1)⁻¹ := by
          rw [← Real.exp_add, show s * d - 1 + -(s * d) = -1 by ring, Real.exp_neg]
  simpa only [mul_assoc, mul_div_cancel_left₀ _ hs.ne', div_eq_mul_inv, mul_inv, mul_comm] using
    div_le_div_of_nonneg_right h1 hs.le

/-- Joint non-vacuity witness on $\mu_H = \mathrm{Exp}(2)$ with $\mathcal{L} = [1/4, 1/2]$,
$\lambda_{\mathrm{bg}} = 1/2$, $w = 1$, $[\ell_1, \ell_2] = [0, 1]$, and exponential test class
$f_\ell(d, \lambda) = e^{-(\lambda + \ell) d}$, instantiating the PASTA stationary sojourn
identity together with the pointwise and uniform $O(1/n)$ tagged-stream mixing bounds. -/
theorem mg1_sojourn_mixing_expMeasure_witness :
    (∫ d, Real.exp (-((1 / 2 + 1 / 2 : ℝ) * d))
        ∂(mg1SojournLaw (1 / 2 + 1 / 2 : ℝ) (expMeasure (2 : ℝ))) = 1 / 2) ∧
      (∃ K₁ > 0, ∀ lam ∈ allowableInterval (1 / 4 : ℝ) (1 / 2), ∀ d₀ ∈ Set.Icc (0 : ℝ) 1,
        ∀ n ≥ 1,
          Integrable (fun v ↦ (mmg1TaggedCenteredEmpiricalFromDelay (expMeasure (2 : ℝ)) d₀
            lam (1 / 2) (fun d ↦ Real.exp (-(lam * d))) n v) ^ 2)
            (mmg1BaseLaw (expMeasure (2 : ℝ))) ∧
          ∫ v, (mmg1TaggedCenteredEmpiricalFromDelay (expMeasure (2 : ℝ)) d₀ lam (1 / 2)
            (fun d ↦ Real.exp (-(lam * d))) n v) ^ 2
            ∂(mmg1BaseLaw (expMeasure (2 : ℝ))) ≤ K₁ / (n : ℝ)) ∧
      (∃ K₂ > 0, ∀ lam ∈ allowableInterval (1 / 4 : ℝ) (1 / 2), ∀ d₀ ∈ Set.Icc (0 : ℝ) 1,
        ∀ n ≥ 1,
          Integrable (fun v ↦ sSup ((fun l ↦ (mmg1TaggedCenteredEmpiricalFromDelay
            (expMeasure (2 : ℝ)) d₀ lam (1 / 2) (fun d ↦ Real.exp (-((lam + l) * d))) n v) ^ 2) ''
              Set.Icc (0 : ℝ) 1)) (mmg1BaseLaw (expMeasure (2 : ℝ))) ∧
          ∫ v, sSup ((fun l ↦ (mmg1TaggedCenteredEmpiricalFromDelay (expMeasure (2 : ℝ)) d₀
            lam (1 / 2) (fun d ↦ Real.exp (-((lam + l) * d))) n v) ^ 2) ''
              Set.Icc (0 : ℝ) 1) ∂(mmg1BaseLaw (expMeasure (2 : ℝ))) ≤ K₂ / (n : ℝ)) := by
  have _ : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have hsupp : expMeasure (2 : ℝ) (Set.Iio 0) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr
      ((ae_pos_expMeasure (2 : ℝ)).mono fun _ hx ↦ not_lt.mpr hx.le)
  have hH2 : MemLp id 2 (expMeasure (2 : ℝ)) := memLp_id_expMeasure (by positivity)
  have hH : Integrable id (expMeasure (2 : ℝ)) := hH2.integrable one_le_two
  have hrho : mg1TrafficIntensity (1 / 2 + 1 / 2 : ℝ) (expMeasure (2 : ℝ)) < 1 := by
    rw [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, mg1TrafficIntensity_expMeasure (by positivity)]
    norm_num
  have hpasta : ∫ d, Real.exp (-((1 / 2 + 1 / 2 : ℝ) * d))
      ∂(mg1SojournLaw (1 / 2 + 1 / 2 : ℝ) (expMeasure (2 : ℝ))) = 1 / 2 := by
    rw [integral_exp_neg_mg1SojournLaw_totalRate hsupp hH (by norm_num) hrho,
      integral_id_expMeasure (by positivity)]; norm_num
  have hpart1 := lem_D_mixing_part1 hsupp hH2 (lamMin := 1 / 4) (lamMax := 1 / 2)
    (lamBg := 1 / 2) (w := 1) (by norm_num) (by norm_num) (by norm_num) hrho zero_le_one
    (fun d lam ↦ Real.exp (-(lam * d))) (fun _ _ ↦ by fun_prop) fun lam hlam d _ ↦
      ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (by nlinarith [(mem_allowableInterval_iff.mp hlam).1])⟩
  let f (l d lam : ℝ) : ℝ := Real.exp (-((lam + l) * d))
  let df (l d lam : ℝ) : ℝ := -d * Real.exp (-((lam + l) * d))
  have hpart2 := lem_D_mixing_part2 hsupp hH2 (lamMin := 1 / 4) (lamMax := 1 / 2)
    (lamBg := 1 / 2) (w := 1) (l₁ := 0) (l₂ := 1) (mBar := (Real.exp 1 * (1 / 4))⁻¹)
    (by norm_num) (by norm_num) (by norm_num) hrho zero_le_one zero_le_one f df
    (fun _ _ _ _ ↦ by fun_prop)
    (fun lam hlam l hl d _ ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (by nlinarith [(mem_allowableInterval_iff.mp hlam).1, hl.1])⟩)
    (fun _ _ ↦ by fun_prop)
    (fun lam _ d _ l _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ -((lam + t) * d)) (-d) l :=
        ((hasDerivAt_neg ((lam + l) * d)).comp l
          (((hasDerivAt_id' l).const_add lam).mul_const d)).congr_deriv (by ring)
      refine (((Real.hasDerivAt_exp (-((lam + l) * d))).comp l hlin).hasDerivWithinAt
        (s := Set.Icc (0 : ℝ) 1)).congr_deriv ?_
      dsimp only [df]; ring)
    (fun lam hlam l hl d hd ↦ by
      have hle_s : (1 / 4 : ℝ) * d ≤ (lam + l) * d := by
        nlinarith [(mem_allowableInterval_iff.mp hlam).1, hl.1]
      dsimp only [df]; rw [abs_mul, abs_neg, abs_of_nonneg hd, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hle_s)) hd).trans
        (mul_exp_neg_mul_le_inv (by norm_num)))
  exact ⟨hpasta, hpart1, hpart2⟩

end Papers.arxiv_2610_13142
