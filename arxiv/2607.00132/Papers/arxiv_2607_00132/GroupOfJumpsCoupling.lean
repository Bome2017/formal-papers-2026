module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Minchev, "On a moment determinacy
   conjecture of Bertoin and Yor", arXiv:2607.00132v1, https://arxiv.org/abs/2607.00132v1, DOI:
   https://doi.org/10.1214/26-ecp829. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.LargeJumps
public import PaperLib.Probability.LevyProcess.RealLevySemigroup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2607_00132.Defs
public import Papers.arxiv_2607_00132.GroupOfJumpsMap

import PaperLib.Probability.LevyProcess.CanonicalCompoundPoisson
import PaperLib.Probability.LevyProcess.ConvSemigroup
import PaperLib.Probability.LevyProcess.ExponentialFunctional
import PaperLib.Probability.LevyProcess.JumpThinning
import PaperLib.Probability.LevyProcess.LevyMaximal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.NNRat.Encodable
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Small-Jump Supremum Control and Single-Scale Group-of-Jumps Coupling

Formalizes the small-time supremum control estimate (`eq:control-eta`) and the
single-scale coupling step (`eq:q-m` and conditional Fubini peel with `frozenExpFunc`)
from Section 3 (`prop:group`) of Martin Minchev, *"On a moment determinacy conjecture of Bertoin
and Yor"* (`arXiv:2607.00132`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.00132».exists_smallJump_bdd_pos`: small-time supremum control
  `P (sup_{0 ≤ s ≤ A₀} |η_s| ≤ K) > 0` (`eq:control-eta`).
* `Papers.«arxiv-2607.00132».scaleSubdensity_single_scale`: single-scale lower bound for
  `P {ω | expFunctional ξ ω ∈ A}` on `A ⊆ scaleInterval L a m`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_00132

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Nat NNReal NNRat Topology

section SmallJumpAndCoupling

/-- Small-time uniform control event (`eq:control-eta`): for any càdlàg Lévy process `ξ`,
jump threshold `a > 0`, and `K > 0`, there exists `A₀ > 0` such that
`{ω | ∀ s ∈ [0, A₀], |smallJumpPart ξ a s ω| ≤ K}` is measurable and has positive probability. -/
theorem exists_smallJump_bdd_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsLevyProcess P ξ) {a K : ℝ} (ha : 0 < a) (hK : 0 < K) :
    ∃ A₀ : ℝ, 0 < A₀ ∧
      MeasurableSet {ω | ∀ s ∈ Set.Icc (0 : ℝ) A₀, |smallJumpPart ξ a s ω| ≤ K} ∧
      0 < P {ω | ∀ s ∈ Set.Icc (0 : ℝ) A₀, |smallJumpPart ξ a s ω| ≤ K} := by
  have hprob := hξ.isProbabilityMeasure
  let A (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let E_rat (n : ℕ) : Set Ω :=
    (⋂ q : {q : ℚ≥0 // (q.1 : ℝ) ≤ A n},
      {ω | |smallJumpPart ξ a (q.1 : ℝ) ω| ≤ K}) ∩ {ω | |smallJumpPart ξ a (A n) ω| ≤ K}
  have hAn_pos (n : ℕ) : 0 < A n := by dsimp only [A]; positivity
  have hE_meas (n : ℕ) : MeasurableSet (E_rat n) := by
    refine MeasurableSet.inter (MeasurableSet.iInter fun q ↦ ?_) ?_
    · exact ((continuous_abs.measurable.comp
        (measurable_smallJumpPart hξ ha (NNRat.cast_nonneg q.1))) measurableSet_Iic)
    · exact ((continuous_abs.measurable.comp
        (measurable_smallJumpPart hξ ha (hAn_pos n).le)) measurableSet_Iic)
  have hE_eq (n : ℕ) :
      E_rat n = {ω | ∀ s ∈ Set.Icc (0 : ℝ) (A n), |smallJumpPart ξ a s ω| ≤ K} := by
    ext ω; refine ⟨fun hω s hs ↦ ?_, fun hω ↦ ?_⟩
    · rcases hs.2.eq_or_lt with rfl | hs_lt
      · exact hω.2
      · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        have hcont := continuousWithinAt_Ici_of_isCadlag
          (f := fun u ↦ smallJumpPart ξ a u ω) (isCadlag_smallJumpPart hξ ha ω) hs.1
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
        obtain ⟨q, hsq, hq_lt⟩ := exists_rat_btwn (lt_min hs_lt (lt_add_of_pos_right s hδ))
        have hq0 : 0 ≤ q := by exact_mod_cast (hs.1.trans hsq.le)
        let q' : ℚ≥0 := ⟨q, hq0⟩
        have hq'_le : (q' : ℝ) ≤ A n := (hq_lt.trans_le (min_le_left _ _)).le
        have hq'_mem : |smallJumpPart ξ a (q' : ℝ) ω| ≤ K :=
          (Set.mem_iInter.mp hω.1) ⟨q', hq'_le⟩
        have hsq' : s < (q' : ℝ) := hsq
        have hdist : dist (q' : ℝ) s < δ := by
          have hq'_lt_sd : (q' : ℝ) < s + δ := hq_lt.trans_le (min_le_right _ _)
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsq')]
          linarith
        have hdiff : |smallJumpPart ξ a (q' : ℝ) ω - smallJumpPart ξ a s ω| < ε :=
          Real.dist_eq .. ▸ hball (Set.mem_Ici.mpr hsq.le) hdist
        have htri : |smallJumpPart ξ a s ω| ≤
            |smallJumpPart ξ a (q' : ℝ) ω - smallJumpPart ξ a s ω| +
              |smallJumpPart ξ a (q' : ℝ) ω| := by
          calc |smallJumpPart ξ a s ω|
              = |smallJumpPart ξ a (q' : ℝ) ω -
                  (smallJumpPart ξ a (q' : ℝ) ω - smallJumpPart ξ a s ω)| := by ring_nf
            _ ≤ |smallJumpPart ξ a (q' : ℝ) ω| +
                  |smallJumpPart ξ a (q' : ℝ) ω - smallJumpPart ξ a s ω| := abs_sub _ _
            _ = _ := add_comm _ _
        linarith [hq'_mem]
    · exact ⟨Set.mem_iInter.mpr fun q ↦ hω (q.1 : ℝ) ⟨NNRat.cast_nonneg q.1, q.2⟩,
        hω (A n) ⟨(hAn_pos n).le, le_rfl⟩⟩
  have huniv : (⋃ n : ℕ, E_rat n) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hcont0 := continuousWithinAt_Ici_of_isCadlag
      (f := fun u ↦ smallJumpPart ξ a u ω) (isCadlag_smallJumpPart hξ ha ω) le_rfl
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont0 K hK
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    have hAn_lt : A n < δ := by simpa [A, one_div] using hn
    refine ⟨n, ?_⟩
    rw [hE_eq n]
    intro s hs
    have hdist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt hAn_lt
    have h0 : smallJumpPart ξ a 0 ω = 0 := smallJumpPart_zero hξ.zero_apply a ω
    have hlt := Real.dist_eq (smallJumpPart ξ a s ω) (smallJumpPart ξ a 0 ω) ▸ hball hs.1 hdist
    rw [h0, sub_zero] at hlt
    exact hlt.le
  have hne_zero : ¬ ∀ n : ℕ, P (E_rat n) = 0 := by
    intro hall
    have hnull : P (⋃ n : ℕ, E_rat n) = 0 := measure_iUnion_null hall
    rw [huniv, measure_univ] at hnull
    exact one_ne_zero hnull
  push Not at hne_zero
  obtain ⟨n₀, hn₀⟩ := hne_zero
  refine ⟨A n₀, hAn_pos n₀, hE_eq n₀ ▸ hE_meas n₀, pos_iff_ne_zero.mpr (hE_eq n₀ ▸ hn₀)⟩

private def spliceSeq (p : (Unit → ℝ≥0) × (ℕ → ℝ≥0)) : ℕ → ℝ≥0
  | 0 => p.1 ()
  | k + 1 => p.2 k

private lemma measurable_spliceSeq : Measurable spliceSeq := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  cases n with
  | zero => exact (measurable_pi_apply ()).comp measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

private lemma unitExpSeqLaw_eq_map_spliceSeq :
    let μ₀ := unitExpSeqLaw.map (fun w (_ : Unit) ↦ w 0)
    unitExpSeqLaw = (μ₀.prod unitExpSeqLaw).map spliceSeq := by
  have _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hdisj : Disjoint (Set.range (fun _ : Unit ↦ (0 : ℕ))) (Set.range Nat.succ) :=
    Set.disjoint_left.mpr fun _ ⟨_, hx⟩ ⟨k, hk⟩ ↦ Nat.succ_ne_zero k (hk.trans hx.symm)
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp
    (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1) Nat.succ_injective hdisj
  rw [← unitExpSeqLaw_def] at hpair
  change unitExpSeqLaw = ((unitExpSeqLaw.map (fun w (_ : Unit) ↦ w 0)).prod
    unitExpSeqLaw).map spliceSeq
  rw [← hpair, Measure.map_map measurable_spliceSeq]
  · have hid :
        spliceSeq ∘ (fun w : ℕ → ℝ≥0 ↦ (fun _ : Unit ↦ w 0, fun k ↦ w (k + 1))) = id := by
      ext w n; cases n <;> rfl
    rw [hid, Measure.map_id]
  · exact (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply 0).prodMk
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))

private lemma unitExpSeqLaw_map_shift :
    unitExpSeqLaw.map (fun w k ↦ w (k + 1)) = unitExpSeqLaw := by
  have _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hdisj : Disjoint (Set.range (fun _ : Unit ↦ (0 : ℕ))) (Set.range Nat.succ) :=
    Set.disjoint_left.mpr fun _ ⟨_, hx⟩ ⟨k, hk⟩ ↦ Nat.succ_ne_zero k (hk.trans hx.symm)
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp
    (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1) Nat.succ_injective hdisj
  rw [← unitExpSeqLaw_def] at hpair
  have hm_pair : Measurable (fun w : ℕ → ℝ≥0 ↦ (fun _ : Unit ↦ w 0, fun k ↦ w (k + 1))) :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply 0).prodMk
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
  have hm0 : Measurable (fun w : ℕ → ℝ≥0 ↦ fun _ : Unit ↦ w 0) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply 0
  have _ : IsProbabilityMeasure (unitExpSeqLaw.map (fun w (_ : Unit) ↦ w 0)) :=
    (Measure.isProbabilityMeasure_map_iff hm0.aemeasurable).mpr inferInstance
  calc unitExpSeqLaw.map (fun w k ↦ w (k + 1))
      = (unitExpSeqLaw.map (fun w ↦ (fun _ : Unit ↦ w 0, fun k ↦ w (k + 1)))).map Prod.snd := by
        rw [Measure.map_map measurable_snd hm_pair]; rfl
    _ = ((unitExpSeqLaw.map (fun w (_ : Unit) ↦ w 0)).prod unitExpSeqLaw).map Prod.snd := by
        rw [hpair]
    _ = unitExpSeqLaw := by simp [Measure.map_snd_prod]

private lemma measurableSet_pos_and_div :
    MeasurableSet {w' : ℕ → ℝ≥0 |
      (∀ j : ℕ, 0 < w' j) ∧ Tendsto (fun n ↦ ∑ j ∈ Finset.range n, w' j) atTop atTop} := by
  have hm_pos : MeasurableSet {w' : ℕ → ℝ≥0 | ∀ j : ℕ, 0 < w' j} := by
    rw [show {w' : ℕ → ℝ≥0 | ∀ j : ℕ, 0 < w' j} = ⋂ j : ℕ, {w' | 0 < w' j} by ext; simp]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (measurable_pi_apply j)
  have heq_div :
      {w' : ℕ → ℝ≥0 | Tendsto (fun n ↦ ∑ j ∈ Finset.range n, w' j) atTop atTop} =
        ⋂ M : ℕ, ⋃ n : ℕ, {w' : ℕ → ℝ≥0 | (M : ℝ≥0) ≤ ∑ j ∈ Finset.range n, w' j} := by
    ext w'; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    refine ⟨fun htend M ↦ ?_, fun hall ↦ tendsto_atTop.mpr fun b ↦ ?_⟩
    · obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend (M : ℝ≥0)).exists
      exact ⟨n, hn⟩
    · obtain ⟨M, hM⟩ := exists_nat_ge b
      obtain ⟨n₀, hn₀⟩ := hall M
      refine eventually_atTop.mpr ⟨n₀, fun n hn ↦ hM.trans (hn₀.trans ?_)⟩
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hn)
  have hm_div :
      MeasurableSet {w' : ℕ → ℝ≥0 | Tendsto (fun n ↦ ∑ j ∈ Finset.range n, w' j) atTop atTop} := by
    rw [heq_div]
    refine MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun n ↦ ?_
    exact measurableSet_le measurable_const
      (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  exact hm_pos.inter hm_div

private lemma unitExpSeqLaw_shift_tail_ge {r : ℝ≥0} (hr : 0 < r) {m : ℕ} (hm : 1 ≤ m)
    {δℓ T : ℝ} (hδℓ : 0 ≤ δℓ) (hT : 0 ≤ T) :
    ENNReal.ofReal (Real.exp (-((r : ℝ) * δℓ)) * ((r : ℝ) * δℓ) ^ (m - 1) /
        ((m - 1 : ℕ).factorial : ℝ)) * ENNReal.ofReal (Real.exp (-(r : ℝ) * T)) ≤
      unitExpSeqLaw {w' : ℕ → ℝ≥0 |
        (∀ j : ℕ, 0 < w' j) ∧ Tendsto (fun n ↦ ∑ j ∈ Finset.range n, w' j) atTop atTop ∧
        ∑ i ∈ Finset.range (m - 1), (w' i : ℝ) / (r : ℝ) ≤ δℓ ∧
        T < (w' (m - 1) : ℝ) / (r : ℝ)} := by
  have _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  let E_good : Set (ℕ → ℝ≥0) := {w' | (∀ j : ℕ, 0 < w' j) ∧
    Tendsto (fun n ↦ ∑ j ∈ Finset.range n, w' j) atTop atTop}
  let E_sum : Set (ℕ → ℝ≥0) := {w' | ∑ i ∈ Finset.range (m - 1), (w' i : ℝ) / (r : ℝ) ≤ δℓ}
  let E_gt : Set (ℕ → ℝ≥0) := {w' | T < (w' (m - 1) : ℝ) / (r : ℝ)}
  have hE_sum_m : MeasurableSet E_sum :=
    measurableSet_le (Finset.measurable_sum _ fun i _ ↦
      (NNReal.continuous_coe.measurable.comp (measurable_pi_apply i)).div_const _) measurable_const
  have hE_gt_m : MeasurableSet E_gt :=
    measurableSet_lt measurable_const
      ((NNReal.continuous_coe.measurable.comp (measurable_pi_apply (m - 1))).div_const _)
  let S₁ : Set ℕ := {i : ℕ | i < m - 1}
  let S₂ : Set ℕ := {m - 1}
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun i hi1 hi2 ↦ by
    simp only [S₁, S₂, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hi1 hi2; omega
  let f₁ (g : S₁ → ℝ≥0) : ℝ :=
    ∑ i ∈ (Finset.range (m - 1)).attach, ((g ⟨i.1, Finset.mem_range.mp i.2⟩ : ℝ≥0) : ℝ) / (r : ℝ)
  let f₂ (g : S₂ → ℝ≥0) : ℝ := ((g ⟨m - 1, rfl⟩ : ℝ≥0) : ℝ) / (r : ℝ)
  have hf₁ : Measurable f₁ := Finset.measurable_sum _ fun i _ ↦
    (NNReal.continuous_coe.measurable.comp
      (measurable_pi_apply (⟨i.1, Finset.mem_range.mp i.2⟩ : S₁))).div_const _
  have hf₂ : Measurable f₂ :=
    (NNReal.continuous_coe.measurable.comp (measurable_pi_apply (⟨m - 1, rfl⟩ : S₂))).div_const _
  have hind : IndepFun (fun w' ↦ ∑ i ∈ Finset.range (m - 1), (w' i : ℝ) / (r : ℝ))
      (fun w' ↦ (w' (m - 1) : ℝ) / (r : ℝ)) unitExpSeqLaw := by
    have hdom := (TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1) hdisj).comp hf₁ hf₂
    rw [← unitExpSeqLaw_def] at hdom
    refine hdom.congr (ae_of_all _ fun w' ↦ ?_) (ae_of_all _ fun w' ↦ ?_)
    · simp only [Function.comp_def, f₁, Set.domRestrict_apply]
      exact Finset.sum_attach (Finset.range (m - 1)) fun i ↦ (w' i : ℝ) / (r : ℝ)
    · rfl
  have hprod_eq : unitExpSeqLaw (E_sum ∩ E_gt) = unitExpSeqLaw E_sum * unitExpSeqLaw E_gt := by
    change unitExpSeqLaw ((fun w' ↦ ∑ i ∈ Finset.range (m - 1), (w' i : ℝ) / (r : ℝ)) ⁻¹'
        Set.Iic δℓ ∩ (fun w' ↦ (w' (m - 1) : ℝ) / (r : ℝ)) ⁻¹' Set.Ioi T) =
      unitExpSeqLaw ((fun w' ↦ ∑ i ∈ Finset.range (m - 1), (w' i : ℝ) / (r : ℝ)) ⁻¹'
        Set.Iic δℓ) *
      unitExpSeqLaw ((fun w' ↦ (w' (m - 1) : ℝ) / (r : ℝ)) ⁻¹' Set.Ioi T)
    exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) _ _ measurableSet_Iic
      measurableSet_Ioi
  have hsum_ge : ENNReal.ofReal (Real.exp (-((r : ℝ) * δℓ)) * ((r : ℝ) * δℓ) ^ (m - 1) /
      ((m - 1 : ℕ).factorial : ℝ)) ≤ unitExpSeqLaw E_sum := by
    have hmap_sum : unitExpSeqLaw E_sum =
        unitExpSeqLaw {w | ∑ j ∈ Finset.Ico 1 m, canonicalInterarrival r j w ≤ δℓ} := by
      have hm_sh : Measurable (fun (w : ℕ → ℝ≥0) (k : ℕ) ↦ w (k + 1)) :=
        measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)
      have hpre : (fun (w : ℕ → ℝ≥0) (k : ℕ) ↦ w (k + 1)) ⁻¹' E_sum =
          {w | ∑ j ∈ Finset.Ico 1 m, canonicalInterarrival r j w ≤ δℓ} := by
        ext w; simp only [Set.mem_preimage, E_sum, Set.mem_ofPred_eq]
        have hsum_eq : (∑ i ∈ Finset.range (m - 1), (w (i + 1) : ℝ) / (r : ℝ)) =
            ∑ j ∈ Finset.Ico 1 m, canonicalInterarrival r j w := by
          rw [Finset.sum_Ico_eq_sum_range]
          exact Finset.sum_congr rfl fun i _ ↦ by
            simp [canonicalInterarrival_def, add_comm]
        rw [hsum_eq]
      conv_lhs => rw [← unitExpSeqLaw_map_shift, Measure.map_apply hm_sh hE_sum_m, hpre]
    rw [hmap_sum]
    exact unitExpSeqLaw_sum_interarrival_Ico_le hr hm hδℓ
  have hgt_eq : unitExpSeqLaw E_gt = ENNReal.ofReal (Real.exp (-(r : ℝ) * T)) := by
    have hm_sh : Measurable (fun (w : ℕ → ℝ≥0) (k : ℕ) ↦ w (k + 1)) :=
      measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)
    have hpre : (fun (w : ℕ → ℝ≥0) (k : ℕ) ↦ w (k + 1)) ⁻¹' E_gt =
        {w | T < canonicalInterarrival r m w} := by
      ext w; simp only [Set.mem_preimage, E_gt, Set.mem_ofPred_eq, canonicalInterarrival_def,
        Nat.sub_add_cancel hm]
    rw [← unitExpSeqLaw_map_shift, Measure.map_apply hm_sh hE_gt_m, hpre]
    exact unitExpSeqLaw_interarrival_gt hr m hT
  have htarget_eq : unitExpSeqLaw (E_good ∩ (E_sum ∩ E_gt)) = unitExpSeqLaw (E_sum ∩ E_gt) := by
    refine le_antisymm (measure_mono Set.inter_subset_right) ?_
    have hdiff_sub : (E_sum ∩ E_gt) \ (E_good ∩ (E_sum ∩ E_gt)) ⊆ E_goodᶜ :=
      fun _ ⟨h1, h2⟩ h3 ↦ h2 ⟨h3, h1⟩
    have hsub_u : E_sum ∩ E_gt ⊆
        (E_good ∩ (E_sum ∩ E_gt)) ∪ ((E_sum ∩ E_gt) \ (E_good ∩ (E_sum ∩ E_gt))) :=
      fun x hx ↦ by
        by_cases hx' : x ∈ E_good
        · exact Or.inl ⟨hx', hx⟩
        · exact Or.inr ⟨hx, fun h ↦ hx' h.1⟩
    have hnull : unitExpSeqLaw ((E_sum ∩ E_gt) \ (E_good ∩ (E_sum ∩ E_gt))) = 0 :=
      measure_mono_null hdiff_sub
        (ae_iff.mp (ae_pos_unitExpSeqLaw.and ae_tendsto_sum_unitExpSeqLaw))
    calc unitExpSeqLaw (E_sum ∩ E_gt)
        ≤ unitExpSeqLaw (E_good ∩ (E_sum ∩ E_gt) ∪
            ((E_sum ∩ E_gt) \ (E_good ∩ (E_sum ∩ E_gt)))) := measure_mono hsub_u
      _ ≤ unitExpSeqLaw (E_good ∩ (E_sum ∩ E_gt)) +
            unitExpSeqLaw ((E_sum ∩ E_gt) \ (E_good ∩ (E_sum ∩ E_gt))) := measure_union_le _ _
      _ = unitExpSeqLaw (E_good ∩ (E_sum ∩ E_gt)) := by rw [hnull, add_zero]
  have hgoal_eq : {w' : ℕ → ℝ≥0 |
      (∀ j : ℕ, 0 < w' j) ∧ Tendsto (fun n ↦ ∑ j ∈ Finset.range n, w' j) atTop atTop ∧
      ∑ i ∈ Finset.range (m - 1), (w' i : ℝ) / (r : ℝ) ≤ δℓ ∧
      T < (w' (m - 1) : ℝ) / (r : ℝ)} = E_good ∩ (E_sum ∩ E_gt) := by
    ext w'; simp [E_good, E_sum, E_gt, and_assoc]
  rw [hgoal_eq, htarget_eq, hprod_eq, hgt_eq]
  exact mul_le_mul_of_nonneg_right hsum_ge bot_le

end SmallJumpAndCoupling

section SingleScale

/-- Single-scale submeasure lower bound on `A ⊆ scaleInterval L a m` (`prop:group`): combines the
small-jump control event `E_eta`, future functional control `{I' ≤ M}`, the canonical Poisson
inter-arrival density on `[r₀ ℓ_m, r₁ ℓ_m]` (`eq:q-m`), and the preimage Lebesgue measure
bound `eq:preimage`. -/
theorem scaleSubdensity_single_scale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsStandingLevy P ξ)
    {a K r₀ δ r₁ R M L A₀ : ℝ} (ha : 0 < a) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (hr₁ : 0 < r₁) (hrr : r₀ ≤ r₁) (hR : R = r₁ + δ) (hM : 0 < M) (hL : 0 < L)
    (hc1 : Real.exp K * (r₀ + δ) < 1 / 4) (hc2 : Real.exp K * M ≤ L / 8)
    (hc4 : Real.exp a < Real.exp (-K) * r₁)
    (hνa_pos : 0 < hξ.isLevyProcess.realLevyTriplet.levyMeasure (Set.Ici a))
    (hE_eta_meas : MeasurableSet {ω | ∀ s ∈ Set.Icc (0 : ℝ) A₀, |smallJumpPart ξ a s ω| ≤ K})
    {m : ℕ} (hm : 1 ≤ m) (hmA : R * scaleLevel L a m ≤ A₀)
    (hc3 : Real.exp (-a * (m : ℝ)) * (Real.exp K * R) < 1 / 4)
    {A : Set ℝ} (hAm : MeasurableSet A) (hA : A ⊆ scaleInterval L a m) :
    let r := (hξ.isLevyProcess.realLevyTriplet.levyMeasure (Set.Ici a)).toNNReal
    let p₀ := P {ω | ∀ s ∈ Set.Icc (0 : ℝ) A₀, |smallJumpPart ξ a s ω| ≤ K}
    let pM := P {ω | expFunctional ξ ω ≤ M}
    let ℓ := scaleLevel L a m
    p₀ * pM * (ENNReal.ofReal ((r : ℝ) * Real.exp (-(r : ℝ) * (r₁ * ℓ))) *
      (ENNReal.ofReal (Real.exp (-((r : ℝ) * (δ * ℓ))) * ((r : ℝ) * (δ * ℓ)) ^ (m - 1) /
        ((m - 1 : ℕ).factorial : ℝ)) * ENNReal.ofReal (Real.exp (-(r : ℝ) * (R * ℓ)))) *
      ENNReal.ofReal (Real.exp (-K) * (m : ℝ)⁻¹)) * volume A ≤ P {ω | expFunctional ξ ω ∈ A} := by
  have hprob := hξ.isProbabilityMeasure
  let ν := hξ.isLevyProcess.realLevyTriplet.levyMeasure
  let νa := ν.restrict (Set.Ici a)
  let r : ℝ≥0 := (ν (Set.Ici a)).toNNReal
  let Q : Measure ℝ := ProbabilityTheory.cond νa Set.univ
  have hfin_νa :=
    isFiniteMeasure_levy_restrict_Ici hξ.isLevyProcess.realLevyTriplet.isLevyMeasure ha
  have hνa_ne_top : ν (Set.Ici a) ≠ ∞ := by
    have : νa Set.univ ≠ ∞ := measure_ne_top νa Set.univ
    rwa [Measure.restrict_apply_univ] at this
  have hr_pos : 0 < r := ENNReal.toNNReal_pos hνa_pos.ne' hνa_ne_top
  have hνa_pos' : νa Set.univ ≠ 0 := by simpa [νa, Measure.restrict_apply_univ] using hνa_pos.ne'
  have _ : IsProbabilityMeasure Q := cond_isProbabilityMeasure hνa_pos'
  have _ : IsProbabilityMeasure (canonicalCompoundPoissonLaw Q) := inferInstance
  have _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  let ℓ := scaleLevel L a m
  let T := R * ℓ
  have hℓ : 0 < ℓ := scaleLevel_pos hL a m
  have hT : 0 < T := mul_pos (by linarith) hℓ
  let ι := {q : ℚ≥0 // q ≤ 1}
  let τ : ι → Set.Icc (0 : ℝ) T := fun q ↦ ⟨(q.1 : ℝ) * T,
    ⟨mul_nonneg (NNRat.cast_nonneg q.1) hT.le, mul_le_of_le_one_left hT.le (by exact_mod_cast q.2)⟩⟩
  let Φ (p : ((ι → ℝ) × (ι → ℝ)) × ℝ) : ℝ :=
    cadlagIntervalExpIntegral T (fun q ↦ p.1.1 q + p.1.2 q) +
      Real.exp (-(p.1.1 (⟨1, le_rfl⟩ : ι) + p.1.2 (⟨1, le_rfl⟩ : ι))) * p.2
  have hΦm : Measurable Φ := by
    have hm1 : Measurable (fun p : ((ι → ℝ) × (ι → ℝ)) × ℝ ↦ fun q : ι ↦ p.1.1 q + p.1.2 q) :=
      measurable_pi_iff.mpr fun q ↦
        ((measurable_pi_apply q).comp (measurable_fst.comp measurable_fst)).add
          ((measurable_pi_apply q).comp (measurable_snd.comp measurable_fst))
    have hm2 : Measurable (fun p : ((ι → ℝ) × (ι → ℝ)) × ℝ ↦
        Real.exp (-(p.1.1 (⟨1, le_rfl⟩ : ι) + p.1.2 (⟨1, le_rfl⟩ : ι))) * p.2) :=
      (Real.continuous_exp.measurable.comp
        (((measurable_pi_apply (⟨1, le_rfl⟩ : ι)).comp (measurable_fst.comp measurable_fst)).add
          ((measurable_pi_apply (⟨1, le_rfl⟩ : ι)).comp
            (measurable_snd.comp measurable_fst))).neg).mul
        measurable_snd
    exact ((measurable_cadlagIntervalExpIntegral T).comp hm1).add hm2
  let X_lhs (ω : Ω) : ((ι → ℝ) × (ι → ℝ)) × ℝ :=
    ((fun q ↦ smallJumpPart ξ a (τ q).1 ω, fun q ↦ largeJumpPart (ξ · ω) a (τ q).1),
      expFunctional (fun u ω ↦ ξ (T + u) ω - ξ T ω) ω)
  let X_rhs (p : Ω × ((ℕ → ℝ≥0) × (ℕ → ℝ)) × Ω) : ((ι → ℝ) × (ι → ℝ)) × ℝ :=
    ((fun q ↦ smallJumpPart ξ a (τ q).1 p.1, fun q ↦ canonicalCompoundPoisson r (τ q).1 p.2.1),
      expFunctional ξ p.2.2)
  have hX_lhs_m : Measurable X_lhs :=
    ((measurable_pi_iff.mpr fun q ↦ measurable_smallJumpPart hξ.isLevyProcess ha (τ q).2.1).prodMk
      (measurable_pi_iff.mpr fun q ↦ measurable_largeJumpPart hξ.isLevyProcess ha (τ q).1)).prodMk
      (measurable_expFunctional (hξ.isLevyProcess.shift hT.le))
  have hX_rhs_m : Measurable X_rhs :=
    ((measurable_pi_iff.mpr fun q ↦
        (measurable_smallJumpPart hξ.isLevyProcess ha (τ q).2.1).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun q ↦
        (measurable_canonicalCompoundPoisson r (τ q).1).comp
          (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_expFunctional hξ.isLevyProcess).comp (measurable_snd.comp measurable_snd))
  have hid := identDistrib_smallJump_largeJump_expFunctional_future hξ.isLevyProcess ha hνa_pos
    hT.le τ
  have hae_eq : ∀ᵐ ω ∂P, expFunctional ξ ω = Φ (X_lhs ω) := by
    filter_upwards [ae_integrableOn_exp_neg_Ioi hξ.isLevyProcess hξ.integrable_one
      hξ.mean_one_pos] with ω hω
    rw [expFunctional_eq_intervalIntegral_add_tail hω hT.le, expFunctionalTail_eq_exp_neg_mul]
    have hcad : IsCadlag (fun s : ℝ≥0 ↦ smallJumpPart ξ a (s : ℝ) ω +
        largeJumpPart (ξ · ω) a (s : ℝ)) :=
      (isCadlag_smallJumpPart hξ.isLevyProcess ha ω).continuous_comp₂
        (isCadlag_largeJumpPart (hξ.isLevyProcess.isCadlag ω) ha) continuous_add
    have hsum_eq (s : ℝ) : ξ s ω = smallJumpPart ξ a s ω + largeJumpPart (ξ · ω) a s := by
      rw [smallJumpPart_def]; ring
    have hint_eq := cadlagIntervalExpIntegral_eq_intervalIntegral
      (f := fun s ↦ smallJumpPart ξ a s ω + largeJumpPart (ξ · ω) a s) hT hcad
    have hτ1 : (τ ⟨1, le_rfl⟩).1 = T := by simp [τ]
    simp only [Φ, X_lhs]
    rw [hτ1, ← hsum_eq T]
    congr 1
    calc ∫ t in (0 : ℝ)..T, Real.exp (-ξ t ω)
        = ∫ t in (0 : ℝ)..T, Real.exp (-(smallJumpPart ξ a t ω +
            largeJumpPart (ξ · ω) a t)) := by
          refine intervalIntegral.integral_congr fun t _ ↦ by rw [hsum_eq t]
      _ = cadlagIntervalExpIntegral T (fun q : ι ↦
            smallJumpPart ξ a ((q.1 : ℝ) * T) ω +
              largeJumpPart (ξ · ω) a ((q.1 : ℝ) * T)) := hint_eq.symm
  let μ_prod := P.prod ((canonicalCompoundPoissonLaw Q).prod P)
  let G : Set (Ω × ((ℕ → ℝ≥0) × (ℕ → ℝ)) × Ω) := (Φ ∘ X_rhs) ⁻¹' A
  have hG_meas : MeasurableSet G := (hΦm.comp hX_rhs_m) hAm
  have hP_eq : P {ω | expFunctional ξ ω ∈ A} = μ_prod G := by
    have h1 : P {ω | expFunctional ξ ω ∈ A} = P ((Φ ∘ X_lhs) ⁻¹' A) := by
      refine measure_congr (Filter.Eventually.mono hae_eq fun ω hω ↦ ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_def, hω]
    have hid_comp := hid.comp hΦm
    have h2 : P ((Φ ∘ X_lhs) ⁻¹' A) = μ_prod G := by
      rw [← Measure.map_apply (hΦm.comp hX_lhs_m) hAm, hid_comp.map_eq,
        Measure.map_apply (hΦm.comp hX_rhs_m) hAm]
    exact h1.trans h2
  let E_eta : Set Ω := {ω | ∀ s ∈ Set.Icc (0 : ℝ) A₀, |smallJumpPart ξ a s ω| ≤ K}
  let E_fut : Set Ω := {ω | expFunctional ξ ω ≤ M}
  let E_jump : Set (ℕ → ℝ) := {z₂ | ∀ k : ℕ, a ≤ z₂ k}
  let E_tail : Set (ℕ → ℝ≥0) := {w' | (∀ j : ℕ, 0 < w' j) ∧
    Tendsto (fun n ↦ ∑ j ∈ Finset.range n, w' j) atTop atTop ∧
    ∑ i ∈ Finset.range (m - 1), (w' i : ℝ) / (r : ℝ) ≤ δ * ℓ ∧
    T < (w' (m - 1) : ℝ) / (r : ℝ)}
  have hE_fut_m : MeasurableSet E_fut :=
    (measurable_expFunctional hξ.isLevyProcess) measurableSet_Iic
  have hE_jump_m : MeasurableSet E_jump := by
    rw [show E_jump = ⋂ k : ℕ, {z₂ : ℕ → ℝ | a ≤ z₂ k} by ext x; simp [E_jump]]
    exact MeasurableSet.iInter fun k ↦ measurableSet_le measurable_const (measurable_pi_apply k)
  have hE_jump_eq : (Measure.infinitePi fun _ : ℕ ↦ Q) E_jump = 1 := by
    have hQ_iio : Q (Set.Iio a) = 0 := by
      simp only [Q, ProbabilityTheory.cond, smul_apply, smul_eq_mul, νa, Measure.restrict_univ,
        Measure.restrict_apply measurableSet_Iio]
      have hinter : Set.Iio a ∩ Set.Ici a = ∅ := by ext x; simp
      rw [hinter, measure_empty, mul_zero]
    have hae_k : ∀ᵐ z₂ ∂(Measure.infinitePi fun _ : ℕ ↦ Q), z₂ ∈ E_jump := by
      change ∀ᵐ z₂ ∂(Measure.infinitePi fun _ : ℕ ↦ Q), ∀ k : ℕ, a ≤ z₂ k
      rw [ae_all_iff]; intro k
      refine ae_iff.mpr ?_
      rw [show {z₂ : ℕ → ℝ | ¬ a ≤ z₂ k} = (fun z₂ : ℕ → ℝ ↦ z₂ k) ⁻¹' Set.Iio a by ext; simp,
        ← Measure.map_apply (measurable_pi_apply k) measurableSet_Iio,
        Measure.infinitePi_map_eval, hQ_iio]
    exact (mem_ae_iff_prob_eq_one hE_jump_m).mp hae_k
  have hE_tail_m : MeasurableSet E_tail := by
    have hm1 : MeasurableSet {w' : ℕ → ℝ≥0 | ∑ i ∈ Finset.range (m - 1),
        (w' i : ℝ) / (r : ℝ) ≤ δ * ℓ} :=
      measurableSet_le (Finset.measurable_sum _ fun i _ ↦
        (NNReal.continuous_coe.measurable.comp (measurable_pi_apply i)).div_const _)
        measurable_const
    have hm2 : MeasurableSet {w' : ℕ → ℝ≥0 | T < (w' (m - 1) : ℝ) / (r : ℝ)} :=
      measurableSet_lt measurable_const
        ((NNReal.continuous_coe.measurable.comp (measurable_pi_apply (m - 1))).div_const _)
    rw [show E_tail = ({w' : ℕ → ℝ≥0 | (∀ j : ℕ, 0 < w' j) ∧
        Tendsto (fun n ↦ ∑ j ∈ Finset.range n, w' j) atTop atTop}) ∩
        ({w' : ℕ → ℝ≥0 | ∑ i ∈ Finset.range (m - 1), (w' i : ℝ) / (r : ℝ) ≤ δ * ℓ} ∩
          {w' : ℕ → ℝ≥0 | T < (w' (m - 1) : ℝ) / (r : ℝ)}) by ext; simp [E_tail, and_assoc]]
    exact measurableSet_pos_and_div.inter (hm1.inter hm2)
  have htail_ge := unitExpSeqLaw_shift_tail_ge hr_pos hm (mul_nonneg hδ.le hℓ.le) hT.le
  let c_tail := ENNReal.ofReal (Real.exp (-((r : ℝ) * (δ * ℓ))) * ((r : ℝ) * (δ * ℓ)) ^ (m - 1) /
      ((m - 1 : ℕ).factorial : ℝ)) * ENNReal.ofReal (Real.exp (-(r : ℝ) * T))
  let c_u := ENNReal.ofReal ((r : ℝ) * Real.exp (-(r : ℝ) * (r₁ * ℓ))) *
      ENNReal.ofReal (Real.exp (-K) * (m : ℝ)⁻¹) * volume A
  have hinner_u (ω₁ : Ω) (hω₁ : ω₁ ∈ E_eta) (ω₂ : Ω) (hω₂ : ω₂ ∈ E_fut)
      (z₂ : ℕ → ℝ) (hz₂ : z₂ ∈ E_jump) (w' : ℕ → ℝ≥0) (hw' : w' ∈ E_tail) :
      c_u ≤ (unitExpSeqLaw.map (fun w (_ : Unit) ↦ w 0))
        {u : Unit → ℝ≥0 | (ω₁, (spliceSeq (u, w'), z₂), ω₂) ∈ G} := by
    let η : ℝ → ℝ := fun s ↦ smallJumpPart ξ a s ω₁
    let σ : Fin m → ℝ := fun j ↦ ∑ i ∈ Finset.range j.1, (w' i : ℝ) / (r : ℝ)
    let z : Fin m → ℝ := fun j ↦ z₂ j.1
    let I' : ℝ := expFunctional ξ ω₂
    let B : Set ℝ := {t ∈ Set.Icc (r₀ * ℓ) (r₁ * ℓ) | frozenExpFunc T η m σ z I' t ∈ A}
    have hη_meas : AEStronglyMeasurable (fun s ↦ Real.exp (-η s))
        (volume.restrict (Set.Ioc 0 T)) :=
      (aestronglyMeasurable_exp_neg_Ioi
        (isCadlag_smallJumpPart hξ.isLevyProcess ha ω₁)).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)
    have hη_bdd : ∀ s ∈ Set.Icc 0 T, |η s| ≤ K := fun s hs ↦ hω₁ s ⟨hs.1, hs.2.trans hmA⟩
    have hσ_bdd : ∀ j : Fin m, 0 ≤ σ j ∧ σ j ≤ δ * ℓ := fun j ↦ by
      refine ⟨Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_pred_of_lt j.2))
        (fun _ _ _ ↦ by positivity)).trans hw'.2.2.1
    have hz_ge : ∀ j : Fin m, a ≤ z j := fun j ↦ hz₂ j.1
    have hI0 : 0 ≤ I' := expFunctional_nonneg ξ ω₂
    have hIM : I' ≤ M := hω₂
    have hF_mono : Monotone (frozenExpFunc T η m σ z I') :=
      frozenExpFunc_mono hT.le hη_meas hη_bdd σ (fun j ↦ ha.le.trans (hz_ge j)) I'
    have hBm : MeasurableSet B :=
      measurableSet_Icc.inter (hF_mono.measurable hAm)
    have hpre_sub : {u : Unit → ℝ≥0 | (u () : ℝ) / (r : ℝ) ∈ B} ⊆
        {u : Unit → ℝ≥0 | (ω₁, (spliceSeq (u, w'), z₂), ω₂) ∈ G} := by
      intro u hu
      have hu_Icc : (u () : ℝ) / (r : ℝ) ∈ Set.Icc (r₀ * ℓ) (r₁ * ℓ) := hu.1
      have hu_F : frozenExpFunc T η m σ z I' ((u () : ℝ) / (r : ℝ)) ∈ A := hu.2
      have hu_pos : 0 < u () := by
        have hpos_r : (0 : ℝ) < (u () : ℝ) / (r : ℝ) := (mul_pos hr₀ hℓ).trans_le hu_Icc.1
        rw [lt_div_iff₀ (NNReal.coe_pos.mpr hr_pos), zero_mul] at hpos_r
        exact NNReal.coe_pos.mp hpos_r
      let w : ℕ → ℝ≥0 := spliceSeq (u, w')
      have hw_pos : ∀ j : ℕ, 0 < w j := fun j ↦ by
        cases j with
        | zero => exact hu_pos
        | succ k => exact hw'.1 k
      have hw_tend : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, w j) atTop atTop := by
        have hshift : ∀ n : ℕ, 1 ≤ n →
            ∑ k ∈ Finset.range (n - 1), w' k ≤ ∑ j ∈ Finset.range n, w j := by
          intro n hn
          conv_rhs => rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hn]
          have hsum_eq : ∑ j ∈ Finset.Ico 1 n, w j = ∑ k ∈ Finset.range (n - 1), w' k := by
            rw [Finset.sum_Ico_eq_sum_range]
            exact Finset.sum_congr rfl fun k _ ↦ by simp [w, spliceSeq, add_comm]
          rw [hsum_eq]; exact le_add_of_nonneg_left zero_le
        exact tendsto_atTop_atTop.mpr fun b ↦ by
          obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hw'.2.1 b)
          exact ⟨N + 1, fun n hn ↦ (hN (n - 1) (by omega)).trans (hshift n (by omega))⟩
      have hT_le : canonicalJumpTime r (m - 1) w ≤ T := by
        rw [canonicalJumpTime_def, Nat.sub_add_cancel hm, ← Nat.Ico_zero_eq_range,
          Finset.sum_eq_sum_Ico_succ_bot hm, Finset.sum_Ico_eq_sum_range]
        have h0_eq : canonicalInterarrival r 0 w = (u () : ℝ) / (r : ℝ) :=
          canonicalInterarrival_def r 0 w
        have hsum_eq : ∑ k ∈ Finset.range (m - 1), canonicalInterarrival r (1 + k) w =
            ∑ i ∈ Finset.range (m - 1), (w' i : ℝ) / (r : ℝ) :=
          Finset.sum_congr rfl fun k _ ↦ by
            simp [canonicalInterarrival_def, w, spliceSeq, add_comm]
        rw [h0_eq, hsum_eq]
        calc (u () : ℝ) / (r : ℝ) + ∑ i ∈ Finset.range (m - 1), (w' i : ℝ) / (r : ℝ)
            ≤ r₁ * ℓ + δ * ℓ := add_le_add hu_Icc.2 hw'.2.2.1
          _ = T := by dsimp only [T]; rw [hR]; ring
      have hT_lt : T < canonicalJumpTime r m w := by
        rw [canonicalJumpTime_def, Finset.sum_range_succ]
        have h0_nonneg : 0 ≤ ∑ j ∈ Finset.range m, canonicalInterarrival r j w :=
          Finset.sum_nonneg fun j _ ↦ by
            rw [canonicalInterarrival_def]; exact div_nonneg (w j).coe_nonneg r.coe_nonneg
        have hm_eq : canonicalInterarrival r m w = (w' (m - 1) : ℝ) / (r : ℝ) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          simp [canonicalInterarrival_def, w, spliceSeq]
        linarith [hw'.2.2.2]
      obtain ⟨hsel, hsel_T⟩ :=
        canonicalCompoundPoisson_eq_sum_of_selectedJumps hr_pos hw_pos hw_tend
          hm hT.le hT_le hT_lt z₂
      have hΦ_eq :
          Φ (X_rhs (ω₁, (w, z₂), ω₂)) = frozenExpFunc T η m σ z I' ((u () : ℝ) / (r : ℝ)) := by
        have hcad : IsCadlag (fun s : ℝ≥0 ↦ smallJumpPart ξ a (s : ℝ) ω₁ +
            canonicalCompoundPoisson r (s : ℝ) (w, z₂)) :=
          (isCadlag_smallJumpPart hξ.isLevyProcess ha ω₁).continuous_comp₂
            (isCadlag_canonicalCompoundPoisson r (w, z₂)) continuous_add
        have hint_eq := cadlagIntervalExpIntegral_eq_intervalIntegral
          (f := fun s ↦ smallJumpPart ξ a s ω₁ + canonicalCompoundPoisson r s (w, z₂)) hT hcad
        have hτ1 : (τ ⟨1, le_rfl⟩).1 = T := by simp [τ]
        have hL_eq : ∀ s ∈ Set.Icc 0 T,
            canonicalCompoundPoisson r s (w, z₂) =
              frozenJumpPart m σ z ((u () : ℝ) / (r : ℝ)) s := by
          intro s hs
          rw [hsel s hs, frozenJumpPart_def, Finset.sum_fin_eq_sum_range]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have h0 : canonicalInterarrival r 0 w = (u () : ℝ) / (r : ℝ) :=
            canonicalInterarrival_def r 0 w
          have hj_lt : j < m := Finset.mem_range.mp hj
          have hσ_eq : ∑ i ∈ Finset.Ico 1 (j + 1), canonicalInterarrival r i w = σ ⟨j, hj_lt⟩ := by
            rw [Finset.sum_Ico_eq_sum_range]
            exact Finset.sum_congr rfl fun k _ ↦ by
              simp [canonicalInterarrival_def, w, spliceSeq, add_comm]
          rw [h0, hσ_eq]
          simp [hj_lt, z]
        simp only [Φ, X_rhs, frozenExpFunc_def]
        rw [hτ1, hsel_T]
        congr 1
        · rw [show (fun q : ι ↦ smallJumpPart ξ a (τ q).1 ω₁ +
              canonicalCompoundPoisson r (τ q).1 (w, z₂)) =
            (fun q : ι ↦ smallJumpPart ξ a ((q.1 : ℝ) * T) ω₁ +
              canonicalCompoundPoisson r ((q.1 : ℝ) * T) (w, z₂)) from rfl, hint_eq]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le hT.le] at hs
          rw [hL_eq s hs]
        · have hsum_z : (∑ j ∈ Finset.range m, z₂ j) = ∑ j : Fin m, z j := by
            rw [Finset.sum_fin_eq_sum_range (c := z)]
            exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj, z]
          congr 2
          rw [hsum_z]
      change Φ (X_rhs (ω₁, (spliceSeq (u, w'), z₂), ω₂)) ∈ A
      rw [show spliceSeq (u, w') = w from rfl, hΦ_eq]
      exact hu_F
    have hm_u : Measurable (fun u : Unit → ℝ≥0 ↦ (u () : ℝ) / (r : ℝ)) :=
      (NNReal.continuous_coe.measurable.comp (measurable_pi_apply ())).div_const _
    have hmap_u : (unitExpSeqLaw.map (fun w (_ : Unit) ↦ w 0))
        {u : Unit → ℝ≥0 | (u () : ℝ) / (r : ℝ) ∈ B} =
        unitExpSeqLaw {w | canonicalInterarrival r 0 w ∈ B} := by
      have hm0 : Measurable (fun w : ℕ → ℝ≥0 ↦ fun _ : Unit ↦ w 0) :=
        measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply 0
      rw [show {u : Unit → ℝ≥0 | (u () : ℝ) / (r : ℝ) ∈ B} =
          (fun u : Unit → ℝ≥0 ↦ (u () : ℝ) / (r : ℝ)) ⁻¹' B from rfl,
        Measure.map_apply hm0 (hm_u hBm)]
      congr 1; ext w; simp [canonicalInterarrival_def]
    calc c_u
        ≤ ENNReal.ofReal ((r : ℝ) * Real.exp (-(r : ℝ) * (r₁ * ℓ))) * volume B := by
          dsimp only [c_u]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (volume_preimage_frozenExpFunc_ge ha hr₀ hδ hr₁ hrr hR hM hL hm hc1 hc2 hc3 hc4
              hη_meas hη_bdd hσ_bdd hz_ge hI0 hIM hAm hA) bot_le
      _ ≤ unitExpSeqLaw {w | canonicalInterarrival r 0 w ∈ B} :=
          unitExpSeqLaw_interarrival_zero_mem_ge hr_pos (mul_nonneg hr₀.le hℓ.le) hBm
            (fun _ h ↦ h.1)
      _ = (unitExpSeqLaw.map (fun w (_ : Unit) ↦ w 0))
            {u : Unit → ℝ≥0 | (u () : ℝ) / (r : ℝ) ∈ B} := hmap_u.symm
      _ ≤ (unitExpSeqLaw.map (fun w (_ : Unit) ↦ w 0))
            {u : Unit → ℝ≥0 | (ω₁, (spliceSeq (u, w'), z₂), ω₂) ∈ G} := measure_mono hpre_sub
  have hpeel_w (ω₁ : Ω) (hω₁ : ω₁ ∈ E_eta) (ω₂ : Ω) (hω₂ : ω₂ ∈ E_fut)
      (z₂ : ℕ → ℝ) (hz₂ : z₂ ∈ E_jump) :
      c_u * c_tail ≤ unitExpSeqLaw {w | (ω₁, (w, z₂), ω₂) ∈ G} := by
    let S_w : Set (ℕ → ℝ≥0) := {w | (ω₁, (w, z₂), ω₂) ∈ G}
    have hS_w_m : MeasurableSet S_w :=
      ((measurable_const.prodMk ((measurable_id.prodMk measurable_const).prodMk
        measurable_const)) hG_meas)
    have hmap_eq : unitExpSeqLaw S_w =
        ((unitExpSeqLaw.map (fun w (_ : Unit) ↦ w 0)).prod unitExpSeqLaw) (spliceSeq ⁻¹' S_w) := by
      conv_lhs => rw [unitExpSeqLaw_eq_map_spliceSeq]
      exact Measure.map_apply measurable_spliceSeq hS_w_m
    rw [show {w | (ω₁, (w, z₂), ω₂) ∈ G} = S_w from rfl, hmap_eq,
      Measure.prod_apply_symm (measurable_spliceSeq hS_w_m)]
    calc c_u * c_tail
        ≤ c_u * unitExpSeqLaw E_tail := mul_le_mul_of_nonneg_left htail_ge bot_le
      _ = ∫⁻ _ in E_tail, c_u ∂unitExpSeqLaw := (setLIntegral_const E_tail c_u).symm
      _ ≤ ∫⁻ w' in E_tail, (unitExpSeqLaw.map (fun w (_ : Unit) ↦ w 0))
            ((fun u ↦ (u, w')) ⁻¹' (spliceSeq ⁻¹' S_w)) ∂unitExpSeqLaw :=
          setLIntegral_mono' hE_tail_m fun w' hw' ↦ hinner_u ω₁ hω₁ ω₂ hω₂ z₂ hz₂ w' hw'
      _ ≤ ∫⁻ w', (unitExpSeqLaw.map (fun w (_ : Unit) ↦ w 0))
            ((fun u ↦ (u, w')) ⁻¹' (spliceSeq ⁻¹' S_w)) ∂unitExpSeqLaw :=
          lintegral_mono' Measure.restrict_le_self le_rfl
  have hpeel_z2 (ω₁ : Ω) (hω₁ : ω₁ ∈ E_eta) (ω₂ : Ω) (hω₂ : ω₂ ∈ E_fut) :
      c_u * c_tail ≤ (canonicalCompoundPoissonLaw Q) {z | (ω₁, z, ω₂) ∈ G} := by
    let S_z : Set ((ℕ → ℝ≥0) × (ℕ → ℝ)) := {z | (ω₁, z, ω₂) ∈ G}
    have hS_z_m : MeasurableSet S_z :=
      (measurable_const.prodMk (measurable_id.prodMk measurable_const)) hG_meas
    rw [show {z | (ω₁, z, ω₂) ∈ G} = S_z from rfl, canonicalCompoundPoissonLaw_def,
      Measure.prod_apply_symm hS_z_m]
    calc c_u * c_tail
        = (c_u * c_tail) * (Measure.infinitePi fun _ : ℕ ↦ Q) E_jump := by
          rw [hE_jump_eq, mul_one]
      _ = ∫⁻ _ in E_jump, c_u * c_tail ∂(Measure.infinitePi fun _ : ℕ ↦ Q) :=
          (setLIntegral_const E_jump _).symm
      _ ≤ ∫⁻ z₂ in E_jump, unitExpSeqLaw ((fun w ↦ (w, z₂)) ⁻¹' S_z)
            ∂(Measure.infinitePi fun _ : ℕ ↦ Q) :=
          setLIntegral_mono' hE_jump_m fun z₂ hz₂ ↦ hpeel_w ω₁ hω₁ ω₂ hω₂ z₂ hz₂
      _ ≤ ∫⁻ z₂, unitExpSeqLaw ((fun w ↦ (w, z₂)) ⁻¹' S_z)
            ∂(Measure.infinitePi fun _ : ℕ ↦ Q) :=
          lintegral_mono' Measure.restrict_le_self le_rfl
  have hpeel_ω₂ (ω₁ : Ω) (hω₁ : ω₁ ∈ E_eta) :
      P E_fut * (c_u * c_tail) ≤ ((canonicalCompoundPoissonLaw Q).prod P) (Prod.mk ω₁ ⁻¹' G) := by
    have hS_m : MeasurableSet (Prod.mk ω₁ ⁻¹' G) := measurable_prodMk_left hG_meas
    rw [Measure.prod_apply_symm hS_m]
    calc P E_fut * (c_u * c_tail)
        = (c_u * c_tail) * P E_fut := mul_comm _ _
      _ = ∫⁻ _ in E_fut, c_u * c_tail ∂P := (setLIntegral_const E_fut _).symm
      _ ≤ ∫⁻ ω₂ in E_fut, (canonicalCompoundPoissonLaw Q)
            ((fun z ↦ (z, ω₂)) ⁻¹' (Prod.mk ω₁ ⁻¹' G)) ∂P :=
          setLIntegral_mono' hE_fut_m fun ω₂ hω₂ ↦ hpeel_z2 ω₁ hω₁ ω₂ hω₂
      _ ≤ ∫⁻ ω₂, (canonicalCompoundPoissonLaw Q)
            ((fun z ↦ (z, ω₂)) ⁻¹' (Prod.mk ω₁ ⁻¹' G)) ∂P :=
          lintegral_mono' Measure.restrict_le_self le_rfl
  have hpeel_ω₁ : P E_eta * (P E_fut * (c_u * c_tail)) ≤ μ_prod G := by
    rw [show μ_prod G = ∫⁻ ω₁, ((canonicalCompoundPoissonLaw Q).prod P) (Prod.mk ω₁ ⁻¹' G) ∂P from
      Measure.prod_apply hG_meas]
    calc P E_eta * (P E_fut * (c_u * c_tail))
        = (P E_fut * (c_u * c_tail)) * P E_eta := mul_comm _ _
      _ = ∫⁻ _ in E_eta, P E_fut * (c_u * c_tail) ∂P := (setLIntegral_const E_eta _).symm
      _ ≤ ∫⁻ ω₁ in E_eta, ((canonicalCompoundPoissonLaw Q).prod P) (Prod.mk ω₁ ⁻¹' G) ∂P :=
          setLIntegral_mono' hE_eta_meas fun ω₁ hω₁ ↦ hpeel_ω₂ ω₁ hω₁
      _ ≤ ∫⁻ ω₁, ((canonicalCompoundPoissonLaw Q).prod P) (Prod.mk ω₁ ⁻¹' G) ∂P :=
          lintegral_mono' Measure.restrict_le_self le_rfl
  rw [hP_eq]
  refine le_trans (le_of_eq ?_) hpeel_ω₁
  dsimp only [c_u, c_tail, T, ℓ, E_eta, E_fut, r]
  ring

end SingleScale

end Papers.arxiv_2607_00132
