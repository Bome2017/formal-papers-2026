module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Li, Andi Han, Dai Shi, Jiaojiao
   Jiang, Junbin Gao, "On Computational Hardness of Mistake-Bounded Language Generation: A
   Random-Oracle Query Separation", arXiv:2608.05029, https://arxiv.org/abs/2608.05029. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05029.Separation

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Schedule-Robust Exponential Hardness (`arXiv:2608.05029`, Section 4 & Appendix C)

This module formalizes Section 4 (`def:precommitted-schedule`, `thm:schedule-robust`) and
Appendix C (`lem:random-stopping`, `prop:precommitted-joint`):

- `PrecommittedSchedule`, `detPrecommittedSchedule`, and `scheduleEnum`: arbitrary (possibly
  randomized) precommitted permutations of `ℕ+` independent of `(b, H, coins_G)`.
- `random_stopping_scheduled` (`lem:random-stopping`): random stopping at `t* ~ Unif{0, ..., W-1}`
  converts an expected mistake bound `≤ m` into a fresh-point prediction success probability at
  least `1 - m / W`, using cumulative queries `≤ T_W`.
- `precommitted_finite_horizon_joint_bound` (`prop:precommitted-joint`): finite-horizon joint
  `(b, H)` bound `(W / (W - m)) * (T_W + 1) * 2^{-λ}` uniform over all precommitted schedules.
- `UniformScheduler`, `idUniformScheduler`, `schedule_robust_uniform_bound`,
  `schedule_robust_per_schedule_as`, `oracleMeasure_schedRobustEvent_eq_one`, and
  `simultaneous_schedule_robust_and_unbounded` (`thm:schedule-robust`).
-/

public section

namespace Papers.arxiv_2608_05029

open MeasureTheory ProbabilityTheory Cslib Cslib.Probability Cslib.Crypto
open Turing Turing.MultiTapeTM Turing.MultiTapePTM Turing.MultiTapePTM.Universal
open scoped NNReal ENNReal Topology

/-! ### Precommitted index schedules and enumerations (`def:precommitted-schedule`) -/

/-- A precommitted index schedule at fixed security parameter `λ`: a measurable distribution `μS`
over permutations `seq ω : ℕ+ → ℕ+` of `ℕ+` independent of `(b, H)` and generator coins
(`def:precommitted-schedule`). -/
structure PrecommittedSchedule (ΩS : Type*) [MeasurableSpace ΩS] where
  /-- Probability measure over scheduler randomness. -/
  μS : Measure ΩS
  /-- `μS` is a probability measure. -/
  isProb : IsProbabilityMeasure μS
  /-- Realized permutation of positive indices `ℕ+`. -/
  seq : ΩS → ℕ+ → ℕ+
  /-- Every realized index sequence is a bijection of `ℕ+`. -/
  bijective : ∀ ω : ΩS, Function.Bijective (seq ω)
  /-- Each coordinate `ω ↦ seq ω t` has measurable point preimages. -/
  measurable_coord : ∀ (t i : ℕ+), MeasurableSet { ω : ΩS | seq ω t = i }

attribute [instance] PrecommittedSchedule.isProb

/-- Any deterministic permutation `π : ℕ+ ≃ ℕ+` induces a point-mass `PrecommittedSchedule Unit`
(`def:precommitted-schedule`). -/
@[expose] noncomputable def detPrecommittedSchedule (π : ℕ+ → ℕ+) (hπ : Function.Bijective π) :
    PrecommittedSchedule Unit where
  μS := Measure.dirac ()
  isProb := inferInstance
  seq := fun _ => π
  bijective := fun _ => hπ
  measurable_coord := fun t i => by by_cases h : π t = i <;> simp [h]

/-- Scheduled enumeration `σ_{b, π}(t) = E(b, π(t))` induced by an index sequence `π : ℕ+ → ℕ+`. -/
@[expose] def scheduleEnum (H : Oracle) (len : ℕ+) (b : Cslib.BitString len)
    (π : ℕ+ → ℕ+) : ℕ+ → List Bool :=
  fun t => pointOf H len b (π t)

/-- Whenever `π` is a bijection on `ℕ+`, `scheduleEnum H len b π` is a `CompleteDistinctEnum` of
`langOf H len b` (`lem:construction` `(S1)`, `def:precommitted-schedule`). -/
theorem scheduleEnum_completeDistinct (H : Oracle) (len : ℕ+) (b : Cslib.BitString len)
    {π : ℕ+ → ℕ+} (hπ : Function.Bijective π) :
    CompleteDistinctEnum (langOf H len b) (scheduleEnum H len b π) := by
  refine ⟨fun t₁ t₂ ht => hπ.1 (pointOf_injective H len b ht), ?_⟩
  ext x
  simp only [Set.mem_range, scheduleEnum]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨π t, rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨t, ht⟩ := hπ.2 i
    exact ⟨t, by simp [ht]⟩

/-- Joint expected mistakes `E_{G,Π}[mist_{<W}(G, L_b, σ_{b,Π})]` over scheduler and generator
randomness (`def:precommitted-schedule`, `thm:schedule-robust`). -/
@[expose] noncomputable def scheduledExpectedMistakesLT (G : UniformOracleGenerator) (H : Oracle)
    (len : ℕ+) (b : Cslib.BitString len) {ΩS : Type*} [MeasurableSpace ΩS]
    (sched : PrecommittedSchedule ΩS) (W : ℕ) : ℝ :=
  ∫ ω : ΩS, expectedMistakesLT G H len (langOf H len b) (scheduleEnum H len b (sched.seq ω)) W
    ∂sched.μS

@[simp]
theorem scheduledExpectedMistakesLT_det (G : UniformOracleGenerator) (H : Oracle)
    (len : ℕ+) (b : Cslib.BitString len) (π : ℕ+ → ℕ+) (hπ : Function.Bijective π) (W : ℕ) :
    scheduledExpectedMistakesLT G H len b (detPrecommittedSchedule π hπ) W =
      expectedMistakesLT G H len (langOf H len b) (scheduleEnum H len b π) W := by
  unfold scheduledExpectedMistakesLT detPrecommittedSchedule
  simp

/-- Ordered finite prefix `[π(1), ..., π(t)]` of an index sequence `π`. -/
@[expose] def schedulePrefix (π : ℕ+ → ℕ+) (t : ℕ) : List ℕ+ :=
  List.ofFn fun k : Fin t => π ⟨k.val + 1, Nat.succ_pos k.val⟩

@[simp]
theorem length_schedulePrefix (π : ℕ+ → ℕ+) (t : ℕ) :
    (schedulePrefix π t).length = t := by
  simp [schedulePrefix]

/-- Finset `Q_t = {π(1), ..., π(t)}` of indices revealed before round `t`. -/
@[expose] def prefSet (pref : List ℕ+) : Finset ℕ+ :=
  pref.toFinset

theorem mem_prefSet_iff_mem {pref : List ℕ+} {j : ℕ+} :
    j ∈ prefSet pref ↔ j ∈ pref :=
  List.mem_toFinset

theorem mem_schedulePrefix_iff {π : ℕ+ → ℕ+} {t : ℕ} {j : ℕ+} :
    j ∈ schedulePrefix π t ↔ ∃ k : ℕ+, k.val ≤ t ∧ π k = j := by
  unfold schedulePrefix
  simp only [List.mem_ofFn]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨⟨k.val + 1, Nat.succ_pos k.val⟩, k.isLt, hk⟩
  · rintro ⟨k, hk, hkj⟩
    refine ⟨⟨k.val - 1, by have := k.pos; omega⟩, ?_⟩
    have hkeq : (⟨k.val - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = k := PNat.eq (Nat.sub_add_cancel k.pos)
    simpa only [hkeq] using hkj

/-- Reconstruct the ordered prefix history `[E(b, i₁), ..., E(b, i_t)]` from a fixed index
prefix `pref` and oracle replies `s` on `prefSet pref`. -/
@[expose] def histFromPref (len : ℕ+) (pref : List ℕ+)
    (s : (i : prefSet pref) → Cslib.BitString len) : List (List Bool) :=
  pref.attach.map fun ⟨i, hi⟩ =>
    encodeTaggedPoint ⟨len, i, s ⟨i, List.mem_toFinset.mpr hi⟩⟩

@[simp]
theorem length_histFromPref (len : ℕ+) (pref : List ℕ+)
    (s : (i : prefSet pref) → Cslib.BitString len) :
    (histFromPref len pref s).length = pref.length := by
  simp [histFromPref]

theorem histFromPref_oracle (H : Oracle) (len : ℕ+) (b : Cslib.BitString len)
    (π : ℕ+ → ℕ+) (t : ℕ) :
    histFromPref len (schedulePrefix π t) (fun i => H ⟨len, b, i.1⟩) =
      history (scheduleEnum H len b π) t := by
  unfold histFromPref schedulePrefix scheduleEnum
  refine List.ext_getElem (by simp [length_history]) fun k hk₁ hk₂ => ?_
  simp only [List.length_map, List.length_attach, List.length_ofFn] at hk₁
  rw [getElem_history _ _ _ hk₁]
  dsimp only
  rw [pointOf_eq_encodeTaggedPoint]
  have hatt : ((List.ofFn fun i : Fin t => π ⟨i.val + 1, Nat.succ_pos i.val⟩).attach[k]'(by
      simp [hk₁])).1 = π ⟨k + 1, Nat.succ_pos k⟩ := by simp
  simp only [List.getElem_map]
  rw [hatt]

/-- Predictor `A_{pref}` for the `(S3)` game with hard-coded prefix `pref`
(`prop:precommitted-joint`). -/
@[expose] noncomputable def schedPredictor (G : UniformOracleGenerator) (coins : CoinTape)
    (len : ℕ+) (T : ℕ) (pref : List ℕ+) (s : (i : prefSet pref) → Cslib.BitString len) :
    Cslib.OracleComp TaggedOracleSpec (List Bool) :=
  interactiveToOracleComp G coins len (histFromPref len pref s) T

/-! ### Measurability along precommitted schedules -/

theorem measurableSet_schedulePrefix {α ΩS : Type*} [MeasurableSpace α] [MeasurableSpace ΩS]
    (sched : PrecommittedSchedule ΩS) (ωFun : α → ΩS) (hω : Measurable ωFun)
    (t : ℕ) (pref : List ℕ+) :
    MeasurableSet { a : α | schedulePrefix (sched.seq (ωFun a)) t = pref } := by
  classical
  by_cases hlen : pref.length = t
  · have heq : { a : α | schedulePrefix (sched.seq (ωFun a)) t = pref } =
        ⋂ k : Fin t,
          { a : α | sched.seq (ωFun a) ⟨k.val + 1, Nat.succ_pos k.val⟩ =
            pref[k.val]'(hlen ▸ k.isLt) } := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hp k
        have hget := congrArg (fun ll : List ℕ+ => ll[k.val]?) hp
        simpa [schedulePrefix, List.getElem?_ofFn, k.isLt, hlen] using hget
      · intro hk
        unfold schedulePrefix
        refine List.ext_getElem (by simp [hlen]) fun m hm₁ hm₂ => ?_
        rw [List.length_ofFn] at hm₁
        simpa [List.getElem_ofFn] using hk ⟨m, hm₁⟩
    rw [heq]
    refine MeasurableSet.iInter fun k => ?_
    exact (sched.measurable_coord ⟨k.val + 1, Nat.succ_pos k.val⟩ _).preimage hω
  · have heq : { a : α | schedulePrefix (sched.seq (ωFun a)) t = pref } = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hp
      exact hlen ((congrArg List.length hp).symm.trans (length_schedulePrefix _ t))
    rw [heq]
    exact MeasurableSet.empty

theorem measurableSet_schedule_history {α ΩS : Type*} [MeasurableSpace α] [MeasurableSpace ΩS]
    (len : ℕ+) (sched : PrecommittedSchedule ΩS)
    (hFun : α → Oracle) (bFun : α → Cslib.BitString len) (ωFun : α → ΩS)
    (hh : Measurable hFun) (hb : Measurable bFun) (hω : Measurable ωFun)
    (t : ℕ) (hist : List (List Bool)) :
    MeasurableSet
      { a : α | history (scheduleEnum (hFun a) len (bFun a) (sched.seq (ωFun a))) t = hist } := by
  classical
  by_cases hlen : hist.length = t
  · have heq : { a : α |
        history (scheduleEnum (hFun a) len (bFun a) (sched.seq (ωFun a))) t = hist } =
        ⋃ pref : List ℕ+,
          if hplen : pref.length = t then
            { a : α | schedulePrefix (sched.seq (ωFun a)) t = pref } ∩
            ⋃ b₀ : Cslib.BitString len,
              { a : α | bFun a = b₀ } ∩
              ⋂ k : Fin t,
                { a : α | pointOf (hFun a) len b₀ (pref[k.val]'(hplen ▸ k.isLt)) =
                  hist[k.val]'(hlen ▸ k.isLt) }
          else ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hhist
        refine ⟨schedulePrefix (sched.seq (ωFun a)) t, ?_⟩
        have hplen : (schedulePrefix (sched.seq (ωFun a)) t).length = t :=
          length_schedulePrefix _ t
        split_ifs
        simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
        refine ⟨trivial, bFun a, rfl, fun k => ?_⟩
        have hget := congrArg (fun ll : List (List Bool) => ll[k.val]?) hhist
        have hidx : (schedulePrefix (sched.seq (ωFun a)) t)[k.val]'(by
            rw [hplen]; exact k.isLt) =
            sched.seq (ωFun a) ⟨k.val + 1, Nat.succ_pos k.val⟩ := by
          simp [schedulePrefix]
        rw [hidx]
        simpa [scheduleEnum, k.isLt, hlen] using hget
      · rintro ⟨pref, hmem⟩
        split_ifs at hmem with hplen
        · simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
            Set.mem_ofPred_eq] at hmem
          rcases hmem with ⟨hp, b₀, hbEq, hk⟩
          rw [hbEq]
          refine List.ext_getElem (by simp [length_history, hlen]) fun m hm₁ hm₂ => ?_
          rw [length_history] at hm₁
          rw [getElem_history _ _ _ hm₁]
          have hk' := hk ⟨m, hm₁⟩
          have hpget : sched.seq (ωFun a) ⟨m + 1, Nat.succ_pos m⟩ =
              pref[m]'(hplen ▸ hm₁) := by
            have hget := congrArg (fun ll : List ℕ+ => ll[m]?) hp
            simpa [schedulePrefix, List.getElem?_ofFn, hm₁, hplen] using hget
          simpa [scheduleEnum, hpget] using hk'
        · exact absurd hmem (Set.notMem_empty a)
    rw [heq]
    refine MeasurableSet.iUnion fun pref => ?_
    split_ifs with hplen
    · refine MeasurableSet.inter (measurableSet_schedulePrefix sched ωFun hω t pref) ?_
      refine MeasurableSet.iUnion fun b₀ => MeasurableSet.inter
        ((measurableSet_singleton b₀).preimage hb) ?_
      refine MeasurableSet.iInter fun k => ?_
      let idx := pref[k.val]'(hplen ▸ k.isLt)
      let w0 := hist[k.val]'(hlen ▸ k.isLt)
      let S : Set (Cslib.BitString len) := { z | encodeTaggedPoint ⟨len, idx, z⟩ = w0 }
      have hpre : { a : α | pointOf (hFun a) len b₀ idx = w0 } =
          (fun a => hFun a ⟨len, b₀, idx⟩) ⁻¹' S := rfl
      rw [hpre]
      exact (MeasurableSet.of_discrete).preimage ((measurable_pi_apply _).comp hh)
    · exact MeasurableSet.empty
  · have heq : { a : α |
        history (scheduleEnum (hFun a) len (bFun a) (sched.seq (ωFun a))) t = hist } = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hlen ((congrArg List.length h).symm.trans (length_history _ t))
    rw [heq]
    exact MeasurableSet.empty

theorem measurableSet_schedule_diff {α ΩS : Type*} [MeasurableSpace α] [MeasurableSpace ΩS]
    (len : ℕ+) (sched : PrecommittedSchedule ΩS)
    (hFun : α → Oracle) (bFun : α → Cslib.BitString len) (ωFun : α → ΩS)
    (hh : Measurable hFun) (hb : Measurable bFun) (hω : Measurable ωFun)
    (t : ℕ) (w : List Bool) :
    MeasurableSet { a : α |
      w ∈ langOf (hFun a) len (bFun a) \
        revealedSet (scheduleEnum (hFun a) len (bFun a) (sched.seq (ωFun a))) t } := by
  classical
  cases hdec : decodeTaggedPoint? w with
  | none =>
    have heq : { a : α | w ∈ langOf (hFun a) len (bFun a) \
        revealedSet (scheduleEnum (hFun a) len (bFun a) (sched.seq (ωFun a))) t } = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Set.mem_sdiff]
      rintro ⟨⟨j, hj⟩, _⟩
      have hbad := (decodeTaggedPoint?_eq_none_iff w).mp hdec ⟨len, j, hFun a ⟨len, bFun a, j⟩⟩
      exact hbad hj
    rw [heq]
    exact MeasurableSet.empty
  | some p =>
    by_cases hlen : p.len = len
    · rcases p with ⟨l, j, v⟩
      dsimp only at hlen
      subst hlen
      have henc : encodeTaggedPoint ⟨l, j, v⟩ = w := (decodeTaggedPoint?_eq_some_iff w _).mp hdec
      have heq : { a : α | w ∈ langOf (hFun a) l (bFun a) \
            revealedSet (scheduleEnum (hFun a) l (bFun a) (sched.seq (ωFun a))) t } =
          ⋃ pref : List ℕ+,
            if hcond : pref.length = t ∧ j ∉ pref then
              { a : α | schedulePrefix (sched.seq (ωFun a)) t = pref } ∩
              ⋃ b₀ : Cslib.BitString l,
                { a : α | bFun a = b₀ } ∩ { a : α | hFun a ⟨l, b₀, j⟩ = v }
            else ∅ := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion]
        constructor
        · rintro ⟨⟨j', hj'⟩, hnotrev⟩
          have hpt := encodeTaggedPoint_injective (hj'.trans henc.symm)
          have hjEq : j' = j := (TaggedPoint.mk.inj hpt).2.1
          have hv0 : hFun a ⟨l, bFun a, j'⟩ = v := eq_of_heq (TaggedPoint.mk.inj hpt).2.2
          have hv : hFun a ⟨l, bFun a, j⟩ = v := hjEq ▸ hv0
          refine ⟨schedulePrefix (sched.seq (ωFun a)) t, ?_⟩
          have hjnot : j ∉ schedulePrefix (sched.seq (ωFun a)) t := by
            intro hjmem
            rcases mem_schedulePrefix_iff.mp hjmem with ⟨k, hkle, hkEq⟩
            apply hnotrev
            refine ⟨k, hkle, ?_⟩
            dsimp [scheduleEnum]
            rw [hkEq, ← hjEq, hj']
          have hcond : (schedulePrefix (sched.seq (ωFun a)) t).length = t ∧
              j ∉ schedulePrefix (sched.seq (ωFun a)) t := ⟨length_schedulePrefix _ t, hjnot⟩
          split_ifs
          simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
          exact ⟨trivial, bFun a, rfl, hv⟩
        · rintro ⟨pref, hmem⟩
          split_ifs at hmem with hcond
          · simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
            rcases hmem with ⟨hp, b₀, hbEq, hv⟩
            rw [hbEq]
            refine ⟨⟨j, ?_⟩, ?_⟩
            · rw [pointOf_eq_encodeTaggedPoint, hv, henc]
            · rintro ⟨k, hkle, hkEq⟩
              have hpt := encodeTaggedPoint_injective (hkEq.trans henc.symm)
              have hkEqJ : sched.seq (ωFun a) k = j := (TaggedPoint.mk.inj hpt).2.1
              have hjmem : j ∈ schedulePrefix (sched.seq (ωFun a)) t :=
                mem_schedulePrefix_iff.mpr ⟨k, hkle, hkEqJ⟩
              rw [hp] at hjmem
              exact hcond.2 hjmem
          · exact absurd hmem (Set.notMem_empty a)
      rw [heq]
      refine MeasurableSet.iUnion fun pref => ?_
      split_ifs
      · refine MeasurableSet.inter (measurableSet_schedulePrefix sched ωFun hω t pref) ?_
        refine MeasurableSet.iUnion fun b₀ => MeasurableSet.inter
          ((measurableSet_singleton b₀).preimage hb)
          ((measurableSet_singleton v).preimage ((measurable_pi_apply _).comp hh))
      · exact MeasurableSet.empty
    · have heq : { a : α | w ∈ langOf (hFun a) len (bFun a) \
          revealedSet (scheduleEnum (hFun a) len (bFun a) (sched.seq (ωFun a))) t } = ∅ := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Set.mem_sdiff]
        rintro ⟨⟨j, hj⟩, _⟩
        have hsome : decodeTaggedPoint? w = some ⟨len, j, hFun a ⟨len, bFun a, j⟩⟩ :=
          (decodeTaggedPoint?_eq_some_iff w _).mpr hj
        rw [hsome] at hdec
        cases hdec
        exact hlen rfl
      rw [heq]
      exact MeasurableSet.empty

theorem measurableSet_schedule_nonMistake {α ΩS : Type*} [MeasurableSpace α] [MeasurableSpace ΩS]
    (G : UniformOracleGenerator) (len : ℕ+) (sched : PrecommittedSchedule ΩS)
    (hFun : α → Oracle) (cFun : α → CoinTape) (bFun : α → Cslib.BitString len) (ωFun : α → ΩS)
    (hh : Measurable hFun) (hc : Measurable cFun) (hb : Measurable bFun) (hω : Measurable ωFun)
    (t : ℕ) :
    MeasurableSet { a : α |
      mistakeIndicator (langOf (hFun a) len (bFun a))
        (scheduleEnum (hFun a) len (bFun a) (sched.seq (ωFun a))) t
        (generatorOutputs G (hFun a) (cFun a) len
          (scheduleEnum (hFun a) len (bFun a) (sched.seq (ωFun a))) t) = 0 } := by
  classical
  have heq : { a : α |
      mistakeIndicator (langOf (hFun a) len (bFun a))
        (scheduleEnum (hFun a) len (bFun a) (sched.seq (ωFun a))) t
        (generatorOutputs G (hFun a) (cFun a) len
          (scheduleEnum (hFun a) len (bFun a) (sched.seq (ωFun a))) t) = 0 } =
      ⋃ w : List Bool,
        { a : α | generatorOutputs G (hFun a) (cFun a) len
          (scheduleEnum (hFun a) len (bFun a) (sched.seq (ωFun a))) t = w } ∩
        { a : α | w ∈ langOf (hFun a) len (bFun a) \
          revealedSet (scheduleEnum (hFun a) len (bFun a) (sched.seq (ωFun a))) t } := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      mistakeIndicator_eq_zero_iff]
    constructor
    · intro hmem
      exact ⟨_, rfl, hmem⟩
    · rintro ⟨w, hwa, hmem⟩
      rwa [hwa]
  rw [heq]
  refine MeasurableSet.iUnion fun w => MeasurableSet.inter ?_ ?_
  · exact measurableSet_interactiveOutput_comp_eq G.desc len hFun cFun
      (fun a => history (scheduleEnum (hFun a) len (bFun a) (sched.seq (ωFun a))) t) hh hc
      (measurableSet_schedule_history len sched hFun bFun ωFun hh hb hω t) w
  · exact measurableSet_schedule_diff len sched hFun bFun ωFun hh hb hω t w

/-- Measurability of `expectedMistakesLT G H len (langOf H len b) (scheduleEnum ... ω) W`
in `((b, H), ω)`. -/
theorem measurable_schedule_expectedMistakesLT (G : UniformOracleGenerator) (len : ℕ+)
    {ΩS : Type*} [MeasurableSpace ΩS] (sched : PrecommittedSchedule ΩS) (W : ℕ) :
    Measurable (fun q : (Cslib.BitString len × Oracle) × ΩS =>
      expectedMistakesLT G q.1.2 len (langOf q.1.2 len q.1.1)
        (scheduleEnum q.1.2 len q.1.1 (sched.seq q.2)) W) := by
  let hFun : ((Cslib.BitString len × Oracle) × ΩS) × CoinTape → Oracle := fun r => r.1.1.2
  let cFun : ((Cslib.BitString len × Oracle) × ΩS) × CoinTape → CoinTape := fun r => r.2
  let bFun : ((Cslib.BitString len × Oracle) × ΩS) × CoinTape → Cslib.BitString len :=
    fun r => r.1.1.1
  let ωFun : ((Cslib.BitString len × Oracle) × ΩS) × CoinTape → ΩS := fun r => r.1.2
  have hh : Measurable hFun := measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hc : Measurable cFun := measurable_snd
  have hb : Measurable bFun := measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hω : Measurable ωFun := measurable_snd.comp measurable_fst
  have hhist : ∀ t hist,
      MeasurableSet { r : ((Cslib.BitString len × Oracle) × ΩS) × CoinTape |
        history (scheduleEnum (hFun r) len (bFun r) (sched.seq (ωFun r))) t = hist } :=
    measurableSet_schedule_history len sched hFun bFun ωFun hh hb hω
  have hdiff : ∀ t w,
      MeasurableSet { r : ((Cslib.BitString len × Oracle) × ΩS) × CoinTape |
        w ∈ langOf (hFun r) len (bFun r) \
          revealedSet (scheduleEnum (hFun r) len (bFun r) (sched.seq (ωFun r))) t } :=
    measurableSet_schedule_diff len sched hFun bFun ωFun hh hb hω
  have hmProd : Measurable (fun r : ((Cslib.BitString len × Oracle) × ΩS) × CoinTape =>
      (mistakesLT (langOf (hFun r) len (bFun r))
        (scheduleEnum (hFun r) len (bFun r) (sched.seq (ωFun r)))
        (fun t => interactiveOutput G.desc (hFun r) (cFun r) len
          (history (scheduleEnum (hFun r) len (bFun r) (sched.seq (ωFun r))) t)) W : ℝ)) :=
    measurable_mistakesLT_comp G.desc len hFun cFun
      (fun r => langOf (hFun r) len (bFun r))
      (fun r => scheduleEnum (hFun r) len (bFun r) (sched.seq (ωFun r))) hh hc hhist hdiff W
  exact (hmProd.stronglyMeasurable.integral_prod_right').measurable

/-- Measurability of `scheduledExpectedMistakesLT G p.2 len p.1 sched W` in `(b, H)`. -/
theorem measurable_scheduledExpectedMistakesLT (G : UniformOracleGenerator) (len : ℕ+)
    {ΩS : Type*} [MeasurableSpace ΩS] (sched : PrecommittedSchedule ΩS) (W : ℕ) :
    Measurable (fun p : Cslib.BitString len × Oracle =>
      scheduledExpectedMistakesLT G p.2 len p.1 sched W) :=
  ((measurable_schedule_expectedMistakesLT G len sched
    W).stronglyMeasurable.integral_prod_right').measurable

/-! ### Random stopping (`lem:random-stopping`) & finite-horizon (`prop:precommitted-joint`) -/

private abbrev schedGoodSet (G : UniformOracleGenerator) (len : ℕ+)
    {ΩS : Type*} [MeasurableSpace ΩS] (sched : PrecommittedSchedule ΩS) (t : ℕ) :
    Set ((ΩS × CoinTape) × Cslib.BitString len × Oracle) :=
  { a | mistakeIndicator (langOf a.2.2 len a.2.1)
    (scheduleEnum a.2.2 len a.2.1 (sched.seq a.1.1)) t
    (generatorOutputs G a.2.2 a.1.2 len (scheduleEnum a.2.2 len a.2.1 (sched.seq a.1.1)) t) = 0 }

private theorem measurableSet_schedGoodSet (G : UniformOracleGenerator) (len : ℕ+)
    {ΩS : Type*} [MeasurableSpace ΩS] (sched : PrecommittedSchedule ΩS) (t : ℕ) :
    MeasurableSet (schedGoodSet G len sched t) := by
  let hFun : (ΩS × CoinTape) × Cslib.BitString len × Oracle → Oracle := fun a => a.2.2
  let cFun : (ΩS × CoinTape) × Cslib.BitString len × Oracle → CoinTape := fun a => a.1.2
  let bFun : (ΩS × CoinTape) × Cslib.BitString len × Oracle → Cslib.BitString len :=
    fun a => a.2.1
  let ωFun : (ΩS × CoinTape) × Cslib.BitString len × Oracle → ΩS := fun a => a.1.1
  exact measurableSet_schedule_nonMistake G len sched hFun cFun bFun ωFun
    (measurable_snd.comp measurable_snd) (measurable_snd.comp measurable_fst)
    (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst) t

private theorem measurableSet_schedGoodSet_slice (G : UniformOracleGenerator) (len : ℕ+)
    {ΩS : Type*} [MeasurableSpace ΩS] (sched : PrecommittedSchedule ΩS)
    (p : Cslib.BitString len × Oracle) (t : ℕ) :
    MeasurableSet { r : ΩS × CoinTape | (r, p) ∈ schedGoodSet G len sched t } :=
  measurableSet_schedule_nonMistake G len sched (fun _ => p.2) Prod.snd (fun _ => p.1) Prod.fst
    measurable_const measurable_snd measurable_const measurable_fst t

private theorem sched_slice_identity (G : UniformOracleGenerator) (len : ℕ+)
    {ΩS : Type*} [MeasurableSpace ΩS] (sched : PrecommittedSchedule ΩS) (W : ℕ)
    (p : Cslib.BitString len × Oracle) :
    (∑ t ∈ Finset.range W,
      ((sched.μS.prod coinMeasure)
        { r : ΩS × CoinTape | (r, p) ∈ schedGoodSet G len sched t }).toReal) +
    scheduledExpectedMistakesLT G p.2 len p.1 sched W = (W : ℝ) := by
  let σ (ω : ΩS) := scheduleEnum p.2 len p.1 (sched.seq ω)
  let z (t : ℕ) (r : ΩS × CoinTape) : ℝ :=
    if mistakeIndicator (langOf p.2 len p.1) (σ r.1) t
        (generatorOutputs G p.2 r.2 len (σ r.1) t) = 0
    then 1 else 0
  have hz_meas : ∀ t, Measurable (z t) := fun t =>
    Measurable.ite (measurableSet_schedGoodSet_slice G len sched p t)
      measurable_const measurable_const
  have hz_int : ∀ t, Integrable (z t) (sched.μS.prod coinMeasure) := fun t =>
    Integrable.of_mem_Icc 0 1 (hz_meas t).aemeasurable
      (ae_of_all _ fun r => by dsimp only [z]; split_ifs <;> norm_num)
  have hm_meas : Measurable (fun r : ΩS × CoinTape =>
      (mistakesLT (langOf p.2 len p.1) (σ r.1)
        (generatorOutputs G p.2 r.2 len (σ r.1)) W : ℝ)) :=
    measurable_mistakesLT_comp G.desc len (fun _ => p.2) Prod.snd
      (fun _ => langOf p.2 len p.1) (fun r => σ r.1) measurable_const measurable_snd
      (measurableSet_schedule_history len sched (fun _ => p.2) (fun _ => p.1) Prod.fst
        measurable_const measurable_const measurable_fst)
      (measurableSet_schedule_diff len sched (fun _ => p.2) (fun _ => p.1) Prod.fst
        measurable_const measurable_const measurable_fst) W
  have hm_int : Integrable (fun r : ΩS × CoinTape =>
      (mistakesLT (langOf p.2 len p.1) (σ r.1)
        (generatorOutputs G p.2 r.2 len (σ r.1)) W : ℝ)) (sched.μS.prod coinMeasure) :=
    Integrable.of_mem_Icc 0 W hm_meas.aemeasurable
      (ae_of_all _ fun _ => ⟨by positivity, by exact_mod_cast mistakesLT_le _ _ _ W⟩)
  have hptwise : ∀ r : ΩS × CoinTape,
      (∑ t ∈ Finset.range W, z t r) +
        (mistakesLT (langOf p.2 len p.1) (σ r.1)
          (generatorOutputs G p.2 r.2 len (σ r.1)) W : ℝ) = (W : ℝ) := by
    intro r
    rw [mistakesLT_eq_sum]
    push_cast
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ t ∈ Finset.range W,
        z t r + (mistakeIndicator (langOf p.2 len p.1) (σ r.1) t
          (generatorOutputs G p.2 r.2 len (σ r.1) t) : ℝ) = 1 := by
      intro t _
      by_cases hmem : generatorOutputs G p.2 r.2 len (σ r.1) t ∈
          langOf p.2 len p.1 \ revealedSet (σ r.1) t <;>
        simp [z, hmem]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hz_term : ∀ t,
      ((sched.μS.prod coinMeasure)
        { r : ΩS × CoinTape | (r, p) ∈ schedGoodSet G len sched t }).toReal =
      ∫ r, z t r ∂(sched.μS.prod coinMeasure) := by
    intro t
    have hms := measurableSet_schedGoodSet_slice G len sched p t
    have hind : z t = { r : ΩS × CoinTape | (r, p) ∈ schedGoodSet G len sched t }.indicator 1 := by
      ext r
      rw [Set.indicator_apply]
      by_cases hmem : mistakeIndicator (langOf p.2 len p.1) (σ r.1) t
          (generatorOutputs G p.2 r.2 len (σ r.1) t) = 0 <;>
        simp only [z, schedGoodSet, Set.mem_ofPred_eq, Pi.one_apply, hmem, ↓reduceIte, σ]
    rw [hind, integral_indicator_one hms, Measure.real]
  have hfubini : ∫ r : ΩS × CoinTape,
        (mistakesLT (langOf p.2 len p.1) (σ r.1)
          (generatorOutputs G p.2 r.2 len (σ r.1)) W : ℝ) ∂(sched.μS.prod coinMeasure) =
      scheduledExpectedMistakesLT G p.2 len p.1 sched W := by
    rw [integral_prod _ hm_int]; rfl
  simp_rw [hz_term]
  rw [← integral_finsetSum (Finset.range W) (fun t _ => hz_int t), ← hfubini,
    ← integral_add (integrable_finsetSum _ fun t _ => hz_int t) hm_int]
  simp_rw [hptwise]
  simp

/-- **Random stopping lemma (`lem:random-stopping`)**:
If `E_{G, Π}[mist_{<W}] ≤ m < W` (`W ≥ 1`), then drawing `t* ~ Unif{0, ..., W-1}` independently
yields fresh-point prediction success probability at least `1 - m / W`, while simulating `G` through
round `t*` makes at most `T_W` cumulative oracle queries whenever per-round queries are capped
uniformly at `T_W`. -/
theorem random_stopping_scheduled (G : UniformOracleGenerator) (H : Oracle) (len : ℕ+)
    (b : Cslib.BitString len) {ΩS : Type*} [MeasurableSpace ΩS]
    (sched : PrecommittedSchedule ΩS) {W m : ℕ} (hW : 0 < W)
    (hm_le : scheduledExpectedMistakesLT G H len b sched W ≤ (m : ℝ)) {T_W : ℕ}
    (hT : ∀ (H' : Oracle) (coins : CoinTape) (hist : List (List Bool)),
      IsValidHistory len hist → hist.length < W →
        interactiveCumulRawQueries G.desc H' coins len hist.reverse ≤ T_W) :
    let μstop := (sched.μS.prod coinMeasure).prod
      (@PMF.uniformOfFintype (Fin W) _ (Fin.pos_iff_nonempty.mp hW)).toMeasure
    let freshEvent : Set ((ΩS × CoinTape) × Fin W) :=
      { x | ∃ j : ℕ+, j ∉ prefSet (schedulePrefix (sched.seq x.1.1) x.2.val) ∧
        generatorOutputs G H x.1.2 len (scheduleEnum H len b (sched.seq x.1.1)) x.2.val =
          pointOf H len b j }
    ENNReal.ofReal (1 - (m : ℝ) / (W : ℝ)) ≤ μstop freshEvent ∧
    ∀ (ω : ΩS) (coins : CoinTape) (tStar : Fin W),
      interactiveCumulRawQueries G.desc H coins len
        (history (scheduleEnum H len b (sched.seq ω)) tStar.val).reverse ≤ T_W := by
  dsimp only
  let μSC := sched.μS.prod coinMeasure
  let μt : Measure (Fin W) :=
    (@PMF.uniformOfFintype (Fin W) _ (Fin.pos_iff_nonempty.mp hW)).toMeasure
  have hsum_ge : (W : ℝ) - (m : ℝ) ≤ ∑ t : Fin W,
      (μSC { r : ΩS × CoinTape | (r, (b, H)) ∈ schedGoodSet G len sched t.val }).toReal := by
    have hsub := sched_slice_identity G len sched W (b, H)
    have hsumFin : (∑ t : Fin W,
          (μSC { r : ΩS × CoinTape | (r, (b, H)) ∈ schedGoodSet G len sched t.val }).toReal) =
        ∑ t ∈ Finset.range W,
          (μSC { r : ΩS × CoinTape | (r, (b, H)) ∈ schedGoodSet G len sched t }).toReal :=
      Fin.sum_univ_eq_sum_range (fun t =>
        (μSC { r : ΩS × CoinTape | (r, (b, H)) ∈ schedGoodSet G len sched t }).toReal) W
    linarith [hsub, hm_le, hsumFin]
  have hEvent_eq : { x : (ΩS × CoinTape) × Fin W |
      ∃ j : ℕ+, j ∉ prefSet (schedulePrefix (sched.seq x.1.1) x.2.val) ∧
        generatorOutputs G H x.1.2 len (scheduleEnum H len b (sched.seq x.1.1)) x.2.val =
          pointOf H len b j } =
      { x : (ΩS × CoinTape) × Fin W | (x.1, (b, H)) ∈ schedGoodSet G len sched x.2.val } := by
    ext ⟨⟨ω, coins⟩, tStar⟩
    simp only [Set.mem_ofPred_eq, schedGoodSet]
    rw [mistakeIndicator_eq_zero_iff, iff_comm]
    constructor
    · rintro ⟨⟨j, hj⟩, hnotrev⟩
      refine ⟨j, ?_, hj.symm⟩
      rw [mem_prefSet_iff_mem, mem_schedulePrefix_iff]
      rintro ⟨k, hkle, hkEq⟩
      exact hnotrev ⟨k, hkle, by simp [scheduleEnum, hkEq, hj]⟩
    · rintro ⟨j, hjnot, hjEq⟩
      refine ⟨⟨j, hjEq.symm⟩, ?_⟩
      rintro ⟨k, hkle, hkEq⟩
      exact hjnot (mem_prefSet_iff_mem.mpr
        (mem_schedulePrefix_iff.mpr ⟨k, hkle, pointOf_injective H len b (hkEq.trans hjEq)⟩))
  have hmEvent : MeasurableSet { x : (ΩS × CoinTape) × Fin W |
      (x.1, (b, H)) ∈ schedGoodSet G len sched x.2.val } := by
    have heq : { x : (ΩS × CoinTape) × Fin W |
        (x.1, (b, H)) ∈ schedGoodSet G len sched x.2.val } =
        ⋃ t : Fin W,
          { r : ΩS × CoinTape | (r, (b, H)) ∈ schedGoodSet G len sched t.val } ×ˢ {t} := by
      ext ⟨r, t⟩; simp
    rw [heq]
    exact MeasurableSet.iUnion fun t =>
      (measurableSet_schedGoodSet_slice G len sched (b, H) t.val).prod
        (measurableSet_singleton t)
  refine ⟨?_, fun ω coins tStar => ?_⟩
  · rw [hEvent_eq, Measure.prod_apply_symm hmEvent]
    have hsum_lint : (∫⁻ t : Fin W,
          μSC { r : ΩS × CoinTape | (r, (b, H)) ∈ schedGoodSet G len sched t.val } ∂μt) =
        ((W : ENNReal)⁻¹) * ∑ t : Fin W,
          μSC { r : ΩS × CoinTape | (r, (b, H)) ∈ schedGoodSet G len sched t.val } := by
      rw [lintegral_fintype]
      have hterm : ∀ t : Fin W, μSC { r : ΩS × CoinTape |
            (r, (b, H)) ∈ schedGoodSet G len sched t.val } * μt {t} =
          ((W : ENNReal)⁻¹) * μSC { r : ΩS × CoinTape |
            (r, (b, H)) ∈ schedGoodSet G len sched t.val } := fun t => by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton t),
          @Cslib.Probability.PMF.uniformOfFintype_apply (Fin W) _
            (Fin.pos_iff_nonempty.mp hW), Fintype.card_fin, mul_comm]
      simp_rw [hterm, ← Finset.mul_sum]
    change ENNReal.ofReal (1 - (m : ℝ) / (W : ℝ)) ≤
      ∫⁻ t : Fin W,
        μSC { r : ΩS × CoinTape | (r, (b, H)) ∈ schedGoodSet G len sched t.val } ∂μt
    rw [hsum_lint]
    have htoReal : (1 - (m : ℝ) / (W : ℝ)) ≤
        (((W : ENNReal)⁻¹ * ∑ t : Fin W,
          μSC { r : ΩS × CoinTape | (r, (b, H)) ∈ schedGoodSet G len sched t.val }).toReal) := by
      have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
      have heqReal : (((W : ENNReal)⁻¹ * ∑ t : Fin W,
            μSC { r : ΩS × CoinTape | (r, (b, H)) ∈ schedGoodSet G len sched t.val }).toReal) =
          (W : ℝ)⁻¹ * ∑ t : Fin W,
            (μSC { r : ΩS × CoinTape | (r, (b, H)) ∈ schedGoodSet G len sched t.val }).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_sum (fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)]
      rw [heqReal]
      calc 1 - (m : ℝ) / (W : ℝ) = (W : ℝ)⁻¹ * ((W : ℝ) - (m : ℝ)) := by field_simp
        _ ≤ (W : ℝ)⁻¹ * ∑ t : Fin W,
              (μSC { r : ΩS × CoinTape | (r, (b, H)) ∈ schedGoodSet G len sched t.val }).toReal :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    have hneTop : ((W : ENNReal)⁻¹ * ∑ t : Fin W,
        μSC { r : ΩS × CoinTape | (r, (b, H)) ∈ schedGoodSet G len sched t.val }) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hW.ne'))
        (ENNReal.sum_ne_top.mpr fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)
    rw [← ENNReal.ofReal_toReal hneTop]
    exact ENNReal.ofReal_le_ofReal htoReal
  · have hvalid : IsValidHistory len (history (scheduleEnum H len b (sched.seq ω)) tStar.val) :=
      isValidHistory_of_enum (scheduleEnum_completeDistinct H len b (sched.bijective ω)) tStar.val
    exact hT H coins _ hvalid (by simp [tStar.isLt])

private theorem ennreal_bound_ne_top' (T n : ℕ) :
    ((T : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ n ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)
    (ENNReal.pow_ne_top (by simp))

private theorem schedGoodSet_bound (G : UniformOracleGenerator) (len : ℕ+)
    {ΩS : Type*} [MeasurableSpace ΩS] (sched : PrecommittedSchedule ΩS) {W T t : ℕ}
    (ht : t < W)
    (hT : ∀ (H' : Oracle) (coins : CoinTape) (hist : List (List Bool)),
      IsValidHistory len hist → hist.length < W →
        interactiveCumulRawQueries G.desc H' coins len hist.reverse ≤ T) :
    ((sched.μS.prod coinMeasure).prod ((uniformBitStringMeasure len).prod oracleMeasure))
        (schedGoodSet G len sched t) ≤
      ((T : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ (len : ℕ) := by
  let μbH := (uniformBitStringMeasure len).prod oracleMeasure
  let assoc : (ΩS × CoinTape) × Cslib.BitString len × Oracle ≃ᵐ
      ΩS × (CoinTape × Cslib.BitString len × Oracle) :=
    MeasurableEquiv.prodAssoc
  have hmp : MeasurePreserving assoc ((sched.μS.prod coinMeasure).prod μbH)
      (sched.μS.prod (coinMeasure.prod μbH)) :=
    measurePreserving_prodAssoc sched.μS coinMeasure μbH
  let E' : Set (ΩS × (CoinTape × Cslib.BitString len × Oracle)) :=
    assoc.symm ⁻¹' schedGoodSet G len sched t
  have hE'_meas : MeasurableSet E' :=
    (measurableSet_schedGoodSet G len sched t).preimage assoc.symm.measurable
  have hEqAssoc : ((sched.μS.prod coinMeasure).prod μbH) (schedGoodSet G len sched t) =
      (sched.μS.prod (coinMeasure.prod μbH)) E' := by
    rw [← hmp.map_eq, Measure.map_apply assoc.measurable hE'_meas]
    rw [show assoc ⁻¹' E' = schedGoodSet G len sched t from by ext x; simp [E']]
  rw [hEqAssoc, Measure.prod_apply hE'_meas]
  calc ∫⁻ ω : ΩS, (coinMeasure.prod μbH) (Prod.mk ω ⁻¹' E') ∂sched.μS
      ≤ ∫⁻ _ω : ΩS, ((T : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ (len : ℕ) ∂sched.μS := by
        refine lintegral_mono fun ω => ?_
        let pref := schedulePrefix (sched.seq ω) t
        let A : CoinTape → ((i : prefSet pref) → Cslib.BitString len) →
            Cslib.OracleComp TaggedOracleSpec (List Bool) :=
          fun coins s => schedPredictor G coins len T pref s
        have hslice_eq : Prod.mk ω ⁻¹' E' = { a : CoinTape × Cslib.BitString len × Oracle |
            ∃ j : ℕ+, j ∉ prefSet pref ∧
              evalOracleComp a.2.2 (A a.1 (fun i => a.2.2 ⟨len, a.2.1, i.1⟩)) =
                pointOf a.2.2 len a.2.1 j } := by
          ext ⟨coins, b, H⟩
          dsimp only [E', assoc, MeasurableEquiv.prodAssoc]
          simp only [Set.mem_preimage, schedGoodSet, Set.mem_ofPred_eq, A, schedPredictor, pref,
            histFromPref_oracle]
          have hvalid : IsValidHistory len (history (scheduleEnum H len b (sched.seq ω)) t) :=
            isValidHistory_of_enum (scheduleEnum_completeDistinct H len b (sched.bijective ω)) t
          have heval := evalOracleComp_interactiveToOracleComp coins hvalid
            (fun H' => hT H' coins _ hvalid (by simp [ht])) H
          change mistakeIndicator (langOf H len b) (scheduleEnum H len b (sched.seq ω)) t
              (generatorOutputs G H coins len (scheduleEnum H len b (sched.seq ω)) t) = 0 ↔
            ∃ j : ℕ+, j ∉ prefSet (schedulePrefix (sched.seq ω) t) ∧
              evalOracleComp H (interactiveToOracleComp G coins len
                (history (scheduleEnum H len b (sched.seq ω)) t) T) = pointOf H len b j
          rw [heval]
          change mistakeIndicator (langOf H len b) (scheduleEnum H len b (sched.seq ω)) t
              (generatorOutputs G H coins len (scheduleEnum H len b (sched.seq ω)) t) = 0 ↔
            ∃ j : ℕ+, j ∉ prefSet (schedulePrefix (sched.seq ω) t) ∧
              generatorOutputs G H coins len (scheduleEnum H len b (sched.seq ω)) t =
                pointOf H len b j
          rw [mistakeIndicator_eq_zero_iff]
          constructor
          · rintro ⟨⟨j, hj⟩, hnot⟩
            refine ⟨j, ?_, hj.symm⟩
            rw [mem_prefSet_iff_mem, mem_schedulePrefix_iff]
            rintro ⟨k, hkle, hkEq⟩
            exact hnot ⟨k, hkle, by simp [scheduleEnum, hkEq, hj]⟩
          · rintro ⟨j, hjnot, hjEq⟩
            refine ⟨⟨j, hjEq.symm⟩, ?_⟩
            rintro ⟨k, hkle, hkEq⟩
            exact hjnot (mem_prefSet_iff_mem.mpr
              (mem_schedulePrefix_iff.mpr ⟨k, hkle, pointOf_injective H len b (hkEq.trans hjEq)⟩))
        have hmSlice : MeasurableSet (Prod.mk ω ⁻¹' E') :=
          hE'_meas.preimage measurable_prodMk_left
        rw [hslice_eq] at hmSlice ⊢
        exact s3_fresh_point_unpredictability coinMeasure len (prefSet pref) T A
          (fun coins s => isQueryBounded_interactiveToOracleComp G coins len _ T) hmSlice
    _ = ((T : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ (len : ℕ) := by simp

/-- **Finite-horizon joint bound for arbitrary precommitted schedules (`prop:precommitted-joint`)**:
For any precommitted index schedule `sched`, any `m < W`, and any uniform cumulative query cap `T`
through horizon `< W`, `P_{b, H}[ E_{G, Π}[mist_{<W}] ≤ m ] ≤ (W / (W - m)) * (T + 1) * 2^{-λ}`. -/
theorem precommitted_finite_horizon_joint_bound (G : UniformOracleGenerator) (len : ℕ+)
    {ΩS : Type*} [MeasurableSpace ΩS] (sched : PrecommittedSchedule ΩS) {m W T : ℕ}
    (hmW : m < W)
    (hT : ∀ (H' : Oracle) (coins : CoinTape) (hist : List (List Bool)),
      IsValidHistory len hist → hist.length < W →
        interactiveCumulRawQueries G.desc H' coins len hist.reverse ≤ T) :
    ((uniformBitStringMeasure len).prod oracleMeasure)
      { p : Cslib.BitString len × Oracle |
        scheduledExpectedMistakesLT G p.2 len p.1 sched W ≤ (m : ℝ) } ≤
      ((W : ENNReal) / ((W - m : ℕ) : ENNReal)) *
        (((T : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ (len : ℕ)) := by
  classical
  let μSC := sched.μS.prod coinMeasure
  let μbH := (uniformBitStringMeasure len).prod oracleMeasure
  let B : Set (Cslib.BitString len × Oracle) :=
    { p | scheduledExpectedMistakesLT G p.2 len p.1 sched W ≤ (m : ℝ) }
  have hB_meas : MeasurableSet B :=
    measurableSet_le (measurable_scheduledExpectedMistakesLT G len sched W) measurable_const
  have hGood_real : ∀ t ∈ Finset.range W,
      ((μSC.prod μbH) (schedGoodSet G len sched t)).toReal ≤
        ((T : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (len : ℕ) := fun t ht => by
    have hto := ENNReal.toReal_mono (ennreal_bound_ne_top' T len.val)
      (schedGoodSet_bound G len sched (Finset.mem_range.mp ht) hT)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_pow] using hto
  have hsum_int : ∀ t ∈ Finset.range W,
      Integrable (fun p : Cslib.BitString len × Oracle =>
        (μSC { r : ΩS × CoinTape | (r, p) ∈ schedGoodSet G len sched t }).toReal) μbH := by
    intro t _
    refine Integrable.of_mem_Icc 0 1 ?_ (ae_of_all _ fun _ => ⟨ENNReal.toReal_nonneg, ?_⟩)
    · exact (measurable_measure_prodMk_left
        ((measurableSet_schedGoodSet G len sched t).preimage
          measurable_swap)).ennreal_toReal.aemeasurable
    · simpa using ENNReal.toReal_mono (by simp) (prob_le_one (μ := μSC))
  have hLHS_le : ((W - m : ℕ) : ℝ) * (μbH B).toReal ≤
      ∑ t ∈ Finset.range W, ((μSC.prod μbH) (schedGoodSet G len sched t)).toReal := by
    have hlow : ∀ p ∈ B,
        ((W - m : ℕ) : ℝ) ≤ ∑ t ∈ Finset.range W,
          (μSC { r : ΩS × CoinTape | (r, p) ∈ schedGoodSet G len sched t }).toReal := by
      intro p hpB
      have hsub := sched_slice_identity G len sched W p
      have hcast : ((W - m : ℕ) : ℝ) = (W : ℝ) - (m : ℝ) := Nat.cast_sub hmW.le
      change scheduledExpectedMistakesLT G p.2 len p.1 sched W ≤ (m : ℝ) at hpB
      linarith
    have hint_le : ∫ p, B.indicator (fun _ => ((W - m : ℕ) : ℝ)) p ∂μbH ≤
        ∫ p, (∑ t ∈ Finset.range W,
          (μSC { r : ΩS × CoinTape | (r, p) ∈ schedGoodSet G len sched t }).toReal) ∂μbH := by
      refine integral_mono ((integrable_const ((W - m : ℕ) : ℝ)).indicator hB_meas)
        (integrable_finsetSum _ hsum_int) fun p => ?_
      by_cases hp : p ∈ B
      · simpa [hp] using hlow p hp
      · rw [Set.indicator_of_notMem hp]
        exact Finset.sum_nonneg fun t _ => ENNReal.toReal_nonneg
    have hLHS_eq : ∫ p, B.indicator (fun _ => ((W - m : ℕ) : ℝ)) p ∂μbH =
        ((W - m : ℕ) : ℝ) * (μbH B).toReal := by
      rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_comm]; rfl
    have hRHS_eq : ∫ p, (∑ t ∈ Finset.range W,
          (μSC { r : ΩS × CoinTape | (r, p) ∈ schedGoodSet G len sched t }).toReal) ∂μbH =
        ∑ t ∈ Finset.range W, ((μSC.prod μbH) (schedGoodSet G len sched t)).toReal := by
      rw [integral_finsetSum _ hsum_int]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hswap : MeasurableSet (Prod.swap ⁻¹' schedGoodSet G len sched t) :=
        (measurableSet_schedGoodSet G len sched t).preimage measurable_swap
      have heqM : ((μSC.prod μbH) (schedGoodSet G len sched t)).toReal =
          ((μbH.prod μSC) (Prod.swap ⁻¹' schedGoodSet G len sched t)).toReal := by
        rw [← Measure.measurePreserving_swap.measure_preimage hswap.nullMeasurableSet]
        congr 2
      rw [heqM, Measure.prod_apply hswap]
      rw [← integral_toReal (measurable_measure_prodMk_left hswap).aemeasurable
        (ae_of_all _ fun _ => lt_of_le_of_lt prob_le_one ENNReal.one_lt_top)]
      rfl
    linarith [hLHS_eq, hRHS_eq, hint_le]
  have hRHS_sum_bound :
      (∑ t ∈ Finset.range W, ((μSC.prod μbH) (schedGoodSet G len sched t)).toReal) ≤
      (W : ℝ) * (((T : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (len : ℕ)) :=
    (Finset.sum_le_sum hGood_real).trans_eq (by simp)
  have hdenomPos : (0 : ℝ) < ((W - m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hmW
  have hreal_bound : (μbH B).toReal ≤
      ((W : ℝ) / ((W - m : ℕ) : ℝ)) * (((T : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (len : ℕ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hdenomPos, mul_comm]
    exact hLHS_le.trans hRHS_sum_bound
  have hBneTop : μbH B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  rw [← ENNReal.ofReal_toReal hBneTop]
  have hRHS_enn : ENNReal.ofReal
      (((W : ℝ) / ((W - m : ℕ) : ℝ)) * (((T : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (len : ℕ))) =
      ((W : ENNReal) / ((W - m : ℕ) : ENNReal)) *
        (((T : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ (len : ℕ)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos hdenomPos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  exact (ENNReal.ofReal_le_ofReal hreal_bound).trans_eq hRHS_enn

/-- Doubled-window specialization `W = 2 * (m + 1)` of `precommitted_finite_horizon_joint_bound`. -/
theorem precommitted_doubled_window_joint_bound (G : UniformOracleGenerator) (len : ℕ+)
    {ΩS : Type*} [MeasurableSpace ΩS] (sched : PrecommittedSchedule ΩS) (m T : ℕ)
    (hT : ∀ (H' : Oracle) (coins : CoinTape) (hist : List (List Bool)),
      IsValidHistory len hist → hist.length < 2 * (m + 1) →
        interactiveCumulRawQueries G.desc H' coins len hist.reverse ≤ T) :
    ((uniformBitStringMeasure len).prod oracleMeasure)
      { p : Cslib.BitString len × Oracle |
        scheduledExpectedMistakesLT G p.2 len p.1 sched (2 * (m + 1)) ≤ (m : ℝ) } ≤
      2 * (((T : ENNReal) + 1) * (2 : ENNReal)⁻¹ ^ (len : ℕ)) := by
  have hmW : m < 2 * (m + 1) := by omega
  have hbase := precommitted_finite_horizon_joint_bound G len sched hmW hT
  have hratio : ((2 * (m + 1) : ℕ) : ENNReal) / ((2 * (m + 1) - m : ℕ) : ENNReal) ≤ 2 := by
    have hnat : 2 * (m + 1) - m = m + 2 := by omega
    rw [hnat, ENNReal.div_le_iff_le_mul]
    · norm_cast; omega
    · left; exact Nat.cast_ne_zero.mpr (by omega)
    · left; exact ENNReal.natCast_ne_top _
  exact hbase.trans (mul_le_mul_of_nonneg_right hratio (zero_le))

/-! ### Uniform precommitted schedulers (`def:precommitted-schedule`, `thm:schedule-robust`) -/

/-- Binary input `(len, t)` passed to a uniform oracle-free scheduler `Universal.Desc`. -/
@[expose] def schedInput (len t : ℕ+) : List ℕ :=
  (encPair encNat encNat (len.val, t.val)).map Bool.toNat

/-- Total positive-integer decoder for a uniform scheduler's output bits. -/
@[expose] def schedDecodeOut (out : List Bool) : ℕ+ :=
  let n := Decoder.nat.decode out
  if h : 0 < n then ⟨n, h⟩ else 1

/-- Index `Π_{λ, t}` emitted by a uniform scheduler description `d` on coin tape `coins`. -/
@[expose] noncomputable def schedSeq (d : Desc) (coins : CoinTape) (len : ℕ+) (t : ℕ+) : ℕ+ :=
  schedDecodeOut
    ((runHalting d (fun _ _ => false) coins (schedInput len t) 0).cfg.tapes.output.map (· != 0))

/-- Uniform precommitted scheduler (`def:precommitted-schedule`): one oracle-free probabilistic
Turing machine (`Universal.Desc`) halting on every `(len, t)` and coin tape and emitting a
permutation of `ℕ+` at every `(coins, len)`. -/
structure UniformScheduler where
  /-- Finite machine description. -/
  desc : Desc
  /-- Halts on every `(len, t)` and coin tape against the constant zero oracle. -/
  halts : ∀ (coins : CoinTape) (len t : ℕ+),
    HaltsOn desc (fun _ _ => false) coins (schedInput len t) 0
  /-- Realizes a bijection of `ℕ+` at every `(coins, len)`. -/
  bijective : ∀ (coins : CoinTape) (len : ℕ+), Function.Bijective (schedSeq desc coins len)

/-- `UniformScheduler` is countable via `UniformScheduler.desc`. -/
instance instCountableUniformScheduler : Countable UniformScheduler := by
  refine Function.Injective.countable (f := UniformScheduler.desc) ?_
  rintro ⟨d₁, h₁, b₁⟩ ⟨d₂, h₂, b₂⟩ rfl
  rfl

private theorem runHalting_descOfMachine_of_detOracleTime {k states : ℕ}
    (machine : MultiTapePTM k Bool (Fin states) (Fin 1)) (H : Oracle)
    (x outWord : List Bool) (time : ℕ)
    (hlaw : ∀ (State : Type) (oracle : Fin 1 × List Bool → StateT State PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (pure outWord : WordOracleComp (Fin 1) (List Bool)) s =
      ProbOracleComp.runWith oracle (machine.runOracle time x) s)
    (hhalt : ∀ (State : Type) (oracle : Fin 1 × List Bool → StateT State PMF (List Bool)) s,
      ∀ final ∈ (ProbOracleComp.runWith oracle
          (machine.runOracleConfigFrom time (machine.initialConfig x)) s).support,
        final.1.tapes.state = none)
    (coins : CoinTape) (offset0 : ℕ) :
    HaltsOn (descOfMachine machine) H coins (x.map Bool.toNat) offset0 ∧
      ((runHalting (descOfMachine machine) H coins (x.map Bool.toNat)
        offset0).cfg.tapes.output.map (· != 0)) = outWord := by
  let oracle : Fin 1 × List Bool → StateT Unit PMF (List Bool) :=
    fun p s => PMF.pure (taggedBoolOracle H p.2, s)
  let cs : List Bool := List.ofFn fun i : Fin time => coins (offset0 + i.val)
  have hmemUnif : cs ∈ (Cslib.BitString.uniformList time).support :=
    Cslib.BitString.mem_support_uniformList_iff.mpr List.length_ofFn
  let oracleSum := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle
  have hcoin : ∀ s : Unit,
      (OracleComp.interpret oracleSum (ProbOracleComp.sample (ProbComp.uniform Bool))).run s =
        (Cslib.Probability.PMF.uniformOfFintype Bool).map (fun bit => (bit, s)) := fun s => by
    have h := MultiTapePTM.run_interpret_sample_uniform_bool oracle s
    rwa [ProbOracleComp.runWith_eq_run_interpret] at h
  have heqCoins := MultiTapePTM.run_interpret_runConfigFrom_eq_coins machine
    (ProbOracleComp.sample (ProbComp.uniform Bool))
    (fun op word => ProbOracleComp.query (spec := fun _ : Fin 1 × List Bool => List Bool)
      (op, word))
    oracleSum hcoin time (machine.initialConfig x) ()
  have hrunEq : ProbOracleComp.runWith oracle (machine.runOracleConfigFrom time
      (machine.initialConfig x)) () =
      (Cslib.BitString.uniformList time).bind
        (fun l => PMF.pure (replayWithOracle machine H l (machine.initialConfig x), ())) := by
    rw [ProbOracleComp.runWith_eq_run_interpret]
    change (OracleComp.interpret oracleSum
      (machine.runConfigFrom (ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op word => ProbOracleComp.query (spec := fun _ : Fin 1 × List Bool => List Bool)
          (op, word))
        time (machine.initialConfig x))).run () = _
    rw [heqCoins]
    congr 1; funext l
    exact run_interpret_runConfigFromCoins_tagged machine H l (machine.initialConfig x)
  let finalCfg := replayWithOracle machine H cs (machine.initialConfig x)
  have hmemRun : (finalCfg, ()) ∈
      (ProbOracleComp.runWith oracle (machine.runOracleConfigFrom time
        (machine.initialConfig x)) ()).support := by
    rw [hrunEq, PMF.mem_support_bind_iff]
    exact ⟨cs, hmemUnif, by simp [finalCfg]⟩
  have hhaltFinal : finalCfg.tapes.state = none := hhalt Unit oracle () (finalCfg, ()) hmemRun
  have hmemOut : (finalCfg.tapes.output, ()) ∈
      (ProbOracleComp.runWith oracle (machine.runOracle time x) ()).support := by
    rw [runOracle_eq_map, ProbOracleComp.runWith_map, PMF.mem_support_map_iff]
    exact ⟨(finalCfg, ()), hmemRun, rfl⟩
  rw [← hlaw Unit oracle (), ProbOracleComp.runWith_pure, PMF.support_pure,
    Set.mem_singleton_iff] at hmemOut
  have houtEq : finalCfg.tapes.output = outWord := (Prod.mk.inj hmemOut).1
  have hstepCfg : (stepN (descOfMachine machine) H coins (x.map Bool.toNat) offset0 time).cfg =
      simCfg finalCfg := by
    rw [stepN_eq_iterate, initExecState_eq, simCfg_initialConfig]
    exact stepOne_iterate_descOfMachine machine H coins time offset0 (machine.initialConfig x) [] 0
  have hhaltState :
      (stepN (descOfMachine machine) H coins (x.map Bool.toNat) offset0 time).cfg.tapes.state =
        none := by
    rw [hstepCfg]; simp [hhaltFinal]
  refine ⟨⟨time, hhaltState⟩, ?_⟩
  rw [runHalting_eq_stepN_of_halted hhaltState, hstepCfg]
  simp only [simCfg_output, houtEq, List.map_map]
  conv_rhs => rw [← List.map_id outWord]
  exact List.map_congr_left fun bb _ => by cases bb <;> rfl

/-- Explicit deterministic uniform identity scheduler (`def:precommitted-schedule`), witnessing
non-vacuity of `UniformScheduler`. -/
noncomputable def idUniformScheduler : UniformScheduler := by
  classical
  let hppt : IsOraclePPTOn (Operation := Fin 1) (encPair encNat encNat) encNat
      (fun p : ℕ × ℕ => pure p.2) :=
    (ComputableInPolyTime.snd encNat encNat).isOraclePPTOn
  let hEx := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hppt
  let time := Classical.choose hEx
  let hcomp : ComputesOracleInTimeOn (Operation := Fin 1) (encPair encNat encNat) encNat time
      (fun p => pure p.2) := (Classical.choose_spec hEx).2
  let k := Classical.choose hcomp.2
  let hControlEx := Classical.choose_spec hcomp.2
  let Control := Classical.choose hControlEx
  have : Finite Control := Classical.choose (Classical.choose_spec hControlEx)
  have : Fintype Control := Fintype.ofFinite Control
  let machine := Classical.choose (Classical.choose_spec (Classical.choose_spec hControlEx))
  let hmachine :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hControlEx))
  let m' := reindexFinPTM machine
  let e := Fintype.equivFin Control
  have hmMap : ∀ x (t : ℕ), m'.runOracleConfigFrom t (m'.initialConfig x) =
      MultiTapeMachine.Config.mapState e <$>
        machine.runOracleConfigFrom t (machine.initialConfig x) := by
    intro x t
    have hinit : m'.initialConfig x =
        MultiTapeMachine.Config.mapState e (machine.initialConfig x) := by
      refine MultiTapeMachine.Config.ext ?_ rfl
      exact Cfg.ext rfl rfl rfl rfl rfl
    rw [hinit]
    exact MultiTapeMachine.runConfigFrom_mapState (Choose := ReaderT Bool Id)
      (spec := probOracleSpec (fun _ : Fin 1 × List Bool => List Bool)) machine m'
      (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
      (fun g choices => by simp only [Functor.map_map]; rfl)
      (fun op word => ProbOracleComp.query (op, word)) e
      (fun q inp work ans => by
        funext coin
        change (machine.tr (e.symm (e q)) inp work ans coin).mapState e =
          MultiTapeMachine.Action.mapState e (machine.tr q inp work ans coin)
        rw [Equiv.symm_apply_apply])
      t (machine.initialConfig x)
  have hlaw : ∀ (len t : ℕ+) (State : Type)
      (oracle : Fin 1 × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle (pure (encNat t.val) : WordOracleComp (Fin 1) (List Bool)) s =
      ProbOracleComp.runWith oracle
        (m'.runOracle (time (len.val, t.val)) (encPair encNat encNat (len.val, t.val))) s := by
    intro len t State oracle s
    have hm1 := (hmachine (len.val, t.val) State oracle s).1
    rw [runOracle_eq_map, hmMap, Functor.map_map]
    exact hm1
  have hhalt : ∀ (len t : ℕ+) (State : Type)
      (oracle : Fin 1 × List Bool → StateT State PMF (List Bool)) (s : State) final,
      final ∈ (ProbOracleComp.runWith oracle
        (m'.runOracleConfigFrom (time (len.val, t.val))
          (m'.initialConfig (encPair encNat encNat (len.val, t.val)))) s).support →
        final.1.tapes.state = none := by
    intro len t State oracle s final hf
    rw [hmMap, ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hf
    rcases hf with ⟨⟨f0, s'⟩, hf0, heq⟩
    have hnone := (hmachine (len.val, t.val) State oracle s).2 (f0, s') hf0
    have hf1 : final.1 = MultiTapeMachine.Config.mapState e f0 := (Prod.mk.inj heq).1.symm
    rw [hf1]
    simp only [MultiTapeMachine.Config.mapState, Cfg.mapState]
    have hnone' : f0.tapes.state = none := hnone
    rw [hnone']
    rfl
  exact
    { desc := descOfMachine m'
      halts := fun coins len t =>
        (runHalting_descOfMachine_of_detOracleTime m' (fun _ _ => false)
          (encPair encNat encNat (len.val, t.val)) (encNat t.val) (time (len.val, t.val))
          (hlaw len t) (hhalt len t) coins 0).1
      bijective := fun coins len => by
        have hid : schedSeq (descOfMachine m') coins len = id := by
          funext t
          have hout := (runHalting_descOfMachine_of_detOracleTime m' (fun _ _ => false)
            (encPair encNat encNat (len.val, t.val)) (encNat t.val) (time (len.val, t.val))
            (hlaw len t) (hhalt len t) coins 0).2
          change schedDecodeOut ((runHalting (descOfMachine m') (fun _ _ => false) coins
            (schedInput len t) 0).cfg.tapes.output.map (· != 0)) = t
          rw [show schedInput len t = (encPair encNat encNat (len.val, t.val)).map Bool.toNat
            from rfl, hout]
          have hdec : Decoder.nat.decode (encNat t.val) = t.val := Decoder.nat.decode_enc t.val
          dsimp only [schedDecodeOut]
          rw [hdec]
          exact PNat.eq (by simp [t.pos])
        rw [hid]
        exact Function.bijective_id }

/-- Convert any `UniformScheduler` at security parameter `len` into a
`PrecommittedSchedule CoinTape` under `coinMeasure` (`def:precommitted-schedule`). -/
@[expose] noncomputable def UniformScheduler.toPrecommittedSchedule (S : UniformScheduler)
    (len : ℕ+) : PrecommittedSchedule CoinTape where
  μS := coinMeasure
  isProb := inferInstance
  seq := fun coins => schedSeq S.desc coins len
  bijective := fun coins => S.bijective coins len
  measurable_coord := fun t i => by
    let g (st : ExecState S.desc (schedInput len t)) : Bool :=
      decide (schedDecodeOut (st.cfg.tapes.output.map (· != 0)) = i)
    have hm_step : ∀ n : ℕ, MeasurableSet { p : Oracle × CoinTape |
        schedDecodeOut ((stepN S.desc p.1 p.2 (schedInput len t) 0 n).cfg.tapes.output.map
          (· != 0)) = i } := fun n => by
      have hm := measurable_execTree_eval (execTreeSteps S.desc n
        (initExecState S.desc (schedInput len t) 0)) g
      have heq : { p : Oracle × CoinTape |
          schedDecodeOut ((stepN S.desc p.1 p.2 (schedInput len t) 0 n).cfg.tapes.output.map
            (· != 0)) = i } =
          (fun p : Oracle × CoinTape => g ((execTreeSteps S.desc n
            (initExecState S.desc (schedInput len t) 0)).eval p.1 p.2)) ⁻¹' {true} := by
        ext p; simp [g, stepN_eq_iterate, execTreeSteps_eval]
      rw [heq]; exact hm (measurableSet_singleton true)
    let zeroMap : CoinTape → Oracle × CoinTape := fun coins => (fun _ _ => false, coins)
    have hzm : Measurable zeroMap := measurable_const.prodMk measurable_id
    have heq_i : { coins : CoinTape | schedSeq S.desc coins len t = i } =
        ⋃ n : ℕ, zeroMap ⁻¹' (
          { p : Oracle × CoinTape | (stepN S.desc p.1 p.2 (schedInput len t) 0 n).cfg.tapes.state =
            none } ∩
          (⋂ k < n, { p : Oracle × CoinTape |
            (stepN S.desc p.1 p.2 (schedInput len t) 0 k).cfg.tapes.state ≠ none }) ∩
          { p : Oracle × CoinTape | schedDecodeOut ((stepN S.desc p.1 p.2
            (schedInput len t) 0 n).cfg.tapes.output.map (· != 0)) = i }) := by
      ext coins
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff,
        Set.mem_iInter, zeroMap, schedSeq]
      have hh := S.halts coins len t
      constructor
      · intro hiEq
        exact ⟨Nat.find hh, ⟨Nat.find_spec hh, fun k hk => Nat.find_min hh hk⟩,
          by rwa [← runHalting_eq_stepN_of_halted (Nat.find_spec hh)]⟩
      · rintro ⟨n, ⟨hn, _⟩, hout⟩
        rwa [runHalting_eq_stepN_of_halted hn]
    rw [heq_i]
    refine MeasurableSet.iUnion fun n => hzm ?_
    refine MeasurableSet.inter (MeasurableSet.inter
      (measurableSet_stepN_state_none S.desc (schedInput len t) 0 n)
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        (measurableSet_stepN_state_none S.desc (schedInput len t) 0 k).compl))
      (hm_step n)

/-! ### Schedule-robust exponential hardness (`thm:schedule-robust`) -/

/-- **Uniform exponential floor over all precommitted schedules (`thm:schedule-robust`)**:
given `q_G(λ, i) ≤ r_G(λ) * (i + 1)^d` and `0 < c < 1 / (d + 1)`, there exist `γ > 0` and
`lam0` independent of any precommitted schedule `sched` such that for every `λ ≥ lam0` and every
precommitted schedule `sched : PrecommittedSchedule ΩS`,
`P_{b, H}[ E_{G, Π}[mist_{< W_c}] ≤ m_c ] ≤ 2^{-γ λ}`. -/
theorem schedule_robust_uniform_bound (G : UniformOracleGenerator) {d : ℕ} {r : ℕ → ℕ}
    (hr : Cslib.PolynomiallyBounded r)
    (hcap : ∀ (H : Oracle) (coins : CoinTape) (len : ℕ+) (hist : List (List Bool)),
      IsValidHistory len hist →
        interactiveRoundRawQueries G.desc H coins len hist ≤ r len.val * (hist.length + 1) ^ d)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / ((d : ℝ) + 1)) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ lam0 : ℕ, ∀ {ΩS : Type*} [MeasurableSpace ΩS]
      (sched : PrecommittedSchedule ΩS) (len : ℕ+), lam0 ≤ len.val →
      ((uniformBitStringMeasure len).prod oracleMeasure).real
        { p : Cslib.BitString len × Oracle |
          scheduledExpectedMistakesLT G p.2 len p.1 sched
            (2 * (Nat.ceil ((2 : ℝ) ^ (c * (len : ℝ))) + 1)) ≤
            (Nat.ceil ((2 : ℝ) ^ (c * (len : ℝ))) : ℝ) } ≤
        (2 : ℝ) ^ (-γ * (len : ℝ)) := by
  let δ : ℝ := 1 - c * ((d : ℝ) + 1)
  have hδpos : 0 < δ := by
    dsimp only [δ]; rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)] at hc1; linarith
  let γ : ℝ := δ / 2
  have hγpos : 0 < γ := by positivity
  rw [polynomiallyBounded_iff_le] at hr
  obtain ⟨cr, dr, hcr⟩ := hr
  let C : ℝ := 2 * (((cr : ℝ) * (7 : ℝ) ^ (d + 1)) + 1)
  have hCpos : 0 < C := by positivity
  let base : ℝ := (2 : ℝ) ^ (-γ)
  have hbase_nn : 0 ≤ base := by positivity
  have hbase_lt1 : base < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ dr * base ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one dr hbase_nn hbase_lt1
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend (1 / (C * (2 : ℝ) ^ dr)) (by positivity)
  refine ⟨γ, hγpos, max N₀ 2, fun {ΩS} _ sched len hlen => ?_⟩
  let m := Nat.ceil ((2 : ℝ) ^ (c * (len : ℝ)))
  let W := 2 * (m + 1)
  let T := r len.val * (W + 1) ^ d.succ
  have hlenN₀ : N₀ ≤ len.val := le_trans (le_max_left _ _) hlen
  have hcapW : ∀ (H' : Oracle) (coins : CoinTape) (hist : List (List Bool)),
      IsValidHistory len hist → hist.length < W →
        interactiveCumulRawQueries G.desc H' coins len hist.reverse ≤ T := by
    intro H' coins hist hvalid hlt
    have hcumul := interactiveCumulRawQueries_le_of_polyQuery hcap H' coins len hist.reverse
      (by simpa using hvalid)
    have hrev : hist.reverse.length + 1 ≤ W + 1 := by rw [List.length_reverse]; omega
    exact hcumul.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrev (d + 1)))
  have hreal : ((uniformBitStringMeasure len).prod oracleMeasure).real
      { p : Cslib.BitString len × Oracle |
        scheduledExpectedMistakesLT G p.2 len p.1 sched W ≤ (m : ℝ) } ≤
      (2 : ℝ) * (((T : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (len : ℕ)) := by
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by norm_num) (ennreal_bound_ne_top' T len.val))
      (precommitted_doubled_window_joint_bound G len sched m T hcapW)
    simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_pow] using hto
  let E : ℝ := (2 : ℝ) ^ (c * (len : ℝ))
  have hE_ge1 : 1 ≤ E :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hc0.le (Nat.cast_nonneg _))
  have hm_le : (m : ℝ) < E + 1 := Nat.ceil_lt_add_one (by positivity)
  have hW_le : (W : ℝ) + 1 ≤ 7 * E := by
    have : (W : ℝ) + 1 = 2 * ((m : ℝ) + 1) + 1 := by push_cast [W]; ring
    linarith
  have hr_le : (r len.val : ℝ) ≤ (cr : ℝ) * ((len : ℝ) + 1) ^ dr := by exact_mod_cast hcr len.val
  have hlen1_le : (len : ℝ) + 1 ≤ 2 * (len : ℝ) := by
    have : (1 : ℝ) ≤ (len : ℝ) := by exact_mod_cast len.pos
    linarith
  have hT_le : (T : ℝ) + 1 ≤ (C / 2 * (2 : ℝ) ^ dr) * (len : ℝ) ^ dr * E ^ (d + 1) := by
    have hpowE : (W + 1 : ℝ) ^ (d + 1) ≤ (7 * E) ^ (d + 1) :=
      pow_le_pow_left₀ (by positivity) hW_le _
    have hpowLen : ((len : ℝ) + 1) ^ dr ≤ (2 * (len : ℝ)) ^ dr :=
      pow_le_pow_left₀ (by positivity) hlen1_le _
    have hTcast : (T : ℝ) = (r len.val : ℝ) * ((W : ℝ) + 1) ^ (d + 1) := by
      push_cast [T]; rfl
    have h1_le_term : 1 ≤ (len : ℝ) ^ dr * E ^ (d + 1) := by
      have hL1 : (1 : ℝ) ≤ (len : ℝ) ^ dr := one_le_pow₀ (by exact_mod_cast len.pos)
      have hE1 : (1 : ℝ) ≤ E ^ (d + 1) := one_le_pow₀ hE_ge1
      nlinarith
    calc (T : ℝ) + 1
        = (r len.val : ℝ) * ((W : ℝ) + 1) ^ (d + 1) + 1 := by rw [hTcast]
      _ ≤ (cr : ℝ) * ((len : ℝ) + 1) ^ dr * (7 * E) ^ (d + 1) + 1 := by gcongr
      _ ≤ (cr : ℝ) * (2 * (len : ℝ)) ^ dr * (7 * E) ^ (d + 1) + 1 := by gcongr
      _ = ((cr : ℝ) * (2 : ℝ) ^ dr * (7 : ℝ) ^ (d + 1)) * ((len : ℝ) ^ dr * E ^ (d + 1)) + 1 := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ ((cr : ℝ) * (2 : ℝ) ^ dr * (7 : ℝ) ^ (d + 1) + 1) * ((len : ℝ) ^ dr * E ^ (d + 1)) := by
          linarith
      _ ≤ (C / 2 * (2 : ℝ) ^ dr) * ((len : ℝ) ^ dr * E ^ (d + 1)) := by
          have hCdiv : C / 2 * (2 : ℝ) ^ dr =
              (cr : ℝ) * (2 : ℝ) ^ dr * (7 : ℝ) ^ (d + 1) + (2 : ℝ) ^ dr := by
            dsimp only [C]; ring
          have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ dr := one_le_pow₀ (by norm_num)
          nlinarith [show 0 ≤ (len : ℝ) ^ dr * E ^ (d + 1) by positivity]
      _ = (C / 2 * (2 : ℝ) ^ dr) * (len : ℝ) ^ dr * E ^ (d + 1) := by ring
  have hpowEq : E ^ (d + 1) * (2 : ℝ) ^ (-(len : ℝ)) =
      base ^ len.val * (2 : ℝ) ^ (-γ * (len : ℝ)) := by
    have hEpow : E ^ (d + 1) = (2 : ℝ) ^ ((c * ((d : ℝ) + 1)) * (len : ℝ)) := by
      dsimp only [E]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    have hbasePow : base ^ len.val = (2 : ℝ) ^ (-γ * (len : ℝ)) := by
      dsimp only [base]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [hEpow, hbasePow, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; dsimp only [γ, δ]; ring
  have hsmall : C * (2 : ℝ) ^ dr * ((len : ℝ) ^ dr * base ^ len.val) ≤ 1 := by
    have hdist := hN₀ len.val hlenN₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact (le_div_iff₀' (by positivity : 0 < C * (2 : ℝ) ^ dr)).mp hdist.le
  have hpowInv : (2 : ℝ)⁻¹ ^ (len : ℕ) = (2 : ℝ) ^ (-(len : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  calc ((uniformBitStringMeasure len).prod oracleMeasure).real _
      ≤ (2 : ℝ) * (((T : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (len : ℕ)) := hreal
    _ ≤ (2 : ℝ) * (((C / 2 * (2 : ℝ) ^ dr) * (len : ℝ) ^ dr * E ^ (d + 1)) *
          (2 : ℝ) ^ (-(len : ℝ))) := by rw [hpowInv]; gcongr
    _ = (C * (2 : ℝ) ^ dr * ((len : ℝ) ^ dr * base ^ len.val)) * (2 : ℝ) ^ (-γ * (len : ℝ)) := by
        calc (2 : ℝ) * (((C / 2 * (2 : ℝ) ^ dr) * (len : ℝ) ^ dr * E ^ (d + 1)) *
              (2 : ℝ) ^ (-(len : ℝ)))
            = C * (2 : ℝ) ^ dr * (len : ℝ) ^ dr * (E ^ (d + 1) * (2 : ℝ) ^ (-(len : ℝ))) := by
              ring
          _ = C * (2 : ℝ) ^ dr * (len : ℝ) ^ dr *
                (base ^ len.val * (2 : ℝ) ^ (-γ * (len : ℝ))) := by rw [hpowEq]
          _ = (C * (2 : ℝ) ^ dr * ((len : ℝ) ^ dr * base ^ len.val)) *
                (2 : ℝ) ^ (-γ * (len : ℝ)) := by ring
    _ ≤ 1 * (2 : ℝ) ^ (-γ * (len : ℝ)) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = (2 : ℝ) ^ (-γ * (len : ℝ)) := one_mul _

/-- Per-pair `(G, Π)` almost-sure exponential mistake floor (`thm:schedule-robust`): for any fixed
precommitted schedule family `Π`, almost surely over `H`, every sufficiently large `λ` admits some
`b ∈ {0, 1}^λ` with `E_{G, Π}[mist_{< W_c}] > ⌈2^{c λ}⌉ ≥ 2^{c λ}`. -/
theorem schedule_robust_per_schedule_as (G : UniformOracleGenerator) {d : ℕ} {r : ℕ → ℕ}
    (hr : Cslib.PolynomiallyBounded r)
    (hcap : ∀ (H : Oracle) (coins : CoinTape) (len : ℕ+) (hist : List (List Bool)),
      IsValidHistory len hist →
        interactiveRoundRawQueries G.desc H coins len hist ≤ r len.val * (hist.length + 1) ^ d)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / ((d : ℝ) + 1))
    {ΩS : ℕ+ → Type*} [∀ len, MeasurableSpace (ΩS len)]
    (schedFam : ∀ len : ℕ+, PrecommittedSchedule (ΩS len)) :
    ∃ E : Set Oracle, MeasurableSet E ∧ oracleMeasure E = 1 ∧
      E ⊆ { H : Oracle | ∃ Λ : ℕ, ∀ len : ℕ+, Λ ≤ len.val →
        ∃ b : Cslib.BitString len,
          (Nat.ceil ((2 : ℝ) ^ (c * (len : ℝ))) : ℝ) <
            scheduledExpectedMistakesLT G H len b (schedFam len)
              (2 * (Nat.ceil ((2 : ℝ) ^ (c * (len : ℝ))) + 1)) } := by
  classical
  obtain ⟨γ, hγpos, lam0, hjoint⟩ := schedule_robust_uniform_bound G hr hcap hc0 hc1
  let Easy (len : ℕ+) : Set (Cslib.BitString len × Oracle) :=
    { p | scheduledExpectedMistakesLT G p.2 len p.1 (schedFam len)
        (2 * (Nat.ceil ((2 : ℝ) ^ (c * (len : ℝ))) + 1)) ≤
        (Nat.ceil ((2 : ℝ) ^ (c * (len : ℝ))) : ℝ) }
  have hEasy_meas : ∀ len : ℕ+, MeasurableSet (Easy len) := fun len =>
    measurableSet_le (measurable_scheduledExpectedMistakesLT G len (schedFam len) _)
      measurable_const
  let f (len : ℕ+) (H : Oracle) : ℝ :=
    (uniformBitStringMeasure len).real { b : Cslib.BitString len | (b, H) ∈ Easy len }
  have hf_meas : ∀ len : ℕ+, Measurable (f len) := fun len =>
    (measurable_measure_prodMk_left ((hEasy_meas len).preimage measurable_swap)).ennreal_toReal
  have hf_int : ∀ len : ℕ+, Integrable (f len) oracleMeasure := fun len =>
    Integrable.of_mem_Icc 0 1 (hf_meas len).aemeasurable
      (ae_of_all _ fun H => ⟨ENNReal.toReal_nonneg,
        by simpa [f, Measure.real] using
          ENNReal.toReal_mono (by simp) (prob_le_one (μ := uniformBitStringMeasure len))⟩)
  have hf_exp : ∀ len : ℕ+, lam0 ≤ len.val →
      ∫ H, f len H ∂oracleMeasure ≤ (2 : ℝ) ^ (-γ * (len : ℝ)) := by
    intro len hlen
    have hton : ∫ H, f len H ∂oracleMeasure =
        ((uniformBitStringMeasure len).prod oracleMeasure).real (Easy len) := by
      have hswap : MeasurableSet (Prod.swap ⁻¹' Easy len) :=
        (hEasy_meas len).preimage measurable_swap
      have hprod : ((uniformBitStringMeasure len).prod oracleMeasure) (Easy len) =
          ∫⁻ H, uniformBitStringMeasure len (Prod.mk H ⁻¹' (Prod.swap ⁻¹' Easy len))
            ∂oracleMeasure := by
        rw [Measure.prod_apply_symm (hEasy_meas len)]; rfl
      dsimp only [f, Measure.real]
      rw [hprod, show (fun H : Oracle => ((uniformBitStringMeasure len)
          {b | (b, H) ∈ Easy len}).toReal) = fun H : Oracle =>
            ((uniformBitStringMeasure len) (Prod.mk H ⁻¹' (Prod.swap ⁻¹' Easy len))).toReal from
          rfl]
      rw [integral_toReal (μ := oracleMeasure)
        (measurable_measure_prodMk_left (ν := uniformBitStringMeasure len) hswap).aemeasurable
        (ae_of_all _ fun _ =>
          lt_of_le_of_lt (prob_le_one (μ := uniformBitStringMeasure len)) ENNReal.one_lt_top)]
    exact hton.trans_le (hjoint (schedFam len) len hlen)
  let Bad (n : ℕ) : Set Oracle :=
    if h : max lam0 2 ≤ n then
      { H : Oracle | (n : ℝ)⁻¹ ^ 2 ≤ f ⟨n, by omega⟩ H }
    else ∅
  have hBad_meas : ∀ n : ℕ, MeasurableSet (Bad n) := fun n => by
    dsimp only [Bad]; split_ifs
    · exact measurableSet_le measurable_const (hf_meas _)
    · exact MeasurableSet.empty
  have hBad_sum_le : ∀ n : ℕ, (oracleMeasure (Bad n)).toReal ≤
      (n : ℝ) ^ 2 * ((2 : ℝ) ^ (-γ)) ^ n := fun n => by
    by_cases h : max lam0 2 ≤ n
    · simp only [Bad, h, ↓reduceDIte]
      let len : ℕ+ := ⟨n, by omega⟩
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun H => ENNReal.toReal_nonneg (a := uniformBitStringMeasure len _))
        (hf_int len) ((n : ℝ)⁻¹ ^ 2)
      have hm_le : ((n : ℝ)⁻¹ ^ 2) * (oracleMeasure.real { H | (n : ℝ)⁻¹ ^ 2 ≤ f len H }) ≤
          (2 : ℝ) ^ (-γ * (n : ℝ)) :=
        hmarkov.trans (hf_exp len (le_trans (le_max_left _ _) h))
      have hposSq : (0 : ℝ) < (n : ℝ)⁻¹ ^ 2 := by
        have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        positivity
      have hdiv : oracleMeasure.real { H | (n : ℝ)⁻¹ ^ 2 ≤ f len H } ≤
          (n : ℝ) ^ 2 * ((2 : ℝ) ^ (-γ)) ^ n := by
        have h1 : oracleMeasure.real { H | (n : ℝ)⁻¹ ^ 2 ≤ f len H } ≤
            (2 : ℝ) ^ (-γ * (n : ℝ)) / ((n : ℝ)⁻¹ ^ 2) := (le_div_iff₀' hposSq).mpr hm_le
        have h2 : (2 : ℝ) ^ (-γ * (n : ℝ)) / ((n : ℝ)⁻¹ ^ 2) =
            (n : ℝ) ^ 2 * ((2 : ℝ) ^ (-γ)) ^ n := by
          rw [div_eq_mul_inv, inv_pow, inv_inv, mul_comm, Real.rpow_mul (by norm_num),
            Real.rpow_natCast]
        exact h1.trans_eq h2
      simpa [Measure.real, len] using hdiv
    · simp only [Bad, h, ↓reduceDIte, measure_empty, ENNReal.toReal_zero]; positivity
  have hbase_norm : ‖(2 : ℝ) ^ (-γ)‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsummReal : Summable (fun n : ℕ => (oracleMeasure (Bad n)).toReal) :=
    Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) hBad_sum_le
      (summable_pow_mul_geometric_of_norm_lt_one 2 hbase_norm)
  have hsummTop : (∑' n : ℕ, oracleMeasure (Bad n)) ≠ ∞ := by
    have hcoe : (fun n : ℕ => oracleMeasure (Bad n)) =
        fun n => ENNReal.ofReal (oracleMeasure (Bad n)).toReal := funext fun n =>
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)).symm
    rw [hcoe, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsummReal]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ H ∂oracleMeasure, ∀ᶠ n in Filter.atTop, H ∉ Bad n :=
    MeasureTheory.ae_eventually_notMem hsummTop
  let E : Set Oracle := { H : Oracle | ∀ᶠ n in Filter.atTop, H ∉ Bad n }
  have hEmeas : MeasurableSet E := by
    have heq : E = ⋃ m : ℕ, ⋂ (n : ℕ) (_ : m ≤ n), (Bad n)ᶜ := by
      ext H; simp [E, Filter.eventually_atTop]
    rw [heq]
    exact MeasurableSet.iUnion fun _ =>
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => (hBad_meas n).compl
  have hEone : oracleMeasure E = 1 :=
    (prob_compl_eq_zero_iff hEmeas).mp (ae_iff.mp hae)
  refine ⟨E, hEmeas, hEone, fun H hH => ?_⟩
  rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at hH
  obtain ⟨Λ₀, hΛ₀⟩ := hH
  refine ⟨max Λ₀ (max lam0 2), fun len hlen => ?_⟩
  have hnotBad : H ∉ Bad len.val := hΛ₀ len.val (le_trans (le_max_left _ _) hlen)
  have hge : max lam0 2 ≤ len.val := le_trans (le_max_right _ _) hlen
  simp only [Bad, hge, ↓reduceDIte, Set.mem_ofPred_eq, not_le] at hnotBad
  have hf_lt1 : f len H < 1 := by
    have h2 : (2 : ℝ) ≤ (len.val : ℝ) := by exact_mod_cast le_trans (le_max_right lam0 2) hge
    have hn1 : 1 < (len.val : ℝ) := by linarith
    have hpos : 0 < (len.val : ℝ) := by positivity
    have hinv : ((len.val : ℝ)⁻¹ ^ 2) < 1 := by
      rw [inv_pow]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
    exact hnotBad.trans hinv
  have hnotAll : ∃ b : Cslib.BitString len, (b, H) ∉ Easy len := by
    by_contra hall
    push Not at hall
    have hsub : { b : Cslib.BitString len | (b, H) ∈ Easy len } = Set.univ :=
      Set.eq_univ_of_forall hall
    have hf1 : f len H = 1 := by simp [f, hsub, Measure.real]
    linarith
  obtain ⟨b, hb⟩ := hnotAll
  exact ⟨b, lt_of_not_ge hb⟩

/-- Simultaneous oracle event for `thm:schedule-robust`: for every uniform polynomial-query
generator `G`, there exists `c_G > 0` such that for every uniform precommitted scheduler
`S : UniformScheduler`, for all sufficiently large `λ`, there exists `b ∈ {0, 1}^λ` whose
expected mistake count exceeds `2^{c_G λ}`. -/
@[expose] def schedRobustEvent : Set Oracle :=
  { H : Oracle |
    ∀ G : { G : UniformOracleGenerator // IsPolyQueryGenerator G },
      ∃ cG : ℝ, 0 < cG ∧ ∀ S : UniformScheduler, ∃ Λ : ℕ, ∀ len : ℕ+, Λ ≤ len.val →
        ∃ b : Cslib.BitString len,
          (2 : ℝ) ^ (cG * (len : ℝ)) <
            scheduledExpectedMistakesLT G.1 H len b (S.toPrecommittedSchedule len)
              (2 * (Nat.ceil ((2 : ℝ) ^ (cG * (len : ℝ))) + 1)) }

private theorem exists_measurable_schedRobustEvent :
    ∃ E : Set Oracle, MeasurableSet E ∧ oracleMeasure E = 1 ∧ E ⊆ schedRobustEvent := by
  classical
  have hpair : ∀ G : { G : UniformOracleGenerator // IsPolyQueryGenerator G },
      ∃ cG : ℝ, 0 < cG ∧ ∀ S : UniformScheduler,
        ∃ E : Set Oracle, MeasurableSet E ∧ oracleMeasure E = 1 ∧
          E ⊆ { H : Oracle | ∃ Λ : ℕ, ∀ len : ℕ+, Λ ≤ len.val →
            ∃ b : Cslib.BitString len,
              (2 : ℝ) ^ (cG * (len : ℝ)) <
                scheduledExpectedMistakesLT G.1 H len b (S.toPrecommittedSchedule len)
                  (2 * (Nat.ceil ((2 : ℝ) ^ (cG * (len : ℝ))) + 1)) } := by
    rintro ⟨G, dG, rG, hrG, hcapG⟩
    let cG : ℝ := 1 / (2 * ((dG : ℝ) + 1))
    have hc0 : 0 < cG := by positivity
    have hc1 : cG < 1 / ((dG : ℝ) + 1) := by
      dsimp only [cG]
      rw [div_lt_div_iff₀ (by positivity) (by positivity : (0 : ℝ) < (dG : ℝ) + 1)]
      nlinarith
    refine ⟨cG, hc0, fun S => ?_⟩
    obtain ⟨E, hEm, hEo, hEsub⟩ := schedule_robust_per_schedule_as G hrG hcapG hc0 hc1
      (fun len => S.toPrecommittedSchedule len)
    refine ⟨E, hEm, hEo, hEsub.trans fun H ⟨Λ, hΛ⟩ => ⟨Λ, fun len hlen => ?_⟩⟩
    obtain ⟨b, hb⟩ := hΛ len hlen
    exact ⟨b, lt_of_le_of_lt (Nat.le_ceil _) hb⟩
  choose cG hcGpos hS using hpair
  choose E hE_meas hE_one hE_sub using fun G S => hS G S
  let E_all : Set Oracle :=
    ⋂ G : { G : UniformOracleGenerator // IsPolyQueryGenerator G }, ⋂ S : UniformScheduler, E G S
  have hE_all_meas : MeasurableSet E_all :=
    MeasurableSet.iInter fun G => MeasurableSet.iInter fun S => hE_meas G S
  have hE_all_one : oracleMeasure E_all = 1 := by
    rw [← prob_compl_eq_zero_iff hE_all_meas]
    dsimp only [E_all]
    rw [Set.compl_iInter]
    refine measure_iUnion_null fun G => ?_
    rw [Set.compl_iInter]
    refine measure_iUnion_null fun S => ?_
    exact (prob_compl_eq_zero_iff (hE_meas G S)).mpr (hE_one G S)
  have hsub : E_all ⊆ schedRobustEvent := fun H hH G =>
    ⟨cG G, hcGpos G, fun S => hE_sub G S (Set.mem_iInter.mp (Set.mem_iInter.mp hH G) S)⟩
  exact ⟨E_all, hE_all_meas, hE_all_one, hsub⟩

/-- **Full-measure simultaneous schedule-robust exponential floor (`thm:schedule-robust`)**:
`oracleMeasure schedRobustEvent = 1`. -/
theorem oracleMeasure_schedRobustEvent_eq_one :
    oracleMeasure schedRobustEvent = 1 := by
  obtain ⟨E, _, hEone, hEsub⟩ := exists_measurable_schedRobustEvent
  exact le_antisymm prob_le_one (hEone ▸ measure_mono hEsub)

/-- **Simultaneous unbounded zero-mistake + schedule-robust exponential separation
(`thm:schedule-robust`, Section 4)**: on one probability-1 oracle event, unbounded generation
achieves zero mistakes under every complete distinct enumeration, while every uniform
polynomial-query generator suffers an exponential worst-case mistake floor simultaneously against
every uniform precommitted scheduler. -/
theorem simultaneous_schedule_robust_and_unbounded :
    ∃ E : Set Oracle, MeasurableSet E ∧ oracleMeasure E = 1 ∧
      (∀ H ∈ E, ∀ (len : ℕ+) (σ : ℕ+ → List Bool) (b : Cslib.BitString len),
        CompleteDistinctEnum (langOf H len b) σ →
          mistakesTotal (langOf H len b) σ
            (fun t => zeroMistakeStrategy H len (history σ t)) = 0) ∧
      (∀ H ∈ E, H ∈ schedRobustEvent) := by
  obtain ⟨E_sched, hEm, hEo, hEsub⟩ := exists_measurable_schedRobustEvent
  let E : Set Oracle := agreementEvent ∩ E_sched
  have hEmeas : MeasurableSet E := measurableSet_agreementEvent.inter hEm
  have hEone : oracleMeasure E = 1 := by
    rw [← prob_compl_eq_zero_iff hEmeas]
    rw [show Eᶜ = agreementEventᶜ ∪ E_schedᶜ from Set.compl_inter _ _]
    exact measure_union_null
      ((prob_compl_eq_zero_iff measurableSet_agreementEvent).mpr
        oracleMeasure_agreementEvent_eq_one)
      ((prob_compl_eq_zero_iff hEm).mpr hEo)
  refine ⟨E, hEmeas, hEone, ?_, fun H hH => hEsub hH.2⟩
  intro H hH len σ b hσ
  exact zero_total_mistakes_on_agreementEvent hH.1 len b hσ

end Papers.arxiv_2608_05029
