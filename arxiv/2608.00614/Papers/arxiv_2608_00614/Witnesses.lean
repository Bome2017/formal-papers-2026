module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Duc Nguyen, Tuyen Van Kieu, Khanh Van
   To, "Compact SAT and MaxSAT Encodings for Business-to-Business Meeting Scheduling with
   Idle-Time Balancing", arXiv:2608.00614, https://arxiv.org/abs/2608.00614. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00614.Defs
public import Papers.arxiv_2608_00614.DomainFiltering
public import Papers.arxiv_2608_00614.IdleTimeEncoding
public import Papers.arxiv_2608_00614.Optimization
public import Papers.arxiv_2608_00614.PrecedenceEncoding
import Mathlib.Tactic.FinCases

/-!
# Concrete Non-Degenerate Witnesses and Paper Examples

This module provides concrete, non-degenerate intended-domain instances witnessing joint
satisfiability of every main definition and theorem in `Papers.arxiv_2608_00614`, and formally
verifies the inline examples and Figure 1 constructions from `arXiv:2608.00614`:

* `sampleInstance`: a 3-meeting, 3-participant, 7-slot, capacity-2 instance with a 2-arc
  precedence chain `0 → 1 → 2` (so `R_E ≠ R_{E*}`), nontrivial `A_0 = {1, 3, 4, 7}` matching
  Figure 1(a), all three participants active (`|P★| = 3 ≥ 2`), and feasible schedules with
  positive idle-time range (`Δ_I = 4` and `Δ_I = 3`).
* `figure1a_cutIndex_witness`: confirms `cutIndex = 2`, suffix domain `[4, 7]`, and link clause
  `¬x_{1,4} ∨ ¬q_{0,2}` (`main.tex:204-222`).
* `sampleSchedule_idle_values`: confirms internal idle slots `1` for `{1, 3}` and `5` for
  `{1, 7}` (`main.tex:101`).
* `zeroRangeInstance`, `zeroRange_distinct_aggregates`: confirms that `[0, 0]` and `[5, 5]`
  both achieve `Δ_I = 0` while having aggregate idle times `0` and `10` (`main.tex:108`).
* `headline_joint_witness`: jointly instantiates Propositions 1–3, the span/range encoding,
  MaxSAT exactness, and bounded-SAT satisfiability on `sampleInstance`.
-/

public section

namespace Papers.arxiv_2608_00614

open Cslib.Logic.PL

/-! ### Non-Degenerate Benchmark Instance (`sampleInstance`) -/

/-- Precedence digraph `0 → 1 → 2` on `Fin 3`. -/
@[expose] def samplePrec : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

/-- Decidability of adjacency in `samplePrec`. -/
scoped instance instDecidableSamplePrec : DecidableRel samplePrec.Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)))

/-- Concrete non-degenerate B2B instance on `M = Fin 3`, `P = Fin 3`, `h = 7`, `K = 2`, with
meetings `0 = {0, 1}`, `1 = {1, 2}`, `2 = {0, 2}`, initial domains `D_0^0 = {1, 3, 4, 7}`
(Figure 1(a)), `D_1^0 = {1, 3, 4, 5}`, `D_2^0 = {2, 4, 7}`, and precedence chain `0 → 1 → 2`. -/
@[expose] def sampleInstance : B2BInstance (Fin 3) (Fin 3) where
  numSlots := 7
  capacity := 2
  participants
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {0, 2}
  card_participants := by
    intro m
    fin_cases m <;> decide
  initDomain
    | 0 => {1, 3, 4, 7}
    | 1 => {1, 3, 4, 5}
    | 2 => {2, 4, 7}
  initDomain_subset := by
    intro m
    fin_cases m <;> decide
  prec := samplePrec

/-- Decidability of adjacency in `sampleInstance.prec`. -/
scoped instance instDecidableSampleInstancePrec : DecidableRel sampleInstance.prec.Adj :=
  instDecidableSamplePrec

/-- Feasible schedule `0 ↦ 1, 1 ↦ 3, 2 ↦ 7` for `sampleInstance`. -/
@[expose] def sampleSchedule : Fin 3 → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 7

/-- Alternative feasible schedule `0 ↦ 1, 1 ↦ 4, 2 ↦ 7` with smaller idle-time range. -/
@[expose] def balancedSchedule : Fin 3 → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 7

/-- `samplePrec` is acyclic. -/
theorem samplePrec_isAcyclic : IsAcyclic samplePrec :=
  isAcyclic_of_schedule_order (S := sampleSchedule) fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [samplePrec, sampleSchedule] at hij ⊢

/-- `sampleSchedule` is feasible for `sampleInstance`. -/
theorem sampleSchedule_isFeasible : sampleInstance.IsFeasible sampleSchedule := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m; fin_cases m <;> decide
  · intro m m' hne _
    fin_cases m <;> fin_cases m' <;> simp_all [sampleSchedule]
  · intro t ht
    have hcard : (B2BInstance.meetingsAt sampleSchedule t).card ≤ 3 :=
      (Finset.card_le_univ _).trans (by simp)
    -- At most 1 meeting occurs at any slot because `1, 3, 7` are distinct.
    have hle1 : (B2BInstance.meetingsAt sampleSchedule t).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [B2BInstance.mem_meetingsAt] at ha hb
      fin_cases a <;> fin_cases b <;> simp [sampleSchedule] at ha hb ⊢ <;> omega
    exact hle1.trans (by decide)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [sampleInstance, samplePrec, sampleSchedule] at hij ⊢

/-- `balancedSchedule` is feasible for `sampleInstance`. -/
theorem balancedSchedule_isFeasible : sampleInstance.IsFeasible balancedSchedule := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m; fin_cases m <;> decide
  · intro m m' hne _
    fin_cases m <;> fin_cases m' <;> simp_all [balancedSchedule]
  · intro t _
    have hle1 : (B2BInstance.meetingsAt balancedSchedule t).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [B2BInstance.mem_meetingsAt] at ha hb
      fin_cases a <;> fin_cases b <;> simp [balancedSchedule] at ha hb ⊢ <;> omega
    exact hle1.trans (by decide)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [sampleInstance, samplePrec, balancedSchedule] at hij ⊢

/-- All three participants in `sampleInstance` are active (`|P★| = 3 ≥ 2`). -/
theorem sampleInstance_activeParticipants_card :
    sampleInstance.activeParticipants.card = 3 := by
  decide

/-- The longest path from `0` to `2` in `samplePrec` has length `2`, so `R_{E*}` contains
`(0, 2, 2) ∉ R_E`. -/
theorem sampleInstance_closure_strict :
    maxPathLen sampleInstance.prec 0 2 = 2 ∧
      (⟨0, 2, 2⟩ : PrecRel (Fin 3)) ∈ sampleInstance.closureRelations ∧
      (⟨0, 2, 2⟩ : PrecRel (Fin 3)) ∉ sampleInstance.directRelations := by
  have hmax : maxPathLen sampleInstance.prec 0 2 = 2 := by decide
  refine ⟨hmax, ?_, ?_⟩
  · rw [sampleInstance.mem_closureRelations]
    refine ⟨Relation.TransGen.trans (Relation.TransGen.single (Or.inl ⟨rfl, rfl⟩))
      (Relation.TransGen.single (Or.inr ⟨rfl, rfl⟩)), hmax.symm⟩
  · rw [sampleInstance.mem_directRelations]
    simp

/-- Paper example (`main.tex:101`): under `sampleSchedule`, participant `1` (slots `{1, 3}`) has
`1` internal idle slot, participant `0` (slots `{1, 7}`) has `5` internal idle slots, participant
`2` (slots `{3, 7}`) has `3`, giving `Δ_I = 4` and `I_Σ = 9`; while `balancedSchedule` lowers
`Δ_I` to `3`. -/
theorem sampleSchedule_idle_values :
    sampleInstance.internalIdle sampleSchedule 1 = 1 ∧
      sampleInstance.internalIdle sampleSchedule 0 = 5 ∧
      sampleInstance.internalIdle sampleSchedule 2 = 3 ∧
      sampleInstance.idleRange sampleSchedule = 4 ∧
      sampleInstance.aggregateIdle sampleSchedule = 9 ∧
      sampleInstance.idleRange balancedSchedule = 3 := by
  decide

/-- **Figure 1(a) witness (`main.tex:204-222`)**: for `A_0 = {1, 3, 4, 7}`, distance `d = 1`, and
successor slot `u = 4`, the cut index is `c = 2`, the suffix slots are `[4, 7]`
(`q_{0,2} = x_{0,4} ∨ x_{0,7}`), and `SparseSuffix` emits the link clause
`¬x_{1,4} ∨ ¬q_{0,2}`. -/
theorem figure1a_cutIndex_witness :
    cutIndex sampleInstance.initDomain 0 1 4 = 2 ∧
      (sortedDom sampleInstance.initDomain 0).drop 2 = [4, 7] ∧
      sparseSuffixLinkAt sampleInstance.initDomain ⟨0, 1, 1⟩ 4 =
        [[(.assign 1 4, false), (.suffix 0 2, false)]] := by
  have hdom0 : sortedDom sampleInstance.initDomain 0 = [1, 3, 4, 7] := by
    have hlen : (sortedDom sampleInstance.initDomain 0).length = 4 := by
      rw [length_sortedDom]
      decide
    have hpw := sortedDom_pairwise_lt sampleInstance.initDomain 0
    have hmem : ∀ x,
        x ∈ sortedDom sampleInstance.initDomain 0 ↔ x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 7 := by
      intro x
      rw [mem_sortedDom]
      simp [sampleInstance]
    rcases hlist : sortedDom sampleInstance.initDomain 0 with
      _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp [hlist] at hlen
    rw [hlist] at hpw hmem
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw
    have ha := (hmem a).mp (by simp)
    have hb := (hmem b).mp (by simp)
    have hc := (hmem c).mp (by simp)
    have hd := (hmem d).mp (by simp)
    have hab : a < b := hpw.1.1
    have hbc : b < c := hpw.2.1.1
    have hcd : c < d := hpw.2.2.1
    have hvals : a = 1 ∧ b = 3 ∧ c = 4 ∧ d = 7 := by omega
    rcases hvals with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  have hcut : cutIndex sampleInstance.initDomain 0 1 4 = 2 := by
    have hle2 : cutIndex sampleInstance.initDomain 0 1 4 ≤ 2 :=
      (cutIndex_le_iff sampleInstance.initDomain 0 1 4 (r := 2) (by rw [hdom0]; decide)).mpr
        (by simp [hdom0])
    have hnot1 : ¬ cutIndex sampleInstance.initDomain 0 1 4 ≤ 1 :=
      (cutIndex_le_iff sampleInstance.initDomain 0 1 4 (r := 1) (by rw [hdom0]; decide)).not.mpr
        (by simp [hdom0])
    omega
  refine ⟨hcut, by rw [hdom0]; rfl, ?_⟩
  have hcard : (sampleInstance.initDomain 0).card = 4 := by decide
  have hlink := sparseSuffixLinkAt_of_interior sampleInstance.initDomain ⟨0, 1, 1⟩ 4
    (by simp [hcut]) (by simp [hcut, hcard])
  simpa [hcut] using hlink

/-- **Figure 1(b) witness (`main.tex:202, 224-240`)**: for a participant with `|M_p| = 2`,
first occupied slot `t = 3`, and threshold `k = 1`, `t + |M_p| + k - 1 = 5`, so slots `{3, 5}`
give `I_p = 1 ≥ 1` while `{3, 4}` give `I_p = 0 < 1`. -/
theorem figure1b_span_threshold_witness :
    let S₅ : Fin 3 → ℕ := fun | 0 => 1 | 1 => 3 | 2 => 5
    let S₄ : Fin 3 → ℕ := fun | 0 => 1 | 1 => 3 | 2 => 4
    (sampleInstance.participantMeetings 2).card = 2 ∧
      3 + (sampleInstance.participantMeetings 2).card + 1 - 1 = 5 ∧
      sampleInstance.internalIdle S₅ 2 = 1 ∧
      sampleInstance.internalIdle S₄ 2 = 0 := by
  decide

/-! ### Paper Example: Zero Range with Distinct Aggregate Idle Times (`main.tex:108`) -/

/-- Instance with two active participants (`0` and `1`) and four passive partners (`2..5`),
illustrating `[0, 0]` vs. `[5, 5]` (`main.tex:108`). -/
@[expose] def zeroRangeInstance : B2BInstance (Fin 4) (Fin 6) where
  numSlots := 7
  capacity := 2
  participants
    | 0 => {0, 2}
    | 1 => {0, 3}
    | 2 => {1, 4}
    | 3 => {1, 5}
  card_participants := by
    intro m
    fin_cases m <;> decide
  initDomain _ := Finset.Icc 1 7
  initDomain_subset _ := Finset.Subset.rfl
  prec := ⊥

/-- Tight schedule giving idle counts `[0, 0]` (`Δ_I = 0`, `I_Σ = 0`). -/
@[expose] def zeroRangeTightSchedule : Fin 4 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | 3 => 2

/-- Spread schedule giving idle counts `[5, 5]` (`Δ_I = 0`, `I_Σ = 10`). -/
@[expose] def zeroRangeSpreadSchedule : Fin 4 → ℕ
  | 0 => 1
  | 1 => 7
  | 2 => 1
  | 3 => 7

/-- **Paper remark (`main.tex:108`)**: both `zeroRangeTightSchedule` and
`zeroRangeSpreadSchedule` are feasible and achieve `Δ_I = 0`, while their aggregate idle times
are `0` and `10` respectively. -/
theorem zeroRange_distinct_aggregates :
    zeroRangeInstance.IsFeasible zeroRangeTightSchedule ∧
      zeroRangeInstance.IsFeasible zeroRangeSpreadSchedule ∧
      zeroRangeInstance.idleRange zeroRangeTightSchedule = 0 ∧
      zeroRangeInstance.aggregateIdle zeroRangeTightSchedule = 0 ∧
      zeroRangeInstance.idleRange zeroRangeSpreadSchedule = 0 ∧
      zeroRangeInstance.aggregateIdle zeroRangeSpreadSchedule = 10 := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  · refine ⟨fun m ↦ by fin_cases m <;> decide, ?_, ?_, fun _ _ h ↦ False.elim h⟩
    · intro m m' hne hnd hEq
      fin_cases m <;> fin_cases m' <;>
        simp [zeroRangeInstance, zeroRangeTightSchedule] at hne hnd hEq
    · intro t _
      have hcard : (B2BInstance.meetingsAt zeroRangeTightSchedule t).card ≤ 2 := by
        have hsub : B2BInstance.meetingsAt zeroRangeTightSchedule t ⊆
            if t = 1 then {0, 2} else if t = 2 then {1, 3} else ∅ := by
          intro m hm
          rw [B2BInstance.mem_meetingsAt] at hm
          rw [← hm]
          fin_cases m <;> decide
        exact (Finset.card_le_card hsub).trans (by split_ifs <;> decide)
      exact hcard
  · refine ⟨fun m ↦ by fin_cases m <;> decide, ?_, ?_, fun _ _ h ↦ False.elim h⟩
    · intro m m' hne hnd hEq
      fin_cases m <;> fin_cases m' <;>
        simp [zeroRangeInstance, zeroRangeSpreadSchedule] at hne hnd hEq
    · intro t _
      have hcard : (B2BInstance.meetingsAt zeroRangeSpreadSchedule t).card ≤ 2 := by
        have hsub : B2BInstance.meetingsAt zeroRangeSpreadSchedule t ⊆
            if t = 1 then {0, 2} else if t = 7 then {1, 3} else ∅ := by
          intro m hm
          rw [B2BInstance.mem_meetingsAt] at hm
          rw [← hm]
          fin_cases m <;> decide
        exact (Finset.card_le_card hsub).trans (by split_ifs <;> decide)
      exact hcard

/-! ### Joint Non-Vacuity Witness Across All Main Theorems -/

/-- Joint intended-domain non-vacuity witness instantiating Algorithm 1 (Proposition 1),
`Filter-E` vs. `Filter-E*` convergence, `Direct-E` vs. `Closure-E*` (Proposition 2),
`Pairwise` vs. `SparseSuffix` (Proposition 3), MaxSAT exactness, and bounded-SAT satisfiability
simultaneously on `sampleInstance`. -/
theorem headline_joint_witness :
    ∃ D : Fin 3 → Finset ℕ,
      sampleInstance.filterDomains .closure = .reduced D ∧
      sampleInstance.filterDomains .direct = .reduced D ∧
      sampleInstance.filterPasses .closure ≤ sampleInstance.filterPasses .direct ∧
      sampleInstance.IsFeasibleOn D balancedSchedule ∧
      (∃ σ : EncodingVar (Fin 3) (Fin 3) → Bool,
        (sampleInstance.fullHardCNF D sampleInstance.closureRelations .sparseSuffix).eval σ =
          true ∧
        (sampleInstance.softIdleClauses D).countUnsat σ = 3) ∧
      (sampleInstance.boundedSATCNF D sampleInstance.closureRelations .sparseSuffix
        3).Satisfiable := by
  rcases sampleInstance.domain_preservation .closure balancedSchedule_isFeasible with
    ⟨D, hcl, hsub, hbalD⟩
  have hdir : sampleInstance.filterDomains .direct = .reduced D := by
    rw [← sampleInstance.filterDomains_closure_eq_direct samplePrec_isAcyclic]
    exact hcl
  have hpasses : sampleInstance.filterPasses .closure ≤ sampleInstance.filterPasses .direct :=
    sampleInstance.filterPasses_closure_le_direct samplePrec_isAcyclic hdir
  have hD_slots : ∀ m, D m ⊆ sampleInstance.slots := fun m ↦
    (hsub m).trans (sampleInstance.initDomain_subset m)
  have hRequiv : ∀ S, SatisfiesRelations sampleInstance.closureRelations S ↔
      sampleInstance.SatisfiesPrecedence S := fun S ↦ by
    rw [← sampleInstance.closure_equivalence samplePrec_isAcyclic,
      sampleInstance.satisfiesRelations_directRelations_iff]
  rcases sampleInstance.fullHardCNF_complete hD_slots hRequiv .sparseSuffix hbalD with
    ⟨σ, hsat, hcost⟩
  have hidle3 : sampleInstance.idleRange balancedSchedule = 3 :=
    sampleSchedule_idle_values.2.2.2.2.2
  have hsat3 :
      (sampleInstance.boundedSATCNF D sampleInstance.closureRelations .sparseSuffix
        3).Satisfiable :=
    (sampleInstance.boundedSAT_satisfiable_iff hD_slots hRequiv .sparseSuffix 3).mpr
      ⟨balancedSchedule, hbalD, le_of_eq hidle3⟩
  exact ⟨D, hcl, hdir, hpasses, hbalD, ⟨σ, hsat, hcost.trans hidle3⟩, hsat3⟩

end Papers.arxiv_2608_00614
