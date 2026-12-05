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

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Solution-Preserving Domain Filtering (Algorithm 1 and Proposition 1)

This module formalizes Section 4.1 (Algorithm 1 `alg:domains`, Proposition 1
`prop:domain-preservation`, and the `Full` vs. `Reduced` schedule correspondence) and the
Section 6.2 fixpoint convergence properties of `Filter-E` versus `Filter-E*` from
`arXiv:2608.00614`.

## Main definitions

* `FilterChoice`: selection between `Filter-E` (`.direct`) and `Filter-E*` (`.closure`).
* `FilterResult`: outcome of Algorithm 1 (`.infeasible` or `.reduced D`).
* `endpointFilterStep`, `B2BInstance.matchingFilterStep`, `B2BInstance.saturatedSlotStep`,
  `B2BInstance.filterPass`: the three filtering operators of Algorithm 1 and one combined pass.
* `B2BInstance.filterLoop`, `B2BInstance.filterDomains`, `B2BInstance.filterPasses`: the
  well-founded fixpoint loop of Algorithm 1 and its pass count.

## Main results

* `B2BInstance.endpointBoundOk_iff_min_max`: literal equivalence of `endpointBoundOk` with
  `t + d ≤ max D_j` and `min D_i + d ≤ u` on nonempty domains.
* `B2BInstance.filterPasses_le`: Algorithm 1 terminates in at most `N₀ = ∑_m |D_m^0|`
  value-deleting iterations (at most `N₀ + 1` total passes).
* `B2BInstance.domain_preservation`, `B2BInstance.infeasible_of_filterDomains_eq_infeasible`,
  `B2BInstance.isFeasibleOn_reduced_iff`: **Proposition 1 (`prop:domain-preservation`)**.
* `B2BInstance.full_reduced_schedule_correspondence`: one-to-one correspondence between feasible
  schedules under `Full` and `Reduced` domain representations (`main.tex:141`).
* `B2BInstance.filterDomains_closure_eq_direct`, `B2BInstance.filterPasses_closure_le_direct`:
  for acyclic `E`, `Filter-E` and `Filter-E*` reach the exact same outcome/fixpoint, and on
  reduced outcomes `Filter-E*` never uses more fixpoint passes than `Filter-E` (`main.tex:379`).
-/

public section

namespace Papers.arxiv_2608_00614

universe u v

/-- Choice of precedence relation set for Algorithm 1: `Filter-E` (`.direct`) or
`Filter-E*` (`.closure`). -/
inductive FilterChoice where
  /-- Use the direct precedence relation set `R_E`. -/
  | direct
  /-- Use the transitive-closure precedence relation set `R_{E*}`. -/
  | closure
deriving DecidableEq

/-- Output of Algorithm 1 (`alg:domains`): either proven `Infeasible` or reduced domains `{D_m}`. -/
inductive FilterResult (M : Type u) where
  /-- Algorithm 1 detected a directed cycle, empty domain, or overloaded slot. -/
  | infeasible
  /-- Algorithm 1 reached a fixpoint with reduced meeting domains `dom`. -/
  | reduced (dom : M → Finset ℕ)

section EndpointFilter

variable {M : Type u}

/-- Endpoint-bound compatibility condition for assigning meeting `m` to slot `t` under domains `D`
and distance-labeled precedence relations `R`. -/
@[expose] def EndpointBoundOk (R : Finset (PrecRel M)) (D : M → Finset ℕ) (m : M) (t : ℕ) :
    Prop :=
  (∀ r ∈ R, r.pred = m → ∃ u ∈ D r.succ, t + r.dist ≤ u) ∧
  (∀ r ∈ R, r.succ = m → ∃ s ∈ D r.pred, s + r.dist ≤ t)

instance instDecidableEndpointBoundOk [DecidableEq M] (R : Finset (PrecRel M))
    (D : M → Finset ℕ) (m : M) (t : ℕ) : Decidable (EndpointBoundOk R D m t) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- On nonempty domains, `EndpointBoundOk` coincides literally with the paper's inequalities
`t + d ≤ max D_j` and `min D_i + d ≤ u` (`main.tex:117`). -/
theorem endpointBoundOk_iff_min_max {R : Finset (PrecRel M)} {D : M → Finset ℕ}
    (hne : ∀ m', (D m').Nonempty) (m : M) (t : ℕ) :
    EndpointBoundOk R D m t ↔
      (∀ r ∈ R, r.pred = m → ¬ (t + r.dist > (D r.succ).max' (hne r.succ))) ∧
      (∀ r ∈ R, r.succ = m → ¬ ((D r.pred).min' (hne r.pred) + r.dist > t)) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun r hr hm ↦ ?_, fun r hr hm ↦ ?_⟩
    · rcases h1 r hr hm with ⟨u, hu, hle⟩
      have hmax := Finset.le_max' (D r.succ) u hu
      omega
    · rcases h2 r hr hm with ⟨s, hs, hle⟩
      have hmin := Finset.min'_le (D r.pred) s hs
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun r hr hm ↦ ?_, fun r hr hm ↦ ?_⟩
    · refine ⟨(D r.succ).max' (hne r.succ), Finset.max'_mem _ _, ?_⟩
      have := h1 r hr hm
      omega
    · refine ⟨(D r.pred).min' (hne r.pred), Finset.min'_mem _ _, ?_⟩
      have := h2 r hr hm
      omega

/-- One application of the endpoint-bound filter for relation set `R` (Algorithm 1, line 3). -/
@[expose] def endpointFilterStep [DecidableEq M] (R : Finset (PrecRel M))
    (D : M → Finset ℕ) (m : M) : Finset ℕ :=
  (D m).filter fun t ↦ EndpointBoundOk R D m t

/-- Membership characterization for `endpointFilterStep`. -/
theorem mem_endpointFilterStep [DecidableEq M] {R : Finset (PrecRel M)} {D : M → Finset ℕ}
    {m : M} {t : ℕ} :
    t ∈ endpointFilterStep R D m ↔ t ∈ D m ∧ EndpointBoundOk R D m t := by
  simp [endpointFilterStep]

/-- `endpointFilterStep` only removes values from domains. -/
theorem endpointFilterStep_subset [DecidableEq M] (R : Finset (PrecRel M))
    (D : M → Finset ℕ) (m : M) : endpointFilterStep R D m ⊆ D m :=
  Finset.filter_subset _ _

/-- `endpointFilterStep` is monotone in the domains `D`. -/
theorem endpointFilterStep_mono [DecidableEq M] (R : Finset (PrecRel M))
    {D₁ D₂ : M → Finset ℕ} (h : ∀ m, D₁ m ⊆ D₂ m) (m : M) :
    endpointFilterStep R D₁ m ⊆ endpointFilterStep R D₂ m := by
  intro t ht
  rw [mem_endpointFilterStep] at ht ⊢
  refine ⟨h m ht.1, fun r hr hm ↦ ?_, fun r hr hm ↦ ?_⟩
  · rcases ht.2.1 r hr hm with ⟨u, hu, hle⟩
    exact ⟨u, h r.succ hu, hle⟩
  · rcases ht.2.2 r hr hm with ⟨s, hs, hle⟩
    exact ⟨s, h r.pred hs, hle⟩

/-- `endpointFilterStep` preserves every schedule satisfying `R` within `D`. -/
theorem mem_endpointFilterStep_of_satisfies [DecidableEq M] {R : Finset (PrecRel M)}
    {D : M → Finset ℕ} {S : M → ℕ} (hD : ∀ m, S m ∈ D m) (hR : SatisfiesRelations R S) (m : M) :
    S m ∈ endpointFilterStep R D m := by
  rw [mem_endpointFilterStep]
  refine ⟨hD m, fun r hr hm ↦ ?_, fun r hr hm ↦ ?_⟩
  · refine ⟨S r.succ, hD r.succ, ?_⟩
    rw [← hm]
    exact hR r hr
  · refine ⟨S r.pred, hD r.pred, ?_⟩
    rw [← hm]
    exact hR r hr

/-- Total domain size `N(D) = ∑_m |D_m|`, used as the termination measure of Algorithm 1. -/
@[expose] def totalDomainSize [Fintype M] (D : M → Finset ℕ) : ℕ :=
  ∑ m : M, (D m).card

/-- Strict pointwise containment of domain families strictly decreases `totalDomainSize`. -/
theorem totalDomainSize_lt_of_subset_ne [Fintype M] {D₁ D₂ : M → Finset ℕ}
    (hsub : ∀ m, D₁ m ⊆ D₂ m) (hne : D₁ ≠ D₂) :
    totalDomainSize D₁ < totalDomainSize D₂ := by
  have hex : ∃ m, D₁ m ≠ D₂ m := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨m₀, hm₀⟩
  have hssub : D₁ m₀ ⊂ D₂ m₀ := ssubset_iff_subset_ne.mpr ⟨hsub m₀, hm₀⟩
  exact Finset.sum_lt_sum (fun m _ ↦ Finset.card_le_card (hsub m))
    ⟨m₀, Finset.mem_univ m₀, Finset.card_lt_card hssub⟩

/-- The set of meetings whose current domain is the singleton `{t}`. -/
@[expose] def forcedMeetings [Fintype M] (D : M → Finset ℕ) (t : ℕ) : Finset M :=
  Finset.univ.filter fun m ↦ D m = {t}

/-- Membership characterization for `forcedMeetings`. -/
@[simp] theorem mem_forcedMeetings [Fintype M] {D : M → Finset ℕ} {t : ℕ} {m : M} :
    m ∈ forcedMeetings D t ↔ D m = {t} := by
  simp [forcedMeetings]

/-- Pointwise order on `Option (M → Finset ℕ)` with `none` (infeasible) as bottom. -/
@[expose] def OptDomLe (o₁ o₂ : Option (M → Finset ℕ)) : Prop :=
  match o₁, o₂ with
  | none, _ => True
  | some _, none => False
  | some D₁, some D₂ => ∀ m, D₁ m ⊆ D₂ m

/-- Reflexivity of `OptDomLe`. -/
theorem optDomLe_refl (o : Option (M → Finset ℕ)) : OptDomLe o o := by
  cases o with
  | none => trivial
  | some D => intro m; exact Finset.Subset.rfl

/-- Transitivity of `OptDomLe`. -/
theorem optDomLe_trans {o₁ o₂ o₃ : Option (M → Finset ℕ)}
    (h₁ : OptDomLe o₁ o₂) (h₂ : OptDomLe o₂ o₃) : OptDomLe o₁ o₃ := by
  cases o₁ with
  | none => trivial
  | some D₁ =>
    cases o₂ with
    | none => exact False.elim h₁
    | some D₂ =>
      cases o₃ with
      | none => exact False.elim h₂
      | some D₃ => intro m; exact (h₁ m).trans (h₂ m)

end EndpointFilter

namespace B2BInstance

variable {M : Type u} {P : Type v}
variable [Fintype M] [DecidableEq M] [Fintype P] [DecidableEq P]

/-- Precedence relation set selected by `choice` (`R_E` or `R_{E*}`). -/
@[expose] def selectedRelations (inst : B2BInstance M P) [DecidableRel inst.prec.Adj]
    (choice : FilterChoice) : Finset (PrecRel M) :=
  match choice with
  | .direct => inst.directRelations
  | .closure => inst.closureRelations

/-- Selecting `.direct` yields `directRelations`. -/
@[simp] theorem selectedRelations_direct (inst : B2BInstance M P) [DecidableRel inst.prec.Adj] :
    inst.selectedRelations .direct = inst.directRelations := rfl

/-- Selecting `.closure` yields `closureRelations`. -/
@[simp] theorem selectedRelations_closure (inst : B2BInstance M P) [DecidableRel inst.prec.Adj] :
    inst.selectedRelations .closure = inst.closureRelations := rfl

/-- Per-participant complete matching support condition (Régin 1994; Algorithm 1, line 4):
assignment `(m, t)` has support for participant `p` under domains `D` if there exists a
conflict-free slot assignment of all meetings in `M_p` within `D` mapping `m` to `t`. -/
@[expose] def HasMatchingSupport (inst : B2BInstance M P) (D : M → Finset ℕ)
    (p : P) (m : M) (t : ℕ) : Prop :=
  ∃ f : M → ℕ, (∀ m' ∈ inst.participantMeetings p, f m' ∈ D m') ∧
    Set.InjOn f (inst.participantMeetings p : Set M) ∧ f m = t

/-- One application of the per-participant matching filter (Algorithm 1, line 4). -/
noncomputable def matchingFilterStep (inst : B2BInstance M P) (D : M → Finset ℕ)
    (m : M) : Finset ℕ :=
  @Finset.filter ℕ (fun t ↦ ∀ p ∈ inst.participants m, inst.HasMatchingSupport D p m t)
    (Classical.decPred _) (D m)

/-- Membership characterization for `matchingFilterStep`. -/
theorem mem_matchingFilterStep (inst : B2BInstance M P) {D : M → Finset ℕ} {m : M} {t : ℕ} :
    t ∈ inst.matchingFilterStep D m ↔
      t ∈ D m ∧ ∀ p ∈ inst.participants m, inst.HasMatchingSupport D p m t := by
  classical
  simp [matchingFilterStep]

/-- `matchingFilterStep` only removes values from domains. -/
theorem matchingFilterStep_subset (inst : B2BInstance M P) (D : M → Finset ℕ) (m : M) :
    inst.matchingFilterStep D m ⊆ D m := by
  intro t ht
  exact ((inst.mem_matchingFilterStep).mp ht).1

/-- `matchingFilterStep` is monotone in the domains `D`. -/
theorem matchingFilterStep_mono (inst : B2BInstance M P) {D₁ D₂ : M → Finset ℕ}
    (h : ∀ m, D₁ m ⊆ D₂ m) (m : M) :
    inst.matchingFilterStep D₁ m ⊆ inst.matchingFilterStep D₂ m := by
  intro t ht
  rw [inst.mem_matchingFilterStep] at ht ⊢
  refine ⟨h m ht.1, fun p hp ↦ ?_⟩
  rcases ht.2 p hp with ⟨f, hdom, hinj, hfm⟩
  exact ⟨f, fun m' hm' ↦ h m' (hdom m' hm'), hinj, hfm⟩

/-- `matchingFilterStep` preserves every schedule satisfying participant non-overlap within `D`. -/
theorem mem_matchingFilterStep_of_nonOverlap (inst : B2BInstance M P) {D : M → Finset ℕ}
    {S : M → ℕ} (hD : ∀ m, S m ∈ D m) (hno : inst.SatisfiesParticipantNonOverlap S) (m : M) :
    S m ∈ inst.matchingFilterStep D m := by
  rw [inst.mem_matchingFilterStep]
  exact ⟨hD m, fun p _ ↦ ⟨S, fun m' _ ↦ hD m', inst.injOn_participantMeetings hno p, rfl⟩⟩

/-- Contradiction predicate for Algorithm 1, line 5: some meeting has an empty domain or some slot
has more than `K` meetings forced to it. -/
@[expose] def HasContradiction (inst : B2BInstance M P) (D : M → Finset ℕ) : Prop :=
  (∃ m, D m = ∅) ∨ (∃ t, inst.capacity < (forcedMeetings D t).card)

/-- Saturated-slot propagation raw domain update: if `K` meetings are forced to slot `t`, remove
`t` from the domain of every meeting not forced to `{t}`. -/
@[expose] def saturatedSlotPrune (inst : B2BInstance M P) (D : M → Finset ℕ) (m : M) : Finset ℕ :=
  (D m).filter fun t ↦ ¬ ((forcedMeetings D t).card = inst.capacity ∧ m ∉ forcedMeetings D t)

/-- Membership characterization for `saturatedSlotPrune`. -/
theorem mem_saturatedSlotPrune (inst : B2BInstance M P) {D : M → Finset ℕ} {m : M} {t : ℕ} :
    t ∈ inst.saturatedSlotPrune D m ↔
      t ∈ D m ∧ ¬ ((forcedMeetings D t).card = inst.capacity ∧ m ∉ forcedMeetings D t) := by
  simp [saturatedSlotPrune]

/-- `saturatedSlotPrune` only removes values from domains. -/
theorem saturatedSlotPrune_subset (inst : B2BInstance M P) (D : M → Finset ℕ) (m : M) :
    inst.saturatedSlotPrune D m ⊆ D m :=
  Finset.filter_subset _ _

/-- Saturated-slot propagation and contradiction check (Algorithm 1, line 5). -/
noncomputable def saturatedSlotStep (inst : B2BInstance M P) (D : M → Finset ℕ) :
    Option (M → Finset ℕ) :=
  @ite _ (inst.HasContradiction D) (Classical.propDecidable _) none
    (let D' := inst.saturatedSlotPrune D
     @ite _ (inst.HasContradiction D') (Classical.propDecidable _) none (some D'))

/-- One full pass of the repeat-until loop of Algorithm 1 (`alg:domains`, lines 3–5). -/
noncomputable def filterPass (inst : B2BInstance M P) (R : Finset (PrecRel M))
    (D : M → Finset ℕ) : Option (M → Finset ℕ) :=
  inst.saturatedSlotStep (inst.matchingFilterStep (endpointFilterStep R D))

/-- If `saturatedSlotStep` succeeds, the resulting domains are subsets of `D` and free of empty
domains or overloaded slots. -/
theorem saturatedSlotStep_spec (inst : B2BInstance M P) {D D' : M → Finset ℕ}
    (h : inst.saturatedSlotStep D = some D') :
    (∀ m, D' m ⊆ D m) ∧ ¬ inst.HasContradiction D ∧ ¬ inst.HasContradiction D' := by
  classical
  unfold saturatedSlotStep at h
  dsimp only at h
  split_ifs at h with h1 h2
  have hEq : inst.saturatedSlotPrune D = D' := Option.some.inj h
  subst hEq
  exact ⟨inst.saturatedSlotPrune_subset D, h1, h2⟩

/-- If `filterPass` succeeds, every resulting domain is a subset of the input domain. -/
theorem filterPass_subset (inst : B2BInstance M P) {R : Finset (PrecRel M)} {D D' : M → Finset ℕ}
    (h : inst.filterPass R D = some D') (m : M) : D' m ⊆ D m := by
  have hspec := inst.saturatedSlotStep_spec h
  exact (hspec.1 m).trans ((inst.matchingFilterStep_subset _ m).trans
    (endpointFilterStep_subset R D m))

/-- A feasible schedule contained in `D` cannot trigger `HasContradiction D`. -/
theorem not_hasContradiction_of_feasible (inst : B2BInstance M P) {D : M → Finset ℕ} {S : M → ℕ}
    (hsub : ∀ m, D m ⊆ inst.initDomain m) (hD : ∀ m, S m ∈ D m)
    (hcap : inst.SatisfiesCapacity S) : ¬ inst.HasContradiction D := by
  rintro (⟨m, hm⟩ | ⟨t, ht⟩)
  · have := hD m
    simp [hm] at this
  · have hne : (forcedMeetings D t).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨m₀, hm₀⟩
    have hm₀_eq : D m₀ = {t} := (mem_forcedMeetings).mp hm₀
    have ht_slots : t ∈ inst.slots := by
      have ht_mem : t ∈ D m₀ := by simp [hm₀_eq]
      exact inst.initDomain_subset m₀ (hsub m₀ ht_mem)
    have hforced_sub : forcedMeetings D t ⊆ meetingsAt S t := by
      intro m hm
      have hDm : D m = {t} := (mem_forcedMeetings).mp hm
      have hSm := hD m
      rw [hDm, Finset.mem_singleton] at hSm
      exact (mem_meetingsAt).mpr hSm
    have hle1 : (forcedMeetings D t).card ≤ (meetingsAt S t).card :=
      Finset.card_le_card hforced_sub
    have hle2 : (meetingsAt S t).card ≤ inst.capacity := hcap t ht_slots
    omega

/-- `saturatedSlotStep` preserves every feasible schedule contained in `D`. -/
theorem saturatedSlotStep_preserves (inst : B2BInstance M P) {D : M → Finset ℕ} {S : M → ℕ}
    (hsub : ∀ m, D m ⊆ inst.initDomain m) (hD : ∀ m, S m ∈ D m)
    (hcap : inst.SatisfiesCapacity S) :
    ∃ D', inst.saturatedSlotStep D = some D' ∧ (∀ m, D' m ⊆ D m) ∧ (∀ m, S m ∈ D' m) := by
  have hnc1 : ¬ inst.HasContradiction D := inst.not_hasContradiction_of_feasible hsub hD hcap
  have hD' : ∀ m, S m ∈ inst.saturatedSlotPrune D m := by
    intro m
    rw [inst.mem_saturatedSlotPrune]
    refine ⟨hD m, ?_⟩
    rintro ⟨hcard, hnotmem⟩
    have ht_slots : S m ∈ inst.slots := inst.initDomain_subset m (hsub m (hD m))
    have hforced_sub : forcedMeetings D (S m) ⊆ meetingsAt S (S m) := by
      intro m' hm'
      have hDm' : D m' = {S m} := (mem_forcedMeetings).mp hm'
      have hSm' := hD m'
      rw [hDm', Finset.mem_singleton] at hSm'
      exact (mem_meetingsAt).mpr hSm'
    have hinsert_sub : insert m (forcedMeetings D (S m)) ⊆ meetingsAt S (S m) :=
      Finset.insert_subset_iff.mpr ⟨(mem_meetingsAt).mpr rfl, hforced_sub⟩
    have hcard_ins : (insert m (forcedMeetings D (S m))).card = inst.capacity + 1 := by
      rw [Finset.card_insert_of_notMem hnotmem, hcard]
    have hle1 : (insert m (forcedMeetings D (S m))).card ≤ (meetingsAt S (S m)).card :=
      Finset.card_le_card hinsert_sub
    have hle2 : (meetingsAt S (S m)).card ≤ inst.capacity := hcap (S m) ht_slots
    omega
  have hsub' : ∀ m, inst.saturatedSlotPrune D m ⊆ inst.initDomain m :=
    fun m ↦ (inst.saturatedSlotPrune_subset D m).trans (hsub m)
  have hnc2 : ¬ inst.HasContradiction (inst.saturatedSlotPrune D) :=
    inst.not_hasContradiction_of_feasible hsub' hD' hcap
  refine ⟨inst.saturatedSlotPrune D, ?_, inst.saturatedSlotPrune_subset D, hD'⟩
  classical
  simp [saturatedSlotStep, hnc1, hnc2]

/-- One pass of Algorithm 1 preserves every feasible schedule satisfying `R` within `D`. -/
theorem filterPass_preserves (inst : B2BInstance M P) {R : Finset (PrecRel M)}
    {D : M → Finset ℕ} {S : M → ℕ}
    (hsub : ∀ m, D m ⊆ inst.initDomain m) (hD : ∀ m, S m ∈ D m)
    (hno : inst.SatisfiesParticipantNonOverlap S) (hcap : inst.SatisfiesCapacity S)
    (hR : SatisfiesRelations R S) :
    ∃ D', inst.filterPass R D = some D' ∧ (∀ m, D' m ⊆ D m) ∧ (∀ m, S m ∈ D' m) := by
  have hD1 : ∀ m, S m ∈ endpointFilterStep R D m :=
    fun m ↦ mem_endpointFilterStep_of_satisfies hD hR m
  have hD2 : ∀ m, S m ∈ inst.matchingFilterStep (endpointFilterStep R D) m :=
    fun m ↦ inst.mem_matchingFilterStep_of_nonOverlap hD1 hno m
  have hsub2 : ∀ m, inst.matchingFilterStep (endpointFilterStep R D) m ⊆ inst.initDomain m :=
    fun m ↦ (inst.matchingFilterStep_subset _ m).trans
      ((endpointFilterStep_subset R D m).trans (hsub m))
  rcases inst.saturatedSlotStep_preserves hsub2 hD2 hcap with ⟨D', hstep, hsubD', hSD'⟩
  refine ⟨D', hstep, fun m ↦ (hsubD' m).trans ((inst.matchingFilterStep_subset _ m).trans
    (endpointFilterStep_subset R D m)), hSD'⟩

/-- Monotonicity of `saturatedSlotStep` with respect to `OptDomLe`. -/
theorem saturatedSlotStep_mono (inst : B2BInstance M P) {D₁ D₂ : M → Finset ℕ}
    (h : ∀ m, D₁ m ⊆ D₂ m) :
    OptDomLe (inst.saturatedSlotStep D₁) (inst.saturatedSlotStep D₂) := by
  have forced_sub : ∀ {A B : M → Finset ℕ}, (∀ m, A m ⊆ B m) → ¬ inst.HasContradiction A →
      (∀ t, forcedMeetings B t ⊆ forcedMeetings A t) ∧ ¬ inst.HasContradiction B := by
    intro A B hAB hncA
    have hneA : ∀ m, (A m).Nonempty := by
      intro m
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hncA (Or.inl ⟨m, hemp⟩)
    have hcapA : ∀ t, (forcedMeetings A t).card ≤ inst.capacity := by
      intro t
      by_contra hgt
      push Not at hgt
      exact hncA (Or.inr ⟨t, hgt⟩)
    have hfsub : ∀ t, forcedMeetings B t ⊆ forcedMeetings A t := by
      intro t m hm
      have hBm : B m = {t} := (mem_forcedMeetings).mp hm
      have hAm_sub : A m ⊆ {t} := by simpa [hBm] using hAB m
      rcases Finset.subset_singleton_iff.mp hAm_sub with hemp | heq
      · exfalso
        exact hncA (Or.inl ⟨m, hemp⟩)
      · exact (mem_forcedMeetings).mpr heq
    refine ⟨hfsub, ?_⟩
    rintro (⟨m, hm⟩ | ⟨t, ht⟩)
    · have := (hneA m).mono (hAB m)
      simp [hm] at this
    · have := Finset.card_le_card (hfsub t)
      have := hcapA t
      omega
  cases hs1 : inst.saturatedSlotStep D₁ with
  | none => trivial
  | some D'₁ =>
    have hspec1 := inst.saturatedSlotStep_spec hs1
    have hD'₁_eq : D'₁ = inst.saturatedSlotPrune D₁ := by
      classical
      unfold saturatedSlotStep at hs1
      simp only [hspec1.2.1, ↓reduceIte] at hs1
      split_ifs at hs1 with h2
      exact (Option.some.inj hs1).symm
    obtain ⟨hfsub, hnc2⟩ := forced_sub h hspec1.2.1
    have hcap1 : ∀ t, (forcedMeetings D₁ t).card ≤ inst.capacity := by
      intro t
      by_contra hgt
      push Not at hgt
      exact hspec1.2.1 (Or.inr ⟨t, hgt⟩)
    have hprune_sub : ∀ m, inst.saturatedSlotPrune D₁ m ⊆ inst.saturatedSlotPrune D₂ m := by
      intro m t ht
      rw [inst.mem_saturatedSlotPrune] at ht ⊢
      refine ⟨h m ht.1, ?_⟩
      rintro ⟨hcard2, hnotmem2⟩
      have hfeq : forcedMeetings D₂ t = forcedMeetings D₁ t :=
        Finset.eq_of_subset_of_card_le (hfsub t) (by have := hcap1 t; omega)
      exact ht.2 ⟨by rw [← hfeq, hcard2], by rw [← hfeq]; exact hnotmem2⟩
    have hnc2' : ¬ inst.HasContradiction (inst.saturatedSlotPrune D₂) := by
      have hnc1' : ¬ inst.HasContradiction (inst.saturatedSlotPrune D₁) := by
        simpa [hD'₁_eq] using hspec1.2.2
      exact (forced_sub hprune_sub hnc1').2
    have hs2 : inst.saturatedSlotStep D₂ = some (inst.saturatedSlotPrune D₂) := by
      classical
      simp [saturatedSlotStep, hnc2, hnc2']
    rw [hs2, hD'₁_eq]
    exact hprune_sub

/-- Monotonicity of `filterPass` in the domains `D`. -/
theorem filterPass_mono (inst : B2BInstance M P) (R : Finset (PrecRel M))
    {D₁ D₂ : M → Finset ℕ} (h : ∀ m, D₁ m ⊆ D₂ m) :
    OptDomLe (inst.filterPass R D₁) (inst.filterPass R D₂) :=
  inst.saturatedSlotStep_mono fun m ↦
    inst.matchingFilterStep_mono (endpointFilterStep_mono R h) m

/-- For acyclic `E`, `endpointFilterStep R_{E*}` is at least as strong as
`endpointFilterStep R_E`. -/
theorem endpointFilterStep_closure_subset_direct (inst : B2BInstance M P)
    [DecidableRel inst.prec.Adj] (hacyc : IsAcyclic inst.prec) (D : M → Finset ℕ) (m : M) :
    endpointFilterStep inst.closureRelations D m ⊆ endpointFilterStep inst.directRelations D m := by
  intro t ht
  rw [mem_endpointFilterStep] at ht ⊢
  refine ⟨ht.1, fun r hr hm ↦ ?_, fun r hr hm ↦ ?_⟩
  · rcases (inst.mem_directRelations).mp hr with ⟨hadj, hdist⟩
    have hcl : (⟨r.pred, r.succ, maxPathLen inst.prec r.pred r.succ⟩ : PrecRel M) ∈
        inst.closureRelations :=
      (inst.mem_closureRelations).mpr ⟨Relation.TransGen.single hadj, rfl⟩
    rcases ht.2.1 _ hcl hm with ⟨u, hu, hle⟩
    have hge := one_le_maxPathLen_of_adj hacyc hadj
    exact ⟨u, hu, by dsimp only at hle; omega⟩
  · rcases (inst.mem_directRelations).mp hr with ⟨hadj, hdist⟩
    have hcl : (⟨r.pred, r.succ, maxPathLen inst.prec r.pred r.succ⟩ : PrecRel M) ∈
        inst.closureRelations :=
      (inst.mem_closureRelations).mpr ⟨Relation.TransGen.single hadj, rfl⟩
    rcases ht.2.2 _ hcl hm with ⟨s, hs, hle⟩
    have hge := one_le_maxPathLen_of_adj hacyc hadj
    exact ⟨s, hs, by dsimp only at hle; omega⟩

/-- For acyclic `E`, one pass of `Filter-E*` produces domains contained in (or rejecting before)
one pass of `Filter-E`. -/
theorem filterPass_closure_le_direct (inst : B2BInstance M P) [DecidableRel inst.prec.Adj]
    (hacyc : IsAcyclic inst.prec) (D : M → Finset ℕ) :
    OptDomLe (inst.filterPass inst.closureRelations D) (inst.filterPass inst.directRelations D) :=
  inst.saturatedSlotStep_mono fun m ↦
    inst.matchingFilterStep_mono (inst.endpointFilterStep_closure_subset_direct hacyc D) m

/-- For acyclic `E`, any nonempty fixpoint of `endpointFilterStep R_E` is also a fixpoint of
`endpointFilterStep R_{E*}` (Section 6.2, `main.tex:379`). -/
theorem endpointFilterStep_closure_eq_of_direct_eq (inst : B2BInstance M P)
    [DecidableRel inst.prec.Adj] {D : M → Finset ℕ}
    (hne : ∀ m, (D m).Nonempty) (hfix : endpointFilterStep inst.directRelations D = D) :
    endpointFilterStep inst.closureRelations D = D := by
  funext m
  apply Finset.Subset.antisymm (endpointFilterStep_subset _ _ _)
  intro t ht
  rw [mem_endpointFilterStep]
  -- First prove min/max separation along every direct arc, then along every walk.
  have harc : ∀ a b, inst.prec.Adj a b →
      (D a).max' (hne a) + 1 ≤ (D b).max' (hne b) ∧
        (D a).min' (hne a) + 1 ≤ (D b).min' (hne b) := by
    intro a b hab
    have hrel : (⟨a, b, 1⟩ : PrecRel M) ∈ inst.directRelations :=
      (inst.mem_directRelations).mpr ⟨hab, rfl⟩
    have hmax_mem : (D a).max' (hne a) ∈ endpointFilterStep inst.directRelations D a := by
      rw [hfix]
      exact Finset.max'_mem _ _
    rcases ((mem_endpointFilterStep).mp hmax_mem).2.1 _ hrel rfl with ⟨u, hu, hle⟩
    have hmin_mem : (D b).min' (hne b) ∈ endpointFilterStep inst.directRelations D b := by
      rw [hfix]
      exact Finset.min'_mem _ _
    rcases ((mem_endpointFilterStep).mp hmin_mem).2.2 _ hrel rfl with ⟨s, hs, hle2⟩
    have hu_le := Finset.le_max' (D b) u hu
    have hs_le := Finset.min'_le (D a) s hs
    dsimp only at hle hle2
    exact ⟨by omega, by omega⟩
  have hwalk_bounds : ∀ d a b, HasWalkOfLen inst.prec d a b →
      (D a).max' (hne a) + d ≤ (D b).max' (hne b) ∧
        (D a).min' (hne a) + d ≤ (D b).min' (hne b) := by
    intro d
    induction d with
    | zero =>
      intro a b hEq
      subst hEq
      exact ⟨le_rfl, le_rfl⟩
    | succ d ih =>
      intro a b ⟨k, hak, hkb⟩
      have h1 := harc a k hak
      have h2 := ih k b hkb
      exact ⟨by omega, by omega⟩
  refine ⟨ht, fun r hr hm ↦ ?_, fun r hr hm ↦ ?_⟩
  · rcases (inst.mem_closureRelations).mp hr with ⟨hreach, hdist⟩
    have hspec := maxPathLen_spec hreach
    rw [← hdist] at hspec
    have hbd := (hwalk_bounds r.dist r.pred r.succ hspec.2).1
    refine ⟨(D r.succ).max' (hne r.succ), Finset.max'_mem _ _, ?_⟩
    have ht_le : t ≤ (D r.pred).max' (hne r.pred) :=
      Finset.le_max' (D r.pred) t (hm ▸ ht)
    omega
  · rcases (inst.mem_closureRelations).mp hr with ⟨hreach, hdist⟩
    have hspec := maxPathLen_spec hreach
    rw [← hdist] at hspec
    have hbd := (hwalk_bounds r.dist r.pred r.succ hspec.2).2
    refine ⟨(D r.pred).min' (hne r.pred), Finset.min'_mem _ _, ?_⟩
    have hmin_le : (D r.succ).min' (hne r.succ) ≤ t :=
      Finset.min'_le (D r.succ) t (hm ▸ ht)
    omega

/-- For acyclic `E`, `filterPass R_E` and `filterPass R_{E*}` have the exact same fixpoints. -/
theorem filterPass_direct_eq_self_iff_closure (inst : B2BInstance M P)
    [DecidableRel inst.prec.Adj] (hacyc : IsAcyclic inst.prec) (D : M → Finset ℕ) :
    inst.filterPass inst.directRelations D = some D ↔
      inst.filterPass inst.closureRelations D = some D := by
  constructor
  · intro hdir
    have hspec := inst.saturatedSlotStep_spec hdir
    have hne : ∀ m, (D m).Nonempty := by
      intro m
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hspec.2.2 (Or.inl ⟨m, hemp⟩)
    have hep : endpointFilterStep inst.directRelations D = D := by
      funext m
      apply Finset.Subset.antisymm (endpointFilterStep_subset _ _ _)
      exact (hspec.1 m).trans (inst.matchingFilterStep_subset _ m)
    have hep_cl := inst.endpointFilterStep_closure_eq_of_direct_eq hne hep
    simpa [filterPass, hep, hep_cl] using hdir
  · intro hcl
    have hspec := inst.saturatedSlotStep_spec hcl
    have hep_cl : endpointFilterStep inst.closureRelations D = D := by
      funext m
      apply Finset.Subset.antisymm (endpointFilterStep_subset _ _ _)
      exact (hspec.1 m).trans (inst.matchingFilterStep_subset _ m)
    have hep_dir : endpointFilterStep inst.directRelations D = D := by
      funext m
      apply Finset.Subset.antisymm (endpointFilterStep_subset _ _ _)
      have hsub := inst.endpointFilterStep_closure_subset_direct hacyc D m
      rwa [hep_cl] at hsub
    simpa [filterPass, hep_cl, hep_dir] using hcl

/-! ### Algorithm 1 Fixpoint Loop and Proposition 1 -/

/-- The repeat-until fixpoint loop of Algorithm 1 (`alg:domains`), returning the `FilterResult`
together with the total number of passes executed (including the final fixpoint-confirming pass).
Termination is proved via the strict decrease of `totalDomainSize`. -/
noncomputable def filterLoop (inst : B2BInstance M P) (R : Finset (PrecRel M))
    (D : M → Finset ℕ) : FilterResult M × ℕ :=
  match h : inst.filterPass R D with
  | none => (.infeasible, 1)
  | some D' =>
    if hEq : D' = D then
      (.reduced D, 1)
    else
      have hdec : totalDomainSize D' < totalDomainSize D :=
        totalDomainSize_lt_of_subset_ne (inst.filterPass_subset h) hEq
      let res := inst.filterLoop R D'
      (res.1, res.2 + 1)
termination_by totalDomainSize D

/-- Equation lemma for `filterLoop` when a pass detects infeasibility. -/
theorem filterLoop_eq_of_none (inst : B2BInstance M P) {R : Finset (PrecRel M)}
    {D : M → Finset ℕ} (h : inst.filterPass R D = none) :
    inst.filterLoop R D = (.infeasible, 1) := by
  rw [filterLoop]
  split
  · rfl
  · rename_i D' h'
    rw [h] at h'
    cases h'

/-- Equation lemma for `filterLoop` when a pass reaches a fixpoint. -/
theorem filterLoop_eq_of_some_eq (inst : B2BInstance M P) {R : Finset (PrecRel M)}
    {D : M → Finset ℕ} (h : inst.filterPass R D = some D) :
    inst.filterLoop R D = (.reduced D, 1) := by
  rw [filterLoop]
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rename_i D' h'
    rw [h] at h'
    have hEq : D' = D := (Option.some.inj h').symm
    simp [hEq]

/-- Equation lemma for `filterLoop` when a pass strictly shrinks domains. -/
theorem filterLoop_eq_of_some_ne (inst : B2BInstance M P) {R : Finset (PrecRel M)}
    {D D' : M → Finset ℕ} (h : inst.filterPass R D = some D') (hne : D' ≠ D) :
    inst.filterLoop R D = ((inst.filterLoop R D').1, (inst.filterLoop R D').2 + 1) := by
  rw [filterLoop]
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rename_i D₁ h'
    rw [h] at h'
    have hEq : D₁ = D' := (Option.some.inj h').symm
    subst hEq
    simp [hne]

/-- Complete Algorithm 1 (`alg:domains`): rejects a directed cycle in `E`, initializes `D = D^0`,
and iterates `filterLoop` for the chosen relation set (`Filter-E` or `Filter-E*`). -/
noncomputable def filterDomainsWithPasses (inst : B2BInstance M P) [DecidableRel inst.prec.Adj]
    (choice : FilterChoice) : FilterResult M × ℕ :=
  if IsAcyclic inst.prec then
    inst.filterLoop (inst.selectedRelations choice) inst.initDomain
  else
    (.infeasible, 0)

/-- The `FilterResult` produced by Algorithm 1 (`alg:domains`). -/
noncomputable def filterDomains (inst : B2BInstance M P) [DecidableRel inst.prec.Adj]
    (choice : FilterChoice) : FilterResult M :=
  (inst.filterDomainsWithPasses choice).1

/-- The number of fixpoint passes executed by Algorithm 1 (`main.tex:139, 322`). -/
noncomputable def filterPasses (inst : B2BInstance M P) [DecidableRel inst.prec.Adj]
    (choice : FilterChoice) : ℕ :=
  (inst.filterDomainsWithPasses choice).2

/-- The loop executes at most `totalDomainSize D + 1` passes (at most `N₀` value-deleting
iterations plus the final confirming pass, `main.tex:139`). -/
theorem filterLoop_passes_le (inst : B2BInstance M P) (R : Finset (PrecRel M))
    (D : M → Finset ℕ) :
    (inst.filterLoop R D).2 ≤ totalDomainSize D + 1 := by
  cases hpass : inst.filterPass R D with
  | none =>
    rw [inst.filterLoop_eq_of_none hpass]
    omega
  | some D' =>
    by_cases hEq : D' = D
    · subst hEq
      rw [inst.filterLoop_eq_of_some_eq hpass]
      omega
    · have hlt : totalDomainSize D' < totalDomainSize D :=
        totalDomainSize_lt_of_subset_ne (inst.filterPass_subset hpass) hEq
      rw [inst.filterLoop_eq_of_some_ne hpass hEq]
      have ih := inst.filterLoop_passes_le R D'
      dsimp only
      omega
termination_by totalDomainSize D

/-- **Termination bound (Proposition 1 proof sketch, `main.tex:139`)**: Algorithm 1 performs at
most `N₀ = ∑_m |D_m^0|` value-deleting iterations (at most `N₀ + 1` total passes). -/
theorem filterPasses_le (inst : B2BInstance M P) [DecidableRel inst.prec.Adj]
    (choice : FilterChoice) :
    inst.filterPasses choice ≤ totalDomainSize inst.initDomain + 1 := by
  unfold filterPasses filterDomainsWithPasses
  split_ifs
  · exact inst.filterLoop_passes_le _ _
  · omega

/-- If `filterLoop` returns `.reduced D'`, then `D'` is a subset of `D`, is a fixpoint of
`filterPass R`, and has no empty domains or overloaded slots. -/
theorem filterLoop_reduced_spec (inst : B2BInstance M P) (R : Finset (PrecRel M))
    (D D' : M → Finset ℕ) (hres : (inst.filterLoop R D).1 = .reduced D') :
    (∀ m, D' m ⊆ D m) ∧ inst.filterPass R D' = some D' ∧ ¬ inst.HasContradiction D' := by
  cases hpass : inst.filterPass R D with
  | none =>
    rw [inst.filterLoop_eq_of_none hpass] at hres
    cases hres
  | some D₁ =>
    by_cases hEq : D₁ = D
    · subst hEq
      rw [inst.filterLoop_eq_of_some_eq hpass] at hres
      cases hres
      exact ⟨fun _ ↦ Finset.Subset.rfl, hpass, (inst.saturatedSlotStep_spec hpass).2.2⟩
    · have hlt : totalDomainSize D₁ < totalDomainSize D :=
        totalDomainSize_lt_of_subset_ne (inst.filterPass_subset hpass) hEq
      rw [inst.filterLoop_eq_of_some_ne hpass hEq] at hres
      have ih := inst.filterLoop_reduced_spec R D₁ D' hres
      exact ⟨fun m ↦ (ih.1 m).trans (inst.filterPass_subset hpass m), ih.2.1, ih.2.2⟩
termination_by totalDomainSize D

/-- Loop invariant: `filterLoop` preserves every feasible schedule contained in `D`. -/
theorem filterLoop_preserves (inst : B2BInstance M P) {R : Finset (PrecRel M)}
    (D : M → Finset ℕ) {S : M → ℕ}
    (hsub : ∀ m, D m ⊆ inst.initDomain m) (hD : ∀ m, S m ∈ D m)
    (hno : inst.SatisfiesParticipantNonOverlap S) (hcap : inst.SatisfiesCapacity S)
    (hR : SatisfiesRelations R S) :
    ∃ D', (inst.filterLoop R D).1 = .reduced D' ∧ (∀ m, D' m ⊆ D m) ∧ (∀ m, S m ∈ D' m) := by
  rcases inst.filterPass_preserves hsub hD hno hcap hR with ⟨D₁, hpass, hsub1, hSD1⟩
  by_cases hEq : D₁ = D
  · rw [hEq] at hpass
    rw [inst.filterLoop_eq_of_some_eq hpass]
    exact ⟨D, rfl, fun _ ↦ Finset.Subset.rfl, hD⟩
  · have hlt : totalDomainSize D₁ < totalDomainSize D :=
      totalDomainSize_lt_of_subset_ne (inst.filterPass_subset hpass) hEq
    rw [inst.filterLoop_eq_of_some_ne hpass hEq]
    rcases inst.filterLoop_preserves D₁ (fun m ↦ (hsub1 m).trans (hsub m)) hSD1 hno hcap hR with
      ⟨D', hres, hsub', hSD'⟩
    exact ⟨D', hres, fun m ↦ (hsub' m).trans (hsub1 m), hSD'⟩
termination_by totalDomainSize D

/-- **Proposition 1 (`prop:domain-preservation`, part 1)**: For either filtering choice
(`Filter-E` or `Filter-E*`), Algorithm 1 preserves every feasible schedule `S`: it does not report
`Infeasible`, returns reduced domains `D_m ⊆ D_m^0`, and `S(m) ∈ D_m` for all `m`. -/
theorem domain_preservation (inst : B2BInstance M P) [DecidableRel inst.prec.Adj]
    (choice : FilterChoice) {S : M → ℕ} (hS : inst.IsFeasible S) :
    ∃ D, inst.filterDomains choice = .reduced D ∧
      (∀ m, D m ⊆ inst.initDomain m) ∧ inst.IsFeasibleOn D S := by
  have hacyc : IsAcyclic inst.prec := isAcyclic_of_schedule_order hS.2.2.2
  have hR : SatisfiesRelations (inst.selectedRelations choice) S := by
    cases choice with
    | direct => exact (inst.satisfiesRelations_directRelations_iff S).mpr hS.2.2.2
    | closure =>
      dsimp only [selectedRelations]
      rw [← inst.closure_equivalence hacyc]
      exact (inst.satisfiesRelations_directRelations_iff S).mpr hS.2.2.2
  rcases inst.filterLoop_preserves inst.initDomain (fun _ ↦ Finset.Subset.rfl)
      hS.1 hS.2.1 hS.2.2.1 hR with ⟨D, hres, hsub, hSD⟩
  refine ⟨D, ?_, hsub, ⟨hSD, hS.2.1, hS.2.2.1, hS.2.2.2⟩⟩
  simp [filterDomains, filterDomainsWithPasses, hacyc, hres]

/-- **Proposition 1 (`prop:domain-preservation`, part 2)**: For either filtering choice, Algorithm 1
reports `Infeasible` only for an infeasible instance. -/
theorem infeasible_of_filterDomains_eq_infeasible (inst : B2BInstance M P)
    [DecidableRel inst.prec.Adj] (choice : FilterChoice)
    (hinf : inst.filterDomains choice = .infeasible) :
    ¬ ∃ S, inst.IsFeasible S := by
  rintro ⟨S, hS⟩
  rcases inst.domain_preservation choice hS with ⟨D, hred, _, _⟩
  rw [hinf] at hred
  cases hred

/-- When Algorithm 1 returns reduced domains `D`, every reduced domain is a subset of the
initial domain `D_m^0`. -/
theorem filterDomains_reduced_subset (inst : B2BInstance M P) [DecidableRel inst.prec.Adj]
    {choice : FilterChoice} {D : M → Finset ℕ}
    (hred : inst.filterDomains choice = .reduced D) (m : M) :
    D m ⊆ inst.initDomain m := by
  unfold filterDomains filterDomainsWithPasses at hred
  split_ifs at hred with hacyc
  exact (inst.filterLoop_reduced_spec _ _ _ hred).1 m

/-- When Algorithm 1 returns reduced domains `D`, feasibility on `D` is equivalent to feasibility
on the original domains `D^0`. -/
theorem isFeasibleOn_reduced_iff (inst : B2BInstance M P) [DecidableRel inst.prec.Adj]
    {choice : FilterChoice} {D : M → Finset ℕ}
    (hred : inst.filterDomains choice = .reduced D) (S : M → ℕ) :
    inst.IsFeasibleOn D S ↔ inst.IsFeasible S := by
  constructor
  · intro hSD
    exact ⟨fun m ↦ inst.filterDomains_reduced_subset hred m (hSD.1 m), hSD.2.1, hSD.2.2.1,
      hSD.2.2.2⟩
  · intro hS
    rcases inst.domain_preservation choice hS with ⟨D', hred', _, hSD'⟩
    rw [hred] at hred'
    cases hred'
    exact hSD'

/-- **Full vs. Reduced Schedule Correspondence (`main.tex:141`)**: when Algorithm 1 returns reduced
domains `D`, feasible schedules under `Full` (`A_m = T` with `T \ D_m^0` excluded) are in
one-to-one correspondence with feasible schedules under `Reduced` (`A_m = D_m`). -/
def full_reduced_schedule_correspondence (inst : B2BInstance M P) [DecidableRel inst.prec.Adj]
    {choice : FilterChoice} {D : M → Finset ℕ}
    (hred : inst.filterDomains choice = .reduced D) :
    {S : M → ℕ // inst.IsFeasibleOn (fun _ ↦ inst.slots) S ∧ ∀ m, S m ∈ inst.initDomain m} ≃
      {S : M → ℕ // inst.IsFeasibleOn D S} where
  toFun := fun ⟨S, hfull, hD0⟩ ↦
    ⟨S, (inst.isFeasibleOn_reduced_iff hred S).mpr ⟨hD0, hfull.2.1, hfull.2.2.1, hfull.2.2.2⟩⟩
  invFun := fun ⟨S, hSD⟩ ↦
    have hS : inst.IsFeasible S := (inst.isFeasibleOn_reduced_iff hred S).mp hSD
    ⟨S, ⟨fun m ↦ inst.initDomain_subset m (hS.1 m), hS.2.1, hS.2.2.1, hS.2.2.2⟩, hS.1⟩
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-! ### Identical Fixpoints and Pass-Count Dominance of `Filter-E*` over `Filter-E` (Section 6.2) -/

/-- Any fixpoint `Dfix ≤ D` stays below the outcome of `filterLoop R D`. -/
private theorem filterLoop_le_of_fixpoint (inst : B2BInstance M P) {R : Finset (PrecRel M)}
    {Dfix : M → Finset ℕ} (hfix : inst.filterPass R Dfix = some Dfix)
    (D : M → Finset ℕ) (hle : ∀ m, Dfix m ⊆ D m) :
    ∃ D', (inst.filterLoop R D).1 = .reduced D' ∧ ∀ m, Dfix m ⊆ D' m := by
  have hmono := inst.filterPass_mono R hle
  rw [hfix] at hmono
  cases hpass : inst.filterPass R D with
  | none =>
    rw [hpass] at hmono
    exact False.elim hmono
  | some D₁ =>
    rw [hpass] at hmono
    by_cases hEq : D₁ = D
    · rw [hEq] at hpass
      rw [inst.filterLoop_eq_of_some_eq hpass]
      exact ⟨D, rfl, hle⟩
    · have hlt : totalDomainSize D₁ < totalDomainSize D :=
        totalDomainSize_lt_of_subset_ne (inst.filterPass_subset hpass) hEq
      rw [inst.filterLoop_eq_of_some_ne hpass hEq]
      exact inst.filterLoop_le_of_fixpoint hfix D₁ hmono
termination_by totalDomainSize D

/-- If `R₁` is pointwise at least as strong as `R₂`, `Dfix` is a fixpoint of `R₁`, and
`Dfix ≤ D₁ ≤ D₂`, then starting `R₁` from `D₁` reaches `Dfix` in at most as many passes as
starting `R₂` from `D₂` takes to reach `Dfix`. -/
private theorem filterLoop_eq_and_passes_le (inst : B2BInstance M P)
    {R₁ R₂ : Finset (PrecRel M)}
    (hstr : ∀ D, OptDomLe (inst.filterPass R₁ D) (inst.filterPass R₂ D))
    {Dfix : M → Finset ℕ} (hfix1 : inst.filterPass R₁ Dfix = some Dfix)
    (D₁ D₂ : M → Finset ℕ) (hlow : ∀ m, Dfix m ⊆ D₁ m) (hle : ∀ m, D₁ m ⊆ D₂ m)
    (hres2 : (inst.filterLoop R₂ D₂).1 = .reduced Dfix) :
    (inst.filterLoop R₁ D₁).1 = .reduced Dfix ∧
      (inst.filterLoop R₁ D₁).2 ≤ (inst.filterLoop R₂ D₂).2 := by
  have hmono1 : OptDomLe (some Dfix) (inst.filterPass R₁ D₁) := by
    rw [← hfix1]
    exact inst.filterPass_mono R₁ hlow
  cases hp1 : inst.filterPass R₁ D₁ with
  | none =>
    rw [hp1] at hmono1
    exact False.elim hmono1
  | some D₁' =>
    rw [hp1] at hmono1
    have hstep12 : OptDomLe (some D₁') (inst.filterPass R₂ D₂) :=
      optDomLe_trans (by rw [← hp1]; exact hstr D₁) (inst.filterPass_mono R₂ hle)
    cases hp2 : inst.filterPass R₂ D₂ with
    | none =>
      rw [hp2] at hstep12
      exact False.elim hstep12
    | some D₂' =>
      rw [hp2] at hstep12
      by_cases hEq2 : D₂' = D₂
      · rw [hEq2] at hp2
        rw [inst.filterLoop_eq_of_some_eq hp2] at hres2 ⊢
        have hD2_eq : D₂ = Dfix := by
          cases hres2
          rfl
        have hD1_eq : D₁ = Dfix := by
          funext m
          exact Finset.Subset.antisymm (by simpa [hD2_eq] using hle m) (hlow m)
        rw [hD1_eq]
        rw [inst.filterLoop_eq_of_some_eq hfix1]
        exact ⟨rfl, le_rfl⟩
      · have hlt2 : totalDomainSize D₂' < totalDomainSize D₂ :=
          totalDomainSize_lt_of_subset_ne (inst.filterPass_subset hp2) hEq2
        rw [inst.filterLoop_eq_of_some_ne hp2 hEq2] at hres2 ⊢
        by_cases hEq1 : D₁' = D₁
        · rw [hEq1] at hp1 hstep12
          have ih := inst.filterLoop_eq_and_passes_le hstr hfix1 D₁ D₂' hlow hstep12 hres2
          rw [inst.filterLoop_eq_of_some_eq hp1] at ih ⊢
          exact ⟨ih.1, by dsimp only at ih ⊢; omega⟩
        · rw [inst.filterLoop_eq_of_some_ne hp1 hEq1]
          have ih := inst.filterLoop_eq_and_passes_le hstr hfix1 D₁' D₂' hmono1 hstep12 hres2
          exact ⟨ih.1, Nat.succ_le_succ ih.2⟩
termination_by totalDomainSize D₂

/-- **Section 6.2 Fixpoint Equivalence (`main.tex:379`)**: For acyclic `E`, `Filter-E*` and
`Filter-E` reach the exact same outcome (either both report `Infeasible`, or both converge to the
exact same reduced domain family `D`). -/
theorem filterDomains_closure_eq_direct (inst : B2BInstance M P) [DecidableRel inst.prec.Adj]
    (hacyc : IsAcyclic inst.prec) :
    inst.filterDomains .closure = inst.filterDomains .direct := by
  have hstr := inst.filterPass_closure_le_direct hacyc
  unfold filterDomains filterDomainsWithPasses
  simp only [hacyc, ↓reduceIte, selectedRelations]
  cases hdir : (inst.filterLoop inst.directRelations inst.initDomain).1 with
  | reduced Dfix =>
    have hspec := inst.filterLoop_reduced_spec _ _ _ hdir
    have hfix_cl : inst.filterPass inst.closureRelations Dfix = some Dfix :=
      (inst.filterPass_direct_eq_self_iff_closure hacyc Dfix).mp hspec.2.1
    exact (inst.filterLoop_eq_and_passes_le hstr hfix_cl inst.initDomain inst.initDomain
      hspec.1 (fun _ ↦ Finset.Subset.rfl) hdir).1
  | infeasible =>
    cases hcl : (inst.filterLoop inst.closureRelations inst.initDomain).1 with
    | infeasible => rfl
    | reduced Dcl =>
      have hspec := inst.filterLoop_reduced_spec _ _ _ hcl
      have hfix_dir : inst.filterPass inst.directRelations Dcl = some Dcl :=
        (inst.filterPass_direct_eq_self_iff_closure hacyc Dcl).mpr hspec.2.1
      rcases inst.filterLoop_le_of_fixpoint hfix_dir inst.initDomain hspec.1 with ⟨D', hdir', _⟩
      rw [hdir] at hdir'
      cases hdir'

/-- **Section 6.2 Pass-Count Dominance (`main.tex:379`)**: For acyclic `E`, whenever `Filter-E`
converges to reduced domains `D`, `Filter-E*` converges to the same domains in at most as many
fixpoint passes. -/
theorem filterPasses_closure_le_direct (inst : B2BInstance M P) [DecidableRel inst.prec.Adj]
    (hacyc : IsAcyclic inst.prec) {D : M → Finset ℕ}
    (hred : inst.filterDomains .direct = .reduced D) :
    inst.filterPasses .closure ≤ inst.filterPasses .direct := by
  have hstr := inst.filterPass_closure_le_direct hacyc
  unfold filterDomains filterDomainsWithPasses at hred
  simp only [hacyc, ↓reduceIte, selectedRelations] at hred
  have hspec := inst.filterLoop_reduced_spec _ _ _ hred
  have hfix_cl : inst.filterPass inst.closureRelations D = some D :=
    (inst.filterPass_direct_eq_self_iff_closure hacyc D).mp hspec.2.1
  have hle := (inst.filterLoop_eq_and_passes_le hstr hfix_cl inst.initDomain inst.initDomain
    hspec.1 (fun _ ↦ Finset.Subset.rfl) hred).2
  simpa [filterPasses, filterDomainsWithPasses, hacyc, selectedRelations] using hle

end B2BInstance

end Papers.arxiv_2608_00614
