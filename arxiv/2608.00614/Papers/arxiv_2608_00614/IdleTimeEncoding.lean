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

public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2608_00614.Defs
public import Papers.arxiv_2608_00614.PrecedenceEncoding

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Span-Based Idle-Time Threshold and Range Encoding

This module formalizes Section 4.4 (`eq:span-threshold`, `eq:range-sum`, and auxiliary variable /
clause bounds) of `arXiv:2608.00614` on `Cslib.Logic.PL.CNF`.

## Main definitions

* `EncodingVar`: unified propositional variable type for the full B2B SAT/MaxSAT encoding.
* `liftPrecVar`, `IsIdleAuxVar`: precedence variable embedding and idle auxiliary variable
  predicate.
* `B2BInstance.participantDomain`, `B2BInstance.idleUpperBound`,
  `B2BInstance.globalIdleUpperBound`: active participant slot domain `A_p`, per-participant upper
  bound `U_p`, and global upper bound `U = max_{p ∈ P★} U_p`.
* `B2BInstance.idleEncodingCNF`: complete span-and-range idle-time CNF (`y`, `P`, `R`, `f`, `θ`,
  `Θ^max`, `Θ^min`, `g`).

## Main results

* `B2BInstance.internalIdle_le_idleUpperBound`: `I_p(S) ≤ U_p` for every schedule within `A`.
* `B2BInstance.idleEncodingCNF_sound`: verifies exact semantics of `y_{p,t}`, `P_{p,t}`,
  `R_{p,t}`, unique `f_{p,t}` (`main.tex:193`), `θ_{p,k}` (`eq:span-threshold`), `g_k`, and
  `∑_{k=1}^U g_k = Δ_I(S)` (`eq:range-sum`).
* `B2BInstance.idleEncodingCNF_complete`: every conflict-free schedule extends to a model of
  `idleEncodingCNF`.
* `B2BInstance.var_of_mem_idleEncodingCNF`: variable-domain isolation of `idleEncodingCNF`.
* `B2BInstance.idleAuxVarCount_le`, `B2BInstance.length_idleEncodingCNF_le`: exact
  `O(|P||T| + ∑ U_p)` variable and `O(|M||T| + |P||T| + ∑ |A_p| U_p)` clause bounds
  (`main.tex:254`).
-/

public section

namespace Papers.arxiv_2608_00614

open Cslib.Logic.PL

universe u v

/-- Unified variable type for the complete B2B SAT and MaxSAT encodings of Sections 4 and 5. -/
inductive EncodingVar (M : Type u) (P : Type v) where
  /-- Meeting-slot assignment variable `x_{m, t}`. -/
  | assign (m : M) (t : ℕ)
  /-- Sparse shared-suffix variable `q_{m, c}`. -/
  | suffix (m : M) (c : ℕ)
  /-- Capacity sequential-counter register for slot `t`, item `i`, threshold `j`. -/
  | capReg (t i j : ℕ)
  /-- Participant occupancy variable `y_{p, t}`. -/
  | occ (p : P) (t : ℕ)
  /-- Running prefix occupancy `P_{p, t}` (occupied at or before `t`). -/
  | pref (p : P) (t : ℕ)
  /-- Running suffix occupancy `R_{p, t}` (occupied at or after `t`). -/
  | suff (p : P) (t : ℕ)
  /-- First occupied slot indicator `f_{p, t}`. -/
  | first (p : P) (t : ℕ)
  /-- Idle-time threshold indicator `θ_{p, k}` (`I_p(S) ≥ k`). -/
  | thresh (p : P) (k : ℕ)
  /-- Maximum idle-time threshold `Θ_k^{max}`. -/
  | thetaMax (k : ℕ)
  /-- Minimum idle-time threshold `Θ_k^{min}`. -/
  | thetaMin (k : ℕ)
  /-- Range-gap indicator `g_k ↔ Θ_k^{max} ∧ ¬Θ_k^{min}`. -/
  | gap (k : ℕ)
  /-- Objective-bound sequential-counter register for `∑_{k=1}^U g_k ≤ B`. -/
  | boundReg (i j : ℕ)
deriving DecidableEq

/-- Lift a precedence variable (`PrecVar M`) into `EncodingVar M P`. -/
@[expose] def liftPrecVar {M : Type u} {P : Type v} : PrecVar M → EncodingVar M P
  | .assign m t => .assign m t
  | .suffix m c => .suffix m c

/-- `liftPrecVar` maps `.assign m t` to `EncodingVar.assign m t`. -/
@[simp] theorem liftPrecVar_assign {M : Type u} {P : Type v} (m : M) (t : ℕ) :
    liftPrecVar (P := P) (.assign m t) = .assign m t := rfl

/-- `liftPrecVar` maps `.suffix m c` to `EncodingVar.suffix m c`. -/
@[simp] theorem liftPrecVar_suffix {M : Type u} {P : Type v} (m : M) (c : ℕ) :
    liftPrecVar (P := P) (.suffix m c) = .suffix m c := rfl

/-- Choice of precedence CNF representation: `Pairwise` or `SparseSuffix`. -/
inductive PrecEncodingChoice where
  /-- Pairwise binary clauses (`eq:pairwise-precedence`). -/
  | pairwise
  /-- Sparse shared-suffix encoding (`eq:sparse-suffix`, `eq:suffix-link`). -/
  | sparseSuffix
deriving DecidableEq

/-- Predicate identifying the auxiliary variables owned by `idleEncodingCNF`. -/
@[expose] def IsIdleAuxVar {M : Type u} {P : Type v} : EncodingVar M P → Prop
  | .occ _ _ | .pref _ _ | .suff _ _ | .first _ _ | .thresh _ _ |
    .thetaMax _ | .thetaMin _ | .gap _ => True
  | .assign _ _ | .suffix _ _ | .capReg _ _ _ | .boundReg _ _ => False

/-- Helper bounding the length of `flatMap` by a sum of upper bounds. -/
private theorem length_flatMap_le_sum {α : Type u} {β : Type v} (l : List α) (f : α → List β)
    (g : α → ℕ) (h : ∀ a ∈ l, (f a).length ≤ g a) :
    (l.flatMap f).length ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    omega

namespace B2BInstance

variable {M : Type u} {P : Type v}
variable [Fintype M] [DecidableEq M] [Fintype P] [DecidableEq P]

/-! ### Participant Domains and Valid Idle-Time Upper Bounds (`main.tex:195, 246`) -/

/-- Active slot domain `A_p = ⋃_{m ∈ M_p} A_m` for participant `p`. -/
@[expose] def participantDomain (inst : B2BInstance M P) (A : M → Finset ℕ) (p : P) : Finset ℕ :=
  (inst.participantMeetings p).biUnion A

/-- Membership characterization for `A_p`. -/
theorem mem_participantDomain (inst : B2BInstance M P) {A : M → Finset ℕ} {p : P} {t : ℕ} :
    t ∈ inst.participantDomain A p ↔ ∃ m ∈ inst.participantMeetings p, t ∈ A m := by
  simp [participantDomain]

/-- Valid upper bound `U_p = max{0, max A_p - min A_p + 1 - |M_p|}` (and `0` when `A_p = ∅`)
from `main.tex:195`. -/
@[expose] def idleUpperBound (inst : B2BInstance M P) (A : M → Finset ℕ) (p : P) : ℕ :=
  if h : (inst.participantDomain A p).Nonempty then
    ((inst.participantDomain A p).max' h - (inst.participantDomain A p).min' h + 1) -
      (inst.participantMeetings p).card
  else
    0

/-- `U_p` is a valid upper bound on `I_p(S)` for every schedule `S` within `A` (`main.tex:195`). -/
theorem internalIdle_le_idleUpperBound (inst : B2BInstance M P) {A : M → Finset ℕ} {S : M → ℕ}
    (hSA : ∀ m, S m ∈ A m) (p : P) :
    inst.internalIdle S p ≤ inst.idleUpperBound A p := by
  by_cases h2 : 2 ≤ (inst.participantMeetings p).card
  · have hp : (inst.participantMeetings p).Nonempty := Finset.card_pos.mp (by omega)
    rw [inst.internalIdle_eq_of_two_le_card S h2]
    rcases inst.exists_mem_eq_firstSlot S hp with ⟨m₁, hm₁, hF⟩
    rcases inst.exists_mem_eq_lastSlot S hp with ⟨m₂, hm₂, hL⟩
    have hF_mem : inst.firstSlot S p hp ∈ inst.participantDomain A p := by
      rw [inst.mem_participantDomain]
      exact ⟨m₁, hm₁, hF ▸ hSA m₁⟩
    have hL_mem : inst.lastSlot S p hp ∈ inst.participantDomain A p := by
      rw [inst.mem_participantDomain]
      exact ⟨m₂, hm₂, hL ▸ hSA m₂⟩
    have hAp_ne : (inst.participantDomain A p).Nonempty := ⟨_, hF_mem⟩
    have hmin_le : (inst.participantDomain A p).min' hAp_ne ≤ inst.firstSlot S p hp :=
      Finset.min'_le _ _ hF_mem
    have hle_max : inst.lastSlot S p hp ≤ (inst.participantDomain A p).max' hAp_ne :=
      Finset.le_max' _ _ hL_mem
    have hfl := inst.firstSlot_le_lastSlot S hp
    simp only [idleUpperBound, hAp_ne, ↓reduceDIte]
    omega
  · rw [inst.internalIdle_eq_zero_of_card_le_one S (by omega)]
    exact Nat.zero_le _

/-- If `U_p > 0`, then `A_p` is nonempty (hence `1 ≤ |A_p|`). -/
theorem one_le_card_participantDomain_of_pos (inst : B2BInstance M P) {A : M → Finset ℕ} {p : P}
    (hpos : 0 < inst.idleUpperBound A p) :
    1 ≤ (inst.participantDomain A p).card := by
  by_cases hne : (inst.participantDomain A p).Nonempty
  · exact Finset.card_pos.mpr hne
  · simp [idleUpperBound, hne] at hpos

/-- Global upper bound `U = max_{p ∈ P★} U_p` (`main.tex:246`). -/
@[expose] def globalIdleUpperBound (inst : B2BInstance M P) (A : M → Finset ℕ) : ℕ :=
  inst.activeParticipants.sup (inst.idleUpperBound A)

/-- For every `p ∈ P★`, `U_p ≤ U`. -/
theorem idleUpperBound_le_global (inst : B2BInstance M P) (A : M → Finset ℕ) {p : P}
    (hp : p ∈ inst.activeParticipants) :
    inst.idleUpperBound A p ≤ inst.globalIdleUpperBound A :=
  Finset.le_sup hp

/-- `U ≤ ∑_{p ∈ P★} U_p`. -/
theorem globalIdleUpperBound_le_sum (inst : B2BInstance M P) (A : M → Finset ℕ) :
    inst.globalIdleUpperBound A ≤ ∑ p ∈ inst.activeParticipants, inst.idleUpperBound A p := by
  by_cases hne : inst.activeParticipants.Nonempty
  · rcases Finset.exists_mem_eq_sup _ hne (inst.idleUpperBound A) with ⟨p, hp, heq⟩
    rw [globalIdleUpperBound, heq]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [globalIdleUpperBound, hne]

/-! ### Span and Range Idle-Time CNF Definitions (`main.tex:193-254`) -/

/-- Occupancy definitions `y_{p, t} ↔ ⋁_{m ∈ M_p : t ∈ A_m} x_{m, t}` for `p ∈ P, t ∈ T`. -/
noncomputable def occDefCNF (inst : B2BInstance M P) (A : M → Finset ℕ) :
    CNF (EncodingVar M P) :=
  (Finset.univ : Finset P).toList.flatMap fun p ↦
    (inst.slots.sort (· ≤ ·)).flatMap fun t ↦
      iffOrCNF (.occ p t)
        (((inst.participantMeetings p).filter fun m ↦ t ∈ A m).toList.map
          fun m ↦ (.assign m t, true))

/-- Prefix occupancy definitions `P_{p, t} ↔ P_{p, t-1} ∨ y_{p, t}` (`P_{p, 0} = ⊥`) for
`p ∈ P★, t ∈ T`. -/
noncomputable def prefDefCNF (inst : B2BInstance M P) : CNF (EncodingVar M P) :=
  inst.activeParticipants.toList.flatMap fun p ↦
    (inst.slots.sort (· ≤ ·)).flatMap fun t ↦
      if t = 1 then
        iffOrCNF (.pref p 1) [(.occ p 1, true)]
      else
        iffOrCNF (.pref p t) [(.pref p (t - 1), true), (.occ p t, true)]

/-- Suffix occupancy definitions `R_{p, t} ↔ y_{p, t} ∨ R_{p, t+1}` (`R_{p, s} = ⊥` for `s > h`)
for `p ∈ P★, t ∈ T`. -/
noncomputable def suffDefCNF (inst : B2BInstance M P) : CNF (EncodingVar M P) :=
  inst.activeParticipants.toList.flatMap fun p ↦
    (inst.slots.sort (· ≤ ·)).flatMap fun t ↦
      if t = inst.numSlots then
        iffOrCNF (.suff p t) [(.occ p t, true)]
      else
        iffOrCNF (.suff p t) [(.occ p t, true), (.suff p (t + 1), true)]

/-- First occupied slot definitions `f_{p, t} ↔ y_{p, t} ∧ ¬P_{p, t-1}` (`P_{p, 0} = ⊥`) for
`p ∈ P★, t ∈ T`. -/
noncomputable def firstDefCNF (inst : B2BInstance M P) : CNF (EncodingVar M P) :=
  inst.activeParticipants.toList.flatMap fun p ↦
    (inst.slots.sort (· ≤ ·)).flatMap fun t ↦
      if t = 1 then
        iffAndCNF (.first p 1) [(.occ p 1, true)]
      else
        iffAndCNF (.first p t) [(.occ p t, true), (.pref p (t - 1), false)]

/-- Span-based idle-time threshold clauses (`eq:span-threshold`, `main.tex:196-201`):
for `p ∈ P★`, `t ∈ A_p`, `1 ≤ k ≤ U_p`, encodes `f_{p, t} → (θ_{p, k} ↔ R_{p, t + |M_p| + k - 1})`
(with `R_{p, s} = ⊥` for `s > h`, yielding the binary clause `¬f_{p, t} ∨ ¬θ_{p, k}`). -/
noncomputable def spanThresholdCNF (inst : B2BInstance M P) (A : M → Finset ℕ) :
    CNF (EncodingVar M P) :=
  inst.activeParticipants.toList.flatMap fun p ↦
    ((inst.participantDomain A p).sort (· ≤ ·)).flatMap fun t ↦
      (List.range' 1 (inst.idleUpperBound A p)).flatMap fun k ↦
        let s := t + (inst.participantMeetings p).card + k - 1
        if s ≤ inst.numSlots then
          [ [(.first p t, false), (.thresh p k, false), (.suff p s, true)],
            [(.first p t, false), (.thresh p k, true), (.suff p s, false)] ]
        else
          [ [(.first p t, false), (.thresh p k, false)] ]

/-- Range objective CNF (`eq:range-sum`, `main.tex:246-253`): empty when `|P★| ≤ 1`; otherwise
for `1 ≤ k ≤ U`, defines `Θ_k^{max} ↔ ⋁_{p ∈ P★} θ_{p, k}`, `Θ_k^{min} ↔ ⋀_{p ∈ P★} θ_{p, k}`
(treating `θ_{p, k} = ⊥` for `k > U_p`), and `g_k ↔ Θ_k^{max} ∧ ¬Θ_k^{min}`. -/
noncomputable def rangeObjectiveCNF (inst : B2BInstance M P) (A : M → Finset ℕ) :
    CNF (EncodingVar M P) :=
  if 2 ≤ inst.activeParticipants.card then
    (List.range' 1 (inst.globalIdleUpperBound A)).flatMap fun k ↦
      let maxLits : List (Literal (EncodingVar M P)) :=
        (inst.activeParticipants.filter fun p ↦ k ≤ inst.idleUpperBound A p).toList.map
          fun p ↦ (.thresh p k, true)
      let maxCNF := iffOrCNF (.thetaMax k) maxLits
      let minCNF :=
        if ∀ p ∈ inst.activeParticipants, k ≤ inst.idleUpperBound A p then
          iffAndCNF (.thetaMin k) (inst.activeParticipants.toList.map fun p ↦ (.thresh p k, true))
        else
          [[(.thetaMin k, false)]]
      let gapCNF := iffAndCNF (.gap k) [(.thetaMax k, true), (.thetaMin k, false)]
      maxCNF ++ minCNF ++ gapCNF
  else
    []

/-- Complete span-and-range idle-time encoding CNF (Section 4.4). -/
noncomputable def idleEncodingCNF (inst : B2BInstance M P) (A : M → Finset ℕ) :
    CNF (EncodingVar M P) :=
  inst.occDefCNF A ++ inst.prefDefCNF ++ inst.suffDefCNF ++ inst.firstDefCNF ++
    inst.spanThresholdCNF A ++ inst.rangeObjectiveCNF A

/-- Every variable occurring in `idleEncodingCNF` is either an assignment variable or an idle
auxiliary variable (`IsIdleAuxVar`). -/
theorem var_of_mem_idleEncodingCNF (inst : B2BInstance M P) (A : M → Finset ℕ)
    {v : EncodingVar M P} (hv : v ∈ (inst.idleEncodingCNF A).vars) :
    (∃ m t, v = .assign m t) ∨ IsIdleAuxVar v := by
  rw [CNF.mem_vars] at hv
  rcases hv with ⟨cl, hcl, b, hlb⟩
  unfold idleEncodingCNF at hcl
  simp only [List.mem_append] at hcl
  rcases hcl with (((((hcl | hcl) | hcl) | hcl) | hcl) | hcl)
  · rw [occDefCNF, List.mem_flatMap] at hcl
    rcases hcl with ⟨p, _, hcl⟩
    rw [List.mem_flatMap] at hcl
    rcases hcl with ⟨t, _, hcl⟩
    rcases mem_iffOrCNF_var hcl hlb with rfl | ⟨l, hl, rfl⟩
    · exact Or.inr trivial
    · rw [List.mem_map] at hl
      rcases hl with ⟨m, _, rfl⟩
      exact Or.inl ⟨m, t, rfl⟩
  · rw [prefDefCNF, List.mem_flatMap] at hcl
    rcases hcl with ⟨p, _, hcl⟩
    rw [List.mem_flatMap] at hcl
    rcases hcl with ⟨t, _, hcl⟩
    split_ifs at hcl <;>
      · rcases mem_iffOrCNF_var hcl hlb with rfl | ⟨l, hl, rfl⟩
        · exact Or.inr trivial
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> exact Or.inr trivial
  · rw [suffDefCNF, List.mem_flatMap] at hcl
    rcases hcl with ⟨p, _, hcl⟩
    rw [List.mem_flatMap] at hcl
    rcases hcl with ⟨t, _, hcl⟩
    split_ifs at hcl <;>
      · rcases mem_iffOrCNF_var hcl hlb with rfl | ⟨l, hl, rfl⟩
        · exact Or.inr trivial
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> exact Or.inr trivial
  · rw [firstDefCNF, List.mem_flatMap] at hcl
    rcases hcl with ⟨p, _, hcl⟩
    rw [List.mem_flatMap] at hcl
    rcases hcl with ⟨t, _, hcl⟩
    split_ifs at hcl <;>
      · rcases mem_iffAndCNF_var hcl hlb with rfl | ⟨l, hl, rfl⟩
        · exact Or.inr trivial
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> exact Or.inr trivial
  · rw [spanThresholdCNF, List.mem_flatMap] at hcl
    rcases hcl with ⟨p, _, hcl⟩
    rw [List.mem_flatMap] at hcl
    rcases hcl with ⟨t, _, hcl⟩
    rw [List.mem_flatMap] at hcl
    rcases hcl with ⟨k, _, hcl⟩
    dsimp only at hcl
    split_ifs at hcl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl <;>
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlb
          rcases hlb with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact Or.inr trivial
    · simp only [List.mem_singleton] at hcl
      subst hcl
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlb
      rcases hlb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact Or.inr trivial
  · unfold rangeObjectiveCNF at hcl
    split_ifs at hcl
    · rw [List.mem_flatMap] at hcl
      rcases hcl with ⟨k, _, hcl⟩
      dsimp only at hcl
      simp only [List.mem_append] at hcl
      rcases hcl with (hcl | hcl) | hcl
      · rcases mem_iffOrCNF_var hcl hlb with rfl | ⟨l, hl, rfl⟩
        · exact Or.inr trivial
        · rw [List.mem_map] at hl
          rcases hl with ⟨_, _, rfl⟩
          exact Or.inr trivial
      · split_ifs at hcl
        · rcases mem_iffAndCNF_var hcl hlb with rfl | ⟨l, hl, rfl⟩
          · exact Or.inr trivial
          · rw [List.mem_map] at hl
            rcases hl with ⟨_, _, rfl⟩
            exact Or.inr trivial
        · simp only [List.mem_singleton] at hcl
          subst hcl
          simp only [List.mem_singleton, Prod.mk.injEq] at hlb
          rcases hlb with ⟨rfl, _⟩
          exact Or.inr trivial
      · rcases mem_iffAndCNF_var hcl hlb with rfl | ⟨l, hl, rfl⟩
        · exact Or.inr trivial
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> exact Or.inr trivial
    · simp at hcl

/-! ### Exact Semantics of the Idle-Time Encoding (Section 4.4) -/

/-- Canonical assignment to the idle-time auxiliary variables determined by schedule `S`
(preserving any external assignment `σ₀` on non-idle variables). -/
noncomputable def canonicalIdleAssign (inst : B2BInstance M P) (A : M → Finset ℕ) (S : M → ℕ)
    (σ₀ : EncodingVar M P → Bool) : EncodingVar M P → Bool
  | .occ p t => decide (∃ m ∈ inst.participantMeetings p, S m = t)
  | .pref p t => decide (∃ m ∈ inst.participantMeetings p, S m ≤ t)
  | .suff p t => decide (∃ m ∈ inst.participantMeetings p, t ≤ S m)
  | .first p t =>
    decide ((∃ m ∈ inst.participantMeetings p, S m = t) ∧
      ∀ m ∈ inst.participantMeetings p, t ≤ S m)
  | .thresh p k => decide (k ≤ inst.internalIdle S p ∧ k ≤ inst.idleUpperBound A p)
  | .thetaMax k => decide (∃ p ∈ inst.activeParticipants, k ≤ inst.internalIdle S p)
  | .thetaMin k => decide (∀ p ∈ inst.activeParticipants, k ≤ inst.internalIdle S p)
  | .gap k =>
    decide ((∃ p ∈ inst.activeParticipants, k ≤ inst.internalIdle S p) ∧
      ¬ ∀ p ∈ inst.activeParticipants, k ≤ inst.internalIdle S p)
  | v => σ₀ v

/-- `canonicalIdleAssign` preserves assignment variables `x_{m, t}` from `σ₀`. -/
@[simp] theorem canonicalIdleAssign_assign (inst : B2BInstance M P) (A : M → Finset ℕ)
    (S : M → ℕ) (σ₀ : EncodingVar M P → Bool) (m : M) (t : ℕ) :
    inst.canonicalIdleAssign A S σ₀ (.assign m t) = σ₀ (.assign m t) := by
  unfold canonicalIdleAssign; rfl

/-- `canonicalIdleAssign` preserves sparse-suffix variables `q_{i, c}` from `σ₀`. -/
@[simp] theorem canonicalIdleAssign_suffix (inst : B2BInstance M P) (A : M → Finset ℕ)
    (S : M → ℕ) (σ₀ : EncodingVar M P → Bool) (i : M) (c : ℕ) :
    inst.canonicalIdleAssign A S σ₀ (.suffix i c) = σ₀ (.suffix i c) := by
  unfold canonicalIdleAssign; rfl

/-- Helper: counting integers `k ∈ {1, ..., U}` with `a < k ≤ b` (for `b ≤ U`) gives `b - a`. -/
private theorem countP_range'_Ioc {U a b : ℕ} (hbU : b ≤ U) :
    (List.range' 1 U).countP (fun k ↦ decide (a < k ∧ k ≤ b)) = b - a := by
  have hnd : (List.range' 1 U).Nodup := List.nodup_range'
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
  have hset : ((List.range' 1 U).filter fun k ↦ decide (a < k ∧ k ≤ b)).toFinset =
      Finset.Ioc a b := by
    ext k
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, decide_eq_true_eq,
      Finset.mem_Ioc]
    constructor
    · exact fun h ↦ h.2
    · intro ⟨h1, h2⟩
      exact ⟨⟨by omega, by omega⟩, h1, h2⟩
  rw [hset, Nat.card_Ioc]

/-- **Soundness of `idleEncodingCNF` (`eq:span-threshold`, `eq:range-sum`, `main.tex:193-254`)**:
for any conflict-free schedule `S` within `A ⊆ T` and any model `σ` of `idleEncodingCNF` agreeing
with `scheduleIndicator S` on `A`, all auxiliary variables (`y`, `P`, `R`, `f`, `θ`, `Θ^max`,
`Θ^min`, `g`) take their exact intended values, `f_{p, t}` is true for the unique slot
`t = F_p(S)`, and `∑_{k=1}^U g_k = Δ_I(S)`. -/
theorem idleEncodingCNF_sound (inst : B2BInstance M P) {A : M → Finset ℕ}
    (hA : ∀ m, A m ⊆ inst.slots) {S : M → ℕ}
    (hSA : ∀ m, S m ∈ A m) (hno : inst.SatisfiesParticipantNonOverlap S)
    {σ : EncodingVar M P → Bool}
    (hassign : ∀ m, ∀ t ∈ A m, σ (.assign m t) = decide (S m = t))
    (hidle : (inst.idleEncodingCNF A).eval σ = true) :
    (∀ p, ∀ t ∈ inst.slots,
      σ (.occ p t) = true ↔ ∃ m ∈ inst.participantMeetings p, S m = t) ∧
    (∀ p (hp : p ∈ inst.activeParticipants), ∀ t ∈ inst.slots,
      σ (.first p t) = true ↔
        t = inst.firstSlot S p (Finset.card_pos.mp (by
          have := (mem_activeParticipants inst).mp hp; omega))) ∧
    (∀ p ∈ inst.activeParticipants, ∀ k, 1 ≤ k → k ≤ inst.idleUpperBound A p →
      (σ (.thresh p k) = true ↔ k ≤ inst.internalIdle S p)) ∧
    (∀ hcard2 : 2 ≤ inst.activeParticipants.card,
      (∀ k, 1 ≤ k → k ≤ inst.globalIdleUpperBound A →
        (σ (.gap k) = true ↔
          (inst.activeParticipants.image (inst.internalIdle S)).min'
            ((Finset.card_pos.mp (by omega)).image _) < k ∧
          k ≤ (inst.activeParticipants.image (inst.internalIdle S)).max'
            ((Finset.card_pos.mp (by omega)).image _))) ∧
      (List.range' 1 (inst.globalIdleUpperBound A)).countP (fun k ↦ σ (.gap k)) =
        inst.idleRange S) := by
  unfold idleEncodingCNF at hidle
  simp only [CNF.eval_append, Bool.and_eq_true] at hidle
  rcases hidle with ⟨⟨⟨⟨⟨hocc_cnf, hpref_cnf⟩, hsuff_cnf⟩, hfirst_cnf⟩, hspan_cnf⟩, hrange_cnf⟩
  -- Step 1: Occupancy `y_{p, t}`
  have hocc : ∀ p, ∀ t ∈ inst.slots,
      σ (.occ p t) = true ↔ ∃ m ∈ inst.participantMeetings p, S m = t := by
    intro p t ht
    rw [occDefCNF, CNF.eval_flatMap_eq_true_iff] at hocc_cnf
    have hp := hocc_cnf p (Finset.mem_toList.mpr (Finset.mem_univ p))
    rw [CNF.eval_flatMap_eq_true_iff] at hp
    have hpt := hp t ((Finset.mem_sort (· ≤ ·)).mpr ht)
    rw [eval_iffOrCNF_eq_true_iff] at hpt
    rw [hpt]
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Literal.eval_eq_true_iff]
    constructor
    · rintro ⟨_, ⟨m, ⟨hm, htA⟩, rfl⟩, hσm⟩
      dsimp only at hσm
      rw [hassign m t htA, decide_eq_true_eq] at hσm
      exact ⟨m, hm, hσm⟩
    · rintro ⟨m, hm, hSm⟩
      have htA : t ∈ A m := hSm ▸ hSA m
      exact ⟨(.assign m t, true), ⟨m, ⟨hm, htA⟩, rfl⟩, by simp [hassign m t htA, hSm]⟩
  -- Step 2: Prefix `P_{p, t}` by forward induction on `t ∈ [1, h]`
  have hpref : ∀ p ∈ inst.activeParticipants, ∀ t ∈ inst.slots,
      σ (.pref p t) = true ↔ ∃ m ∈ inst.participantMeetings p, S m ≤ t := by
    intro p hp t ht
    rw [prefDefCNF, CNF.eval_flatMap_eq_true_iff] at hpref_cnf
    have hpc := hpref_cnf p (Finset.mem_toList.mpr hp)
    rw [CNF.eval_flatMap_eq_true_iff] at hpc
    have hS_slots : ∀ m, 1 ≤ S m ∧ S m ≤ inst.numSlots := fun m ↦
      Finset.mem_Icc.mp (hA m (hSA m))
    induction t with
    | zero =>
      exact False.elim (inst.not_mem_slots_zero ht)
    | succ t ih =>
      have ht_bounds := Finset.mem_Icc.mp ht
      have hcl := hpc (t + 1) ((Finset.mem_sort (· ≤ ·)).mpr ht)
      by_cases ht0 : t = 0
      · subst ht0
        simp only [Nat.zero_add, ↓reduceIte, eval_iffOrCNF_eq_true_iff, List.mem_singleton,
          exists_eq_left, Literal.eval_eq_true_iff] at hcl
        rw [hcl, hocc p 1 ht]
        constructor
        · rintro ⟨m, hm, hSm⟩
          exact ⟨m, hm, le_of_eq hSm⟩
        · rintro ⟨m, hm, hSm⟩
          have hge := (hS_slots m).1
          exact ⟨m, hm, by omega⟩
      · have ht_mem : t ∈ inst.slots := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hne1 : t + 1 ≠ 1 := by omega
        simp only [hne1, ↓reduceIte, Nat.add_sub_cancel, eval_iffOrCNF_eq_true_iff,
          List.mem_cons, List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left,
          Literal.eval_eq_true_iff] at hcl
        have hih := ih ht_mem
        rw [hcl, hocc p (t + 1) ht]
        constructor
        · rintro (hp' | ⟨m, hm, hEq⟩)
          · rcases hih.mp hp' with ⟨m, hm, hle⟩
            exact ⟨m, hm, by omega⟩
          · exact ⟨m, hm, by omega⟩
        · rintro ⟨m, hm, hle⟩
          rcases lt_or_eq_of_le hle with hlt | hEq
          · exact Or.inl (hih.mpr ⟨m, hm, by omega⟩)
          · exact Or.inr ⟨m, hm, hEq⟩
  -- Step 3: Suffix `R_{p, t}` by backward induction on `h - t`
  have hsuff : ∀ p ∈ inst.activeParticipants, ∀ t ∈ inst.slots,
      σ (.suff p t) = true ↔ ∃ m ∈ inst.participantMeetings p, t ≤ S m := by
    intro p hp t ht
    rw [suffDefCNF, CNF.eval_flatMap_eq_true_iff] at hsuff_cnf
    have hpc := hsuff_cnf p (Finset.mem_toList.mpr hp)
    rw [CNF.eval_flatMap_eq_true_iff] at hpc
    have hS_slots : ∀ m, 1 ≤ S m ∧ S m ≤ inst.numSlots := fun m ↦
      Finset.mem_Icc.mp (hA m (hSA m))
    have hgen : ∀ d t, t ∈ inst.slots → inst.numSlots - t = d →
        (σ (.suff p t) = true ↔ ∃ m ∈ inst.participantMeetings p, t ≤ S m) := by
      intro d
      induction d with
      | zero =>
        intro t ht hd
        have ht_bounds := Finset.mem_Icc.mp ht
        have ht_eq : t = inst.numSlots := by omega
        have hcl := hpc t ((Finset.mem_sort (· ≤ ·)).mpr ht)
        simp only [ht_eq, ↓reduceIte, eval_iffOrCNF_eq_true_iff, List.mem_singleton,
          exists_eq_left, Literal.eval_eq_true_iff] at hcl
        rw [← ht_eq] at hcl
        rw [hcl, hocc p t ht]
        constructor
        · rintro ⟨m, hm, hEq⟩
          exact ⟨m, hm, le_of_eq hEq.symm⟩
        · rintro ⟨m, hm, hle⟩
          have hle_h := (hS_slots m).2
          exact ⟨m, hm, by omega⟩
      | succ d ih =>
        intro t ht hd
        have ht_bounds := Finset.mem_Icc.mp ht
        have hne : t ≠ inst.numSlots := by omega
        have ht1_mem : t + 1 ∈ inst.slots := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hcl := hpc t ((Finset.mem_sort (· ≤ ·)).mpr ht)
        simp only [hne, ↓reduceIte, eval_iffOrCNF_eq_true_iff, List.mem_cons, List.not_mem_nil,
          or_false, or_and_right, exists_or, exists_eq_left, Literal.eval_eq_true_iff] at hcl
        have hih := ih (t + 1) ht1_mem (by omega)
        rw [hcl, hocc p t ht, hih]
        constructor
        · rintro (⟨m, hm, hEq⟩ | ⟨m, hm, hle⟩)
          · exact ⟨m, hm, by omega⟩
          · exact ⟨m, hm, by omega⟩
        · rintro ⟨m, hm, hle⟩
          rcases eq_or_lt_of_le hle with hEq | hlt
          · exact Or.inl ⟨m, hm, hEq.symm⟩
          · exact Or.inr ⟨m, hm, by omega⟩
    exact hgen (inst.numSlots - t) t ht rfl
  -- Step 4: Unique first occupied slot `f_{p, t}`
  have hfirst : ∀ p (hp : p ∈ inst.activeParticipants), ∀ t ∈ inst.slots,
      σ (.first p t) = true ↔
        t = inst.firstSlot S p (Finset.card_pos.mp (by
          have := (mem_activeParticipants inst).mp hp; omega)) := by
    intro p hp t ht
    have h2 : 2 ≤ (inst.participantMeetings p).card := (mem_activeParticipants inst).mp hp
    have hne : (inst.participantMeetings p).Nonempty := Finset.card_pos.mp (by omega)
    rw [firstDefCNF, CNF.eval_flatMap_eq_true_iff] at hfirst_cnf
    have hpc := hfirst_cnf p (Finset.mem_toList.mpr hp)
    rw [CNF.eval_flatMap_eq_true_iff] at hpc
    have hcl := hpc t ((Finset.mem_sort (· ≤ ·)).mpr ht)
    have ht_bounds := Finset.mem_Icc.mp ht
    have hS_slots : ∀ m, 1 ≤ S m := fun m ↦ (Finset.mem_Icc.mp (hA m (hSA m))).1
    by_cases ht1 : t = 1
    · subst ht1
      simp only [↓reduceIte, eval_iffAndCNF_eq_true_iff, List.mem_singleton, forall_eq,
        Literal.eval_eq_true_iff] at hcl
      rw [hcl, hocc p 1 ht]
      constructor
      · rintro ⟨m, hm, hSm⟩
        apply le_antisymm
        · rcases inst.exists_mem_eq_firstSlot S hne with ⟨m₀, _, hF⟩
          have := hS_slots m₀
          omega
        · have := inst.firstSlot_le S hne hm
          omega
      · intro hF1
        rcases inst.exists_mem_eq_firstSlot S hne with ⟨m₀, hm₀, hF⟩
        exact ⟨m₀, hm₀, hF.trans hF1.symm⟩
    · have htprev : t - 1 ∈ inst.slots := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [ht1, ↓reduceIte, eval_iffAndCNF_eq_true_iff, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, Literal.eval_eq_true_iff] at hcl
      rw [hcl, hocc p t ht, Bool.eq_false_iff, ne_eq, hpref p hp (t - 1) htprev]
      push Not
      constructor
      · rintro ⟨⟨m, hm, hSm⟩, hnone⟩
        apply le_antisymm
        · rcases inst.exists_mem_eq_firstSlot S hne with ⟨m₀, hm₀, hF⟩
          have hgt := hnone m₀ hm₀
          omega
        · have := inst.firstSlot_le S hne hm
          omega
      · intro hFt
        rcases inst.exists_mem_eq_firstSlot S hne with ⟨m₀, hm₀, hF⟩
        refine ⟨⟨m₀, hm₀, hF.trans hFt.symm⟩, fun m hm ↦ ?_⟩
        have := inst.firstSlot_le S hne hm
        omega
  -- Step 5: Span-based idle-time threshold `θ_{p, k}` (`eq:span-threshold`)
  have hthresh : ∀ p ∈ inst.activeParticipants, ∀ k, 1 ≤ k → k ≤ inst.idleUpperBound A p →
      (σ (.thresh p k) = true ↔ k ≤ inst.internalIdle S p) := by
    intro p hp k hk1 hkU
    have h2 : 2 ≤ (inst.participantMeetings p).card := (mem_activeParticipants inst).mp hp
    have hne : (inst.participantMeetings p).Nonempty := Finset.card_pos.mp (by omega)
    rcases inst.exists_mem_eq_firstSlot S hne with ⟨m₀, hm₀, hFm₀⟩
    have ht_Ap : inst.firstSlot S p hne ∈ inst.participantDomain A p :=
      (inst.mem_participantDomain).mpr ⟨m₀, hm₀, hFm₀ ▸ hSA m₀⟩
    have ht_slot : inst.firstSlot S p hne ∈ inst.slots := hA m₀ (hFm₀ ▸ hSA m₀)
    have hft : σ (.first p (inst.firstSlot S p hne)) = true :=
      (hfirst p hp (inst.firstSlot S p hne) ht_slot).mpr rfl
    rw [spanThresholdCNF, CNF.eval_flatMap_eq_true_iff] at hspan_cnf
    have hp_sp := hspan_cnf p (Finset.mem_toList.mpr hp)
    rw [CNF.eval_flatMap_eq_true_iff] at hp_sp
    have ht_sp := hp_sp (inst.firstSlot S p hne) ((Finset.mem_sort (· ≤ ·)).mpr ht_Ap)
    rw [CNF.eval_flatMap_eq_true_iff] at ht_sp
    have hk_sp := ht_sp k (List.mem_range'_1.mpr ⟨hk1, by omega⟩)
    dsimp only at hk_sp
    rw [inst.le_internalIdle_iff_add_le_lastSlot hno hp k hk1]
    by_cases hs : inst.firstSlot S p hne + (inst.participantMeetings p).card + k - 1 ≤
        inst.numSlots
    · simp only [hs, ↓reduceIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
        Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk, Bool.or_eq_true,
        beq_iff_eq] at hk_sp
      have hiff_s : σ (.thresh p k) = true ↔
          σ (.suff p (inst.firstSlot S p hne + (inst.participantMeetings p).card + k - 1)) =
            true := by
        rcases hk_sp with ⟨hc1, hc2⟩
        constructor
        · intro hth
          rcases hc1 with hf | hthf | hsuf
          · rw [hft] at hf; cases hf
          · rw [hth] at hthf; cases hthf
          · exact hsuf
        · intro hsuf
          rcases hc2 with hf | hth | hsuff'
          · rw [hft] at hf; cases hf
          · exact hth
          · rw [hsuf] at hsuff'; cases hsuff'
      have hs_slot :
          inst.firstSlot S p hne + (inst.participantMeetings p).card + k - 1 ∈ inst.slots :=
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht_slot).1; omega, hs⟩
      rw [hiff_s, hsuff p hp _ hs_slot]
      constructor
      · rintro ⟨m, hm, hle⟩
        exact hle.trans (inst.le_lastSlot S hne hm)
      · intro hle
        rcases inst.exists_mem_eq_lastSlot S hne with ⟨m₁, hm₁, hL⟩
        exact ⟨m₁, hm₁, hL.symm ▸ hle⟩
    · simp only [hs, ↓reduceIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
        Clause.eval_nil, Bool.or_false, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq] at hk_sp
      have hth_false : σ (.thresh p k) = false := by
        rcases hk_sp with hf | hthf
        · rw [hft] at hf; cases hf
        · exact hthf
      have hL_le_h : inst.lastSlot S p hne ≤ inst.numSlots := by
        rcases inst.exists_mem_eq_lastSlot S hne with ⟨m₁, _, hL⟩
        exact hL ▸ (Finset.mem_Icc.mp (hA m₁ (hSA m₁))).2
      constructor
      · intro hth
        rw [hth_false] at hth
        cases hth
      · intro hle
        omega
  -- Step 6: Range literals `Θ_k^{max}`, `Θ_k^{min}`, `g_k`, and sum `∑_{k=1}^U g_k = Δ_I(S)`
  refine ⟨hocc, hfirst, hthresh, fun hcard2 ↦ ?_⟩
  have hPne : inst.activeParticipants.Nonempty := Finset.card_pos.mp (by omega)
  have hrange_on : ∀ k, 1 ≤ k → k ≤ inst.globalIdleUpperBound A →
      (σ (.gap k) = true ↔
        (inst.activeParticipants.image (inst.internalIdle S)).min' (hPne.image _) < k ∧
        k ≤ (inst.activeParticipants.image (inst.internalIdle S)).max' (hPne.image _)) := by
    intro k hk1 hkU
    simp only [rangeObjectiveCNF, hcard2, ↓reduceIte, CNF.eval_flatMap_eq_true_iff] at hrange_cnf
    have hk_cnf := hrange_cnf k (List.mem_range'_1.mpr ⟨hk1, by omega⟩)
    simp only [CNF.eval_append, Bool.and_eq_true] at hk_cnf
    rcases hk_cnf with ⟨⟨hmax_cnf, hmin_cnf⟩, hgap_cnf⟩
    have hmax_iff : σ (.thetaMax k) = true ↔
        k ≤ (inst.activeParticipants.image (inst.internalIdle S)).max' (hPne.image _) := by
      rw [eval_iffOrCNF_eq_true_iff] at hmax_cnf
      rw [hmax_cnf]
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Literal.eval_eq_true_iff]
      constructor
      · rintro ⟨_, ⟨p, ⟨hp, hkUp⟩, rfl⟩, hth⟩
        have hle := (hthresh p hp k hk1 hkUp).mp hth
        exact hle.trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp))
      · intro hle
        rcases Finset.mem_image.mp
          (Finset.max'_mem (inst.activeParticipants.image (inst.internalIdle S))
            (hPne.image (inst.internalIdle S))) with ⟨p, hp, hpeq⟩
        have hle_p : k ≤ inst.internalIdle S p := by rw [hpeq]; exact hle
        have hkUp : k ≤ inst.idleUpperBound A p :=
          hle_p.trans (inst.internalIdle_le_idleUpperBound hSA p)
        exact ⟨(.thresh p k, true), ⟨p, ⟨hp, hkUp⟩, rfl⟩, (hthresh p hp k hk1 hkUp).mpr hle_p⟩
    have hmin_iff : σ (.thetaMin k) = true ↔
        k ≤ (inst.activeParticipants.image (inst.internalIdle S)).min' (hPne.image _) := by
      split_ifs at hmin_cnf with hall
      · rw [eval_iffAndCNF_eq_true_iff] at hmin_cnf
        rw [hmin_cnf]
        simp only [List.mem_map, Finset.mem_toList, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, Literal.eval_eq_true_iff]
        constructor
        · intro hall_th
          apply Finset.le_min'
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
          exact (hthresh p hp k hk1 (hall p hp)).mp (hall_th p hp)
        · intro hle p hp
          have hle_p : k ≤ inst.internalIdle S p :=
            hle.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp))
          exact (hthresh p hp k hk1 (hall p hp)).mpr hle_p
      · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
          Bool.or_false, Literal.eval_mk, beq_iff_eq] at hmin_cnf
        push Not at hall
        rcases hall with ⟨p, hp, hgt⟩
        have hp_le : inst.internalIdle S p ≤ inst.idleUpperBound A p :=
          inst.internalIdle_le_idleUpperBound hSA p
        have hmin_le : (inst.activeParticipants.image (inst.internalIdle S)).min' (hPne.image _) ≤
            inst.internalIdle S p :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
        constructor
        · intro htr; rw [hmin_cnf] at htr; cases htr
        · intro hle; omega
    rw [eval_iffAndCNF_eq_true_iff] at hgap_cnf
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Literal.eval_eq_true_iff] at hgap_cnf
    rw [hgap_cnf, hmax_iff, Bool.eq_false_iff, ne_eq, hmin_iff]
    omega
  refine ⟨hrange_on, ?_⟩
  have hcongr : (List.range' 1 (inst.globalIdleUpperBound A)).countP (fun k ↦ σ (.gap k)) =
      (List.range' 1 (inst.globalIdleUpperBound A)).countP
        (fun k ↦ decide
          ((inst.activeParticipants.image (inst.internalIdle S)).min' (hPne.image _) < k ∧
           k ≤ (inst.activeParticipants.image (inst.internalIdle S)).max' (hPne.image _))) := by
    apply List.countP_congr
    intro k hk
    rw [List.mem_range'_1] at hk
    rw [decide_eq_true_eq]
    exact hrange_on k hk.1 (by omega)
  rw [hcongr]
  have hmax_le_U :
      (inst.activeParticipants.image (inst.internalIdle S)).max' (hPne.image _) ≤
        inst.globalIdleUpperBound A := by
    rcases Finset.mem_image.mp
      (Finset.max'_mem (inst.activeParticipants.image (inst.internalIdle S))
        (hPne.image (inst.internalIdle S))) with ⟨p, hp, hpeq⟩
    rw [← hpeq]
    exact (inst.internalIdle_le_idleUpperBound hSA p).trans (inst.idleUpperBound_le_global A hp)
  rw [countP_range'_Ioc hmax_le_U]
  exact (inst.idleRange_eq_max'_sub_min' S hPne).symm

/-- **Completeness of `idleEncodingCNF`**: for any conflict-free schedule `S` within `A ⊆ T`
and any base assignment `σ₀` agreeing with `scheduleIndicator S` on `A`,
`canonicalIdleAssign inst A S σ₀` satisfies `idleEncodingCNF inst A` and agrees with `σ₀` on all
non-idle variables. -/
theorem idleEncodingCNF_complete (inst : B2BInstance M P) {A : M → Finset ℕ}
    (hA : ∀ m, A m ⊆ inst.slots) {S : M → ℕ}
    (hSA : ∀ m, S m ∈ A m) (hno : inst.SatisfiesParticipantNonOverlap S)
    (σ₀ : EncodingVar M P → Bool)
    (hσ₀ : ∀ m, ∀ t ∈ A m, σ₀ (.assign m t) = decide (S m = t)) :
    (inst.idleEncodingCNF A).eval (inst.canonicalIdleAssign A S σ₀) = true := by
  have hS_slots : ∀ m, 1 ≤ S m ∧ S m ≤ inst.numSlots := fun m ↦ Finset.mem_Icc.mp (hA m (hSA m))
  unfold idleEncodingCNF
  simp only [CNF.eval_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- `occDefCNF`
    rw [occDefCNF, CNF.eval_flatMap_eq_true_iff]
    intro p _
    rw [CNF.eval_flatMap_eq_true_iff]
    intro t _
    rw [eval_iffOrCNF_eq_true_iff]
    simp only [canonicalIdleAssign, decide_eq_true_eq, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, Literal.eval_eq_true_iff]
    constructor
    · rintro ⟨m, hm, hSm⟩
      have htA : t ∈ A m := hSm ▸ hSA m
      exact ⟨(.assign m t, true), ⟨m, ⟨hm, htA⟩, rfl⟩, by simp [hσ₀ m t htA, hSm]⟩
    · rintro ⟨_, ⟨m, ⟨hm, htA⟩, rfl⟩, hσm⟩
      dsimp only at hσm
      rw [hσ₀ m t htA, decide_eq_true_eq] at hσm
      exact ⟨m, hm, hσm⟩
  · -- `prefDefCNF`
    rw [prefDefCNF, CNF.eval_flatMap_eq_true_iff]
    intro p _
    rw [CNF.eval_flatMap_eq_true_iff]
    intro t _
    split_ifs with ht1
    · subst ht1
      rw [eval_iffOrCNF_eq_true_iff]
      simp only [canonicalIdleAssign, List.mem_singleton, exists_eq_left,
        Literal.eval_eq_true_iff, decide_eq_true_eq]
      exact ⟨fun ⟨m, hm, hle⟩ ↦ ⟨m, hm, by have := (hS_slots m).1; omega⟩,
        fun ⟨m, hm, hEq⟩ ↦ ⟨m, hm, le_of_eq hEq⟩⟩
    · rw [eval_iffOrCNF_eq_true_iff]
      simp only [canonicalIdleAssign, List.mem_cons, List.not_mem_nil, or_false, or_and_right,
        exists_or, exists_eq_left, Literal.eval_eq_true_iff, decide_eq_true_eq]
      constructor
      · rintro ⟨m, hm, hle⟩
        rcases lt_or_eq_of_le hle with hlt | hEq
        · exact Or.inl ⟨m, hm, by omega⟩
        · exact Or.inr ⟨m, hm, hEq⟩
      · rintro (⟨m, hm, hle⟩ | ⟨m, hm, hEq⟩)
        · exact ⟨m, hm, by omega⟩
        · exact ⟨m, hm, by omega⟩
  · -- `suffDefCNF`
    rw [suffDefCNF, CNF.eval_flatMap_eq_true_iff]
    intro p _
    rw [CNF.eval_flatMap_eq_true_iff]
    intro t _
    split_ifs with hth
    · subst hth
      rw [eval_iffOrCNF_eq_true_iff]
      simp only [canonicalIdleAssign, List.mem_singleton, exists_eq_left,
        Literal.eval_eq_true_iff, decide_eq_true_eq]
      exact ⟨fun ⟨m, hm, hle⟩ ↦ ⟨m, hm, by have := (hS_slots m).2; omega⟩,
        fun ⟨m, hm, hEq⟩ ↦ ⟨m, hm, le_of_eq hEq.symm⟩⟩
    · rw [eval_iffOrCNF_eq_true_iff]
      simp only [canonicalIdleAssign, List.mem_cons, List.not_mem_nil, or_false, or_and_right,
        exists_or, exists_eq_left, Literal.eval_eq_true_iff, decide_eq_true_eq]
      constructor
      · rintro ⟨m, hm, hle⟩
        rcases eq_or_lt_of_le hle with hEq | hlt
        · exact Or.inl ⟨m, hm, hEq.symm⟩
        · exact Or.inr ⟨m, hm, by omega⟩
      · rintro (⟨m, hm, hEq⟩ | ⟨m, hm, hle⟩)
        · exact ⟨m, hm, by omega⟩
        · exact ⟨m, hm, by omega⟩
  · -- `firstDefCNF`
    rw [firstDefCNF, CNF.eval_flatMap_eq_true_iff]
    intro p _
    rw [CNF.eval_flatMap_eq_true_iff]
    intro t _
    split_ifs with ht1
    · subst ht1
      rw [eval_iffAndCNF_eq_true_iff]
      simp only [canonicalIdleAssign, List.mem_singleton, forall_eq,
        Literal.eval_eq_true_iff, decide_eq_true_eq]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun m _ ↦ (hS_slots m).1⟩⟩
    · rw [eval_iffAndCNF_eq_true_iff]
      simp only [canonicalIdleAssign, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Literal.eval_eq_true_iff, decide_eq_true_eq, decide_eq_false_iff_not]
      push Not
      constructor
      · rintro ⟨hex, hall⟩
        refine ⟨hex, fun m hm ↦ ?_⟩
        have hle := hall m hm
        have hpos := (hS_slots m).1
        omega
      · rintro ⟨hex, hgt⟩
        refine ⟨hex, fun m hm ↦ ?_⟩
        have := hgt m hm
        omega
  · -- `spanThresholdCNF`
    rw [spanThresholdCNF, CNF.eval_flatMap_eq_true_iff]
    intro p hp_mem
    have hp : p ∈ inst.activeParticipants := Finset.mem_toList.mp hp_mem
    have h2 : 2 ≤ (inst.participantMeetings p).card := (mem_activeParticipants inst).mp hp
    have hne : (inst.participantMeetings p).Nonempty := Finset.card_pos.mp (by omega)
    rw [CNF.eval_flatMap_eq_true_iff]
    intro t _
    rw [CNF.eval_flatMap_eq_true_iff]
    intro k hk_mem
    have hk := List.mem_range'_1.mp hk_mem
    have hkU : k ≤ inst.idleUpperBound A p := by omega
    dsimp only
    by_cases hf : inst.canonicalIdleAssign A S σ₀ (.first p t) = true
    · have ht_eq : t = inst.firstSlot S p hne := by
        simp only [canonicalIdleAssign, decide_eq_true_eq] at hf
        rcases hf with ⟨⟨m, hm, hSm⟩, hall⟩
        apply le_antisymm
        · rcases inst.exists_mem_eq_firstSlot S hne with ⟨m₀, hm₀, hF⟩
          exact hF ▸ hall m₀ hm₀
        · exact hSm ▸ inst.firstSlot_le S hne hm
      have hiff_s : k ≤ inst.internalIdle S p ↔
          ∃ m ∈ inst.participantMeetings p,
            t + (inst.participantMeetings p).card + k - 1 ≤ S m := by
        rw [inst.le_internalIdle_iff_add_le_lastSlot hno hp k hk.1, ← ht_eq]
        constructor
        · intro hle
          rcases inst.exists_mem_eq_lastSlot S hne with ⟨m₁, hm₁, hL⟩
          exact ⟨m₁, hm₁, hL.symm ▸ hle⟩
        · rintro ⟨m, hm, hle⟩
          exact hle.trans (inst.le_lastSlot S hne hm)
      split_ifs with hs
      · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true, Clause.eval_cons,
          Clause.eval_nil, Bool.or_false, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq,
          canonicalIdleAssign, decide_eq_false_iff_not, decide_eq_true_eq]
        constructor
        · by_cases hle : k ≤ inst.internalIdle S p
          · exact Or.inr (Or.inr (hiff_s.mp hle))
          · exact Or.inr (Or.inl fun h ↦ hle h.1)
        · by_cases hle : k ≤ inst.internalIdle S p
          · exact Or.inr (Or.inl ⟨hle, hkU⟩)
          · exact Or.inr (Or.inr fun h ↦ hle (hiff_s.mpr h))
      · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
          Bool.or_false, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq, canonicalIdleAssign,
          decide_eq_false_iff_not]
        right
        intro h
        rcases hiff_s.mp h.1 with ⟨m, _, hle⟩
        have hSm := (hS_slots m).2
        omega
    · have hff : inst.canonicalIdleAssign A S σ₀ (.first p t) = false := Bool.eq_false_iff.mpr hf
      split_ifs <;>
        simp [CNF.eval_cons, Clause.eval_cons, Literal.eval_mk, hff]
  · -- `rangeObjectiveCNF`
    unfold rangeObjectiveCNF
    split_ifs with hcard2
    · rw [CNF.eval_flatMap_eq_true_iff]
      intro k hk_mem
      have hk := List.mem_range'_1.mp hk_mem
      dsimp only
      simp only [CNF.eval_append, Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [eval_iffOrCNF_eq_true_iff]
        simp only [canonicalIdleAssign, decide_eq_true_eq, List.mem_map, Finset.mem_toList,
          Finset.mem_filter, Literal.eval_eq_true_iff]
        constructor
        · rintro ⟨p, hp, hle⟩
          have hkUp := hle.trans (inst.internalIdle_le_idleUpperBound hSA p)
          exact ⟨(.thresh p k, true), ⟨p, ⟨hp, hkUp⟩, rfl⟩, by simp [hle, hkUp]⟩
        · rintro ⟨_, ⟨p, ⟨hp, _⟩, rfl⟩, hle⟩
          simp only [decide_eq_true_eq] at hle
          exact ⟨p, hp, hle.1⟩
      · split_ifs with hall
        · rw [eval_iffAndCNF_eq_true_iff]
          simp only [canonicalIdleAssign, decide_eq_true_eq, List.mem_map, Finset.mem_toList,
            forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Literal.eval_eq_true_iff]
          exact ⟨fun h p hp ↦ ⟨h p hp, hall p hp⟩, fun h p hp ↦ (h p hp).1⟩
        · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
            Clause.eval_nil, Bool.or_false, Literal.eval_mk, beq_iff_eq, canonicalIdleAssign,
            decide_eq_false_iff_not]
          push Not at hall
          rcases hall with ⟨p, hp, hgt⟩
          intro hall_idle
          have := hall_idle p hp
          have := inst.internalIdle_le_idleUpperBound hSA p
          omega
      · rw [eval_iffAndCNF_eq_true_iff]
        simp [canonicalIdleAssign]
    · exact CNF.eval_nil _

/-! ### Auxiliary Variable and Clause Count Bounds (`main.tex:254`) -/

/-- Exact count of auxiliary variables introduced by the span and range construction (`y`, `P`,
`R`, `f`, `θ`, `Θ^max`, `Θ^min`, `g`). -/
@[expose] def idleAuxVarCount (inst : B2BInstance M P) (A : M → Finset ℕ) : ℕ :=
  Fintype.card P * inst.numSlots +
    3 * inst.activeParticipants.card * inst.numSlots +
    (∑ p ∈ inst.activeParticipants, inst.idleUpperBound A p) +
    if 2 ≤ inst.activeParticipants.card then 3 * inst.globalIdleUpperBound A else 0

/-- **Auxiliary variable bound (`main.tex:254`)**: the span and range construction introduces
`O(|P||T| + ∑_{p ∈ P★} U_p)` auxiliary variables (explicitly at most
`4 |P| h + 4 ∑_{p ∈ P★} U_p`). -/
theorem idleAuxVarCount_le (inst : B2BInstance M P) (A : M → Finset ℕ) :
    inst.idleAuxVarCount A ≤
      4 * Fintype.card P * inst.numSlots +
        4 * ∑ p ∈ inst.activeParticipants, inst.idleUpperBound A p := by
  have hPstar : inst.activeParticipants.card ≤ Fintype.card P := Finset.card_le_univ _
  have hU : inst.globalIdleUpperBound A ≤ ∑ p ∈ inst.activeParticipants, inst.idleUpperBound A p :=
    inst.globalIdleUpperBound_le_sum A
  have hmul : inst.activeParticipants.card * inst.numSlots ≤ Fintype.card P * inst.numSlots :=
    Nat.mul_le_mul_right _ hPstar
  unfold idleAuxVarCount
  rw [Nat.mul_assoc 3, Nat.mul_assoc 4]
  split_ifs <;> omega

/-- **Clause count bound (`main.tex:254`)**: `idleEncodingCNF` introduces
`O(|M||T| + |P||T| + ∑_{p ∈ P★} |A_p| U_p)` clauses (explicitly at most
`2 |M| h + 10 |P| h + 9 ∑_{p ∈ P★} |A_p| U_p`). -/
theorem length_idleEncodingCNF_le (inst : B2BInstance M P) (A : M → Finset ℕ) :
    (inst.idleEncodingCNF A).length ≤
      2 * Fintype.card M * inst.numSlots +
        10 * Fintype.card P * inst.numSlots +
        9 * ∑ p ∈ inst.activeParticipants,
          (inst.participantDomain A p).card * inst.idleUpperBound A p := by
  have hslots_len : (inst.slots.sort (· ≤ ·)).length = inst.numSlots := by
    rw [Finset.length_sort, inst.card_slots]
  have hPstar : inst.activeParticipants.card ≤ Fintype.card P := Finset.card_le_univ _
  -- 1. `occDefCNF`: ≤ 2 |M| h + |P| h
  have hocc_le : (inst.occDefCNF A).length ≤
      2 * Fintype.card M * inst.numSlots + Fintype.card P * inst.numSlots := by
    have h1 : (inst.occDefCNF A).length ≤
        ((Finset.univ : Finset P).toList.map fun p ↦
          inst.numSlots * ((inst.participantMeetings p).card + 1)).sum := by
      unfold occDefCNF
      apply length_flatMap_le_sum
      intro p _
      refine (length_flatMap_le_sum (inst.slots.sort (· ≤ ·)) _
        (fun _ ↦ (inst.participantMeetings p).card + 1) ?_).trans (by simp [hslots_len])
      intro t _
      rw [length_iffOrCNF, List.length_map, Finset.length_toList]
      exact Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset _ _)) 1
    have hsum_eq :
        ((Finset.univ : Finset P).toList.map fun p ↦
          inst.numSlots * ((inst.participantMeetings p).card + 1)).sum =
          ∑ p : P, inst.numSlots * ((inst.participantMeetings p).card + 1) :=
      Finset.sum_map_toList Finset.univ _
    have hdouble : ∑ p : P, (inst.participantMeetings p).card = 2 * Fintype.card M :=
      inst.sum_card_participantMeetings
    have hcalc : ∑ p : P, inst.numSlots * ((inst.participantMeetings p).card + 1) =
        2 * Fintype.card M * inst.numSlots + Fintype.card P * inst.numSlots := by
      have h1s : (∑ _p : P, (1 : ℕ)) = Fintype.card P := by simp
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hdouble, h1s, Nat.mul_add]
      ac_rfl
    omega
  -- 2. `prefDefCNF`, `suffDefCNF`, `firstDefCNF`: each ≤ 3 |P★| h ≤ 3 |P| h
  have hthree : ∀ (f : P → ℕ → CNF (EncodingVar M P)),
      (∀ p t, (f p t).length ≤ 3) →
      (inst.activeParticipants.toList.flatMap fun p ↦
        (inst.slots.sort (· ≤ ·)).flatMap (f p)).length ≤ 3 * (Fintype.card P * inst.numSlots) := by
    intro f hf
    have h1 : (inst.activeParticipants.toList.flatMap fun p ↦
        (inst.slots.sort (· ≤ ·)).flatMap (f p)).length ≤
        (inst.activeParticipants.toList.map fun _ ↦ inst.numSlots * 3).sum := by
      apply length_flatMap_le_sum
      intro p _
      have h2 := length_flatMap_le_sum (inst.slots.sort (· ≤ ·)) (f p) (fun _ ↦ 3)
        (fun t _ ↦ hf p t)
      simpa [hslots_len] using h2
    have h2 : (inst.activeParticipants.toList.map fun _ ↦ inst.numSlots * 3).sum =
        inst.activeParticipants.card * (inst.numSlots * 3) := by
      simp [Finset.length_toList]
    have hmul : inst.activeParticipants.card * (inst.numSlots * 3) ≤
        Fintype.card P * (inst.numSlots * 3) := Nat.mul_le_mul_right _ hPstar
    have hrearr : Fintype.card P * (inst.numSlots * 3) = 3 * (Fintype.card P * inst.numSlots) := by
      ac_rfl
    omega
  have hpref_le : inst.prefDefCNF.length ≤ 3 * (Fintype.card P * inst.numSlots) :=
    hthree _ fun p t ↦ by split_ifs <;> simp
  have hsuff_le : inst.suffDefCNF.length ≤ 3 * (Fintype.card P * inst.numSlots) :=
    hthree _ fun p t ↦ by split_ifs <;> simp
  have hfirst_le : inst.firstDefCNF.length ≤ 3 * (Fintype.card P * inst.numSlots) :=
    hthree _ fun p t ↦ by split_ifs <;> simp
  -- 3. `spanThresholdCNF`: ≤ 2 ∑_{p ∈ P★} |A_p| U_p
  have hspan_le : (inst.spanThresholdCNF A).length ≤
      2 * ∑ p ∈ inst.activeParticipants,
        (inst.participantDomain A p).card * inst.idleUpperBound A p := by
    have h1 : (inst.spanThresholdCNF A).length ≤
        (inst.activeParticipants.toList.map fun p ↦
          (inst.participantDomain A p).card * (inst.idleUpperBound A p * 2)).sum := by
      unfold spanThresholdCNF
      apply length_flatMap_le_sum
      intro p _
      refine (length_flatMap_le_sum ((inst.participantDomain A p).sort (· ≤ ·)) _
        (fun _ ↦ inst.idleUpperBound A p * 2) ?_).trans (by simp [Finset.length_sort])
      intro t _
      refine (length_flatMap_le_sum (List.range' 1 (inst.idleUpperBound A p)) _
        (fun _ ↦ 2) ?_).trans (by simp [List.length_range'])
      intro k _
      dsimp only
      split_ifs <;> simp
    rw [Finset.sum_map_toList] at h1
    have hrearr :
        ∑ p ∈ inst.activeParticipants,
          (inst.participantDomain A p).card * (inst.idleUpperBound A p * 2) =
        2 * ∑ p ∈ inst.activeParticipants,
          (inst.participantDomain A p).card * inst.idleUpperBound A p := by
      rw [Finset.mul_sum]
      congr 1; ext p; ac_rfl
    omega
  -- 4. `rangeObjectiveCNF`: ≤ 7 ∑_{p ∈ P★} U_p ≤ 7 ∑_{p ∈ P★} |A_p| U_p
  have hsumU_le : ∑ p ∈ inst.activeParticipants, inst.idleUpperBound A p ≤
      ∑ p ∈ inst.activeParticipants,
        (inst.participantDomain A p).card * inst.idleUpperBound A p := by
    apply Finset.sum_le_sum
    intro p _
    by_cases h0 : inst.idleUpperBound A p = 0
    · simp [h0]
    · have h1 := inst.one_le_card_participantDomain_of_pos (Nat.pos_of_ne_zero h0)
      calc
        inst.idleUpperBound A p = 1 * inst.idleUpperBound A p := (Nat.one_mul _).symm
        _ ≤ (inst.participantDomain A p).card * inst.idleUpperBound A p :=
          Nat.mul_le_mul_right _ h1
  have hrange_le : (inst.rangeObjectiveCNF A).length ≤
      7 * ∑ p ∈ inst.activeParticipants, inst.idleUpperBound A p := by
    unfold rangeObjectiveCNF
    split_ifs with hcard2
    · let U := inst.globalIdleUpperBound A
      have h1 :
          ((List.range' 1 U).flatMap fun k ↦
            let maxLits : List (Literal (EncodingVar M P)) :=
              (inst.activeParticipants.filter fun p ↦ k ≤ inst.idleUpperBound A p).toList.map
                fun p ↦ (.thresh p k, true)
            let maxCNF := iffOrCNF (.thetaMax k) maxLits
            let minCNF :=
              if ∀ p ∈ inst.activeParticipants, k ≤ inst.idleUpperBound A p then
                iffAndCNF (.thetaMin k)
                  (inst.activeParticipants.toList.map fun p ↦ (.thresh p k, true))
              else
                [[(.thetaMin k, false)]]
            let gapCNF := iffAndCNF (.gap k) [(.thetaMax k, true), (.thetaMin k, false)]
            maxCNF ++ minCNF ++ gapCNF).length ≤
          ((List.range' 1 U).map fun k ↦
            5 + 2 *
              (inst.activeParticipants.filter fun p ↦ k ≤ inst.idleUpperBound A p).card).sum := by
        apply length_flatMap_le_sum
        intro k _
        dsimp only
        simp only [List.length_append, length_iffOrCNF, length_iffAndCNF, List.length_map,
          Finset.length_toList, List.length_cons, List.length_nil]
        split_ifs with hall
        · have hfilter_eq : (inst.activeParticipants.filter fun p ↦ k ≤ inst.idleUpperBound A p) =
              inst.activeParticipants := Finset.filter_true_of_mem hall
          simp only [hfilter_eq, length_iffAndCNF, List.length_map, Finset.length_toList]
          omega
        · simp only [List.length_singleton]
          omega
      have hsum_k :
          ((List.range' 1 U).map fun k ↦
            5 + 2 *
              (inst.activeParticipants.filter fun p ↦ k ≤ inst.idleUpperBound A p).card).sum =
          5 * U + 2 * ∑ p ∈ inst.activeParticipants, inst.idleUpperBound A p := by
        have htoFin : ∀ n (f : ℕ → ℕ),
            ((List.range' 1 n).map f).sum = ∑ k ∈ Finset.Icc 1 n, f k := by
          intro n f
          induction n with
          | zero => simp
          | succ n ih =>
            have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
              ext k
              simp only [Finset.mem_Icc, Finset.mem_insert]
              omega
            have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
              simp only [Finset.mem_Icc]
              omega
            have h1n : 1 + 1 * n = n + 1 := by omega
            rw [List.range'_concat, h1n, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton, ih, hIcc, Finset.sum_insert hnotmem]
            omega
        rw [htoFin U, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hconst : ∑ _k ∈ Finset.Icc 1 U, 5 = 5 * U := by
          simp only [Finset.sum_const, Nat.card_Icc]
          simp [mul_comm]
        have hdouble :
            ∑ k ∈ Finset.Icc 1 U,
              (inst.activeParticipants.filter fun p ↦ k ≤ inst.idleUpperBound A p).card =
            ∑ p ∈ inst.activeParticipants, inst.idleUpperBound A p := by
          calc
            ∑ k ∈ Finset.Icc 1 U,
                (inst.activeParticipants.filter fun p ↦ k ≤ inst.idleUpperBound A p).card
              = ∑ k ∈ Finset.Icc 1 U,
                  ∑ p ∈ inst.activeParticipants, if k ≤ inst.idleUpperBound A p then 1 else 0 := by
                  congr 1; ext k; rw [Finset.card_filter]
            _ = ∑ p ∈ inst.activeParticipants,
                  ∑ k ∈ Finset.Icc 1 U, if k ≤ inst.idleUpperBound A p then 1 else 0 :=
                  Finset.sum_comm
            _ = ∑ p ∈ inst.activeParticipants, inst.idleUpperBound A p := by
                  apply Finset.sum_congr rfl
                  intro p hp
                  have hUp_le : inst.idleUpperBound A p ≤ U :=
                    inst.idleUpperBound_le_global A hp
                  have hfilt : (Finset.Icc 1 U).filter (fun k ↦ k ≤ inst.idleUpperBound A p) =
                      Finset.Icc 1 (inst.idleUpperBound A p) := by
                    ext k
                    simp only [Finset.mem_filter, Finset.mem_Icc]
                    omega
                  rw [← Finset.card_filter, hfilt, Nat.card_Icc]
                  omega
        rw [hconst, hdouble]
      have hU_le := inst.globalIdleUpperBound_le_sum A
      exact h1.trans (by omega)
    · simp
  unfold idleEncodingCNF
  simp only [List.length_append]
  rw [Nat.mul_assoc 10]
  omega

end B2BInstance

end Papers.arxiv_2608_00614
