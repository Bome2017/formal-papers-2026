module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kusper, "A Non-CDCL SAT Solver with
   Early Conflict Detection: The Watched-Literal-Based CSFLOC Solver", arXiv:2608.24255,
   https://arxiv.org/abs/2608.24255, DOI: https://doi.org/10.4204/EPTCS.451.15. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24255.PrefixPropagation
import Mathlib.Data.Finset.Card

/-!
# Two-Watched-Literal Data Structure, Trail, and Resolution-Based Explanations

This module formalizes the two-watched-literal clause representation, watch-list inspection and
watch movement, reset invariance of watched positions (Section 4.1 & Section 5 of
`arXiv:2608.24255`), the prefix-propagation trail, and the resolution-based explanation builder
(`explainClause`).

## Main definitions

* `allLiterals`, `clauseLits`: computable duplicate-free literal enumerations over `Fin n`.
* `WatchedClause`, `WatchSafe`, `watchList`, `WatchInspectResult`, `inspectWatch`, `initWatches`:
  two-watched-literal data structure and watch-update step.
* `TrailEntry`, `trailAssign`, `trailVars`, `TrailInv`: prefix-propagation trail and invariant.
* `resolveOnLit`, `explainClause`: resolution-based explanation clause construction.

## Main results

* `not_isConflictUnder_of_watchSafe`, `not_isUnitUnder_of_watchSafe`: soundness of the watch
  invariant.
* `watchSafe_empty`, `watchSafe_of_unassign`: unassigning variables when resetting between counter
  values never invalidates watched positions (Section 5, `main.tex`, L510).
* `inspectWatch_spec`: correctness of watch movement, satisfaction, unit, and conflict detection.
* `explainClause_unit_spec`, `explainClause_conflict_spec`, `explainClause_earlyConflict_spec`:
  explanation clauses are derived by resolution from `S` and produce prefix-valid causes, jump
  causes, and opposite prefix-valid pairs for early conflict detection.
-/

public section

namespace Papers.arxiv_2608_24255

open Cslib.Logic.PL
open Cslib.BitString

/-! ### Helper Lemmas for Negated Literals -/

private theorem eq_negate_of_eq_some_not {V : Type*} {l p : Literal V}
    (hv : l.1 = p.1) (hb : (some p.2 : Option Bool) = some (!l.2)) : l = p.negate := by
  rcases l with ⟨vl, bl⟩
  rcases p with ⟨vp, bp⟩
  simp only at hv
  subst hv
  have hpol : bp = !bl := Option.some.inj hb
  cases bl <;> cases bp <;> first | exact Bool.noConfusion hpol | rfl

/-! ### Computable Enumeration of Literals in a Clause -/

section ClauseLiterals

/-- Computable duplicate-free enumeration of all `2 * n` literals over `Fin n`. -/
@[expose] def allLiterals (n : ℕ) : List (Literal (Fin n)) :=
  (List.finRange n).flatMap fun i => [(i, false), (i, true)]

/-- Every literal over `Fin n` appears in `allLiterals n`. -/
theorem mem_allLiterals {n : ℕ} (l : Literal (Fin n)) : l ∈ allLiterals n := by
  rcases l with ⟨i, b⟩
  unfold allLiterals
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_finRange i, ?_⟩
  cases b <;> simp

/-- `allLiterals n` contains no duplicate literals. -/
theorem nodup_allLiterals (n : ℕ) : (allLiterals n).Nodup := by
  unfold allLiterals
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro i _
    rw [List.nodup_cons]
    refine ⟨?_, List.nodup_singleton _⟩
    intro h
    have heq := List.mem_singleton.mp h
    exact Bool.noConfusion (congrArg Prod.snd heq)
  · exact (List.nodup_finRange n).pairwise_of_forall_ne fun i _ j _ hne => by
      intro l hi hj
      rw [List.mem_cons, List.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with h | h <;>
        exact hne (congrArg Prod.fst h)

/-- Computable duplicate-free list of literals belonging to a finite clause `C`. -/
@[expose] def clauseLits {n : ℕ} (C : Finset (Literal (Fin n))) : List (Literal (Fin n)) :=
  (allLiterals n).filter fun l => decide (l ∈ C)

/-- Membership in `clauseLits C` coincides with membership in `C`. -/
theorem mem_clauseLits {n : ℕ} {C : Finset (Literal (Fin n))} {l : Literal (Fin n)} :
    l ∈ clauseLits C ↔ l ∈ C := by
  simp [clauseLits, mem_allLiterals]

/-- `clauseLits C` has no duplicates. -/
theorem nodup_clauseLits {n : ℕ} (C : Finset (Literal (Fin n))) : (clauseLits C).Nodup :=
  (nodup_allLiterals n).filter _

/-- The length of `clauseLits C` equals `C.card`. -/
theorem length_clauseLits {n : ℕ} (C : Finset (Literal (Fin n))) :
    (clauseLits C).length = C.card := by
  have heq : (clauseLits C).toFinset = C := by
    ext l
    simp [mem_clauseLits]
  calc
    (clauseLits C).length = (clauseLits C).toFinset.card :=
      (List.toFinset_card_of_nodup (nodup_clauseLits C)).symm
    _ = C.card := congrArg Finset.card heq

end ClauseLiterals

/-! ### Two-Watched-Literal Data Structure and Watch Invariant -/

section TwoWatchedLiterals

/-- A multi-literal clause equipped with two distinct watched literals (Section 4.1 & Section 5,
`main.tex`). -/
structure WatchedClause (n : ℕ) where
  /-- The underlying clause. -/
  clause : Finset (Literal (Fin n))
  /-- First watched literal. -/
  w₁ : Literal (Fin n)
  /-- Second watched literal. -/
  w₂ : Literal (Fin n)
  /-- First watched literal belongs to `clause`. -/
  w₁_mem : w₁ ∈ clause
  /-- Second watched literal belongs to `clause`. -/
  w₂_mem : w₂ ∈ clause
  /-- The two watched literals are distinct. -/
  w₁_ne_w₂ : w₁ ≠ w₂

/-- Two-watched-literal safety invariant: neither watched literal of `wc` is false under `A`. -/
def WatchSafe {n : ℕ} (wc : WatchedClause n) (A : PartialAssignment (Fin n)) : Prop :=
  ¬ LitFalseUnder A wc.w₁ ∧ ¬ LitFalseUnder A wc.w₂

/-- A clause satisfying `WatchSafe` cannot be conflicting under `A`. -/
theorem not_isConflictUnder_of_watchSafe {n : ℕ} {wc : WatchedClause n}
    {A : PartialAssignment (Fin n)} (hsafe : WatchSafe wc A) :
    ¬ IsConflictUnder A wc.clause :=
  fun hconf => hsafe.1 (isConflictUnder_iff.mp hconf wc.w₁ wc.w₁_mem)

/-- A clause satisfying `WatchSafe` cannot be unit under `A`. -/
theorem not_isUnitUnder_of_watchSafe {n : ℕ} {wc : WatchedClause n}
    {A : PartialAssignment (Fin n)} (hsafe : WatchSafe wc A) (u : Literal (Fin n)) :
    ¬ IsUnitUnder A wc.clause u := by
  intro hunit
  by_cases h : wc.w₁ = u
  · have hne : wc.w₂ ≠ u := fun h2 => wc.w₁_ne_w₂ (h.trans h2.symm)
    exact hsafe.2 (hunit.rest_false wc.w₂ (Finset.mem_erase.mpr ⟨hne, wc.w₂_mem⟩))
  · exact hsafe.1 (hunit.rest_false wc.w₁ (Finset.mem_erase.mpr ⟨h, wc.w₁_mem⟩))

/-- Every watched clause is safe under the empty partial assignment. -/
theorem watchSafe_empty {n : ℕ} (wc : WatchedClause n) :
    WatchSafe wc PartialAssignment.empty :=
  ⟨not_litFalseUnder_empty wc.w₁, not_litFalseUnder_empty wc.w₂⟩

/-- Reset invariance (Section 5, `main.tex`, L510): unassigning variables (passing to a partial
assignment `A'` extended by `A`) preserves `WatchSafe`, so watched positions do not need to be
restored when resetting prefix assignments between counter values. -/
theorem watchSafe_of_unassign {n : ℕ} {wc : WatchedClause n} {A A' : PartialAssignment (Fin n)}
    (hsub : ∀ v b, A' v = some b → A v = some b) (hsafe : WatchSafe wc A) :
    WatchSafe wc A' :=
  ⟨fun h => hsafe.1 (litFalseUnder_iff.mpr (hsub _ _ (litFalseUnder_iff.mp h))),
   fun h => hsafe.2 (litFalseUnder_iff.mpr (hsub _ _ (litFalseUnder_iff.mp h)))⟩

/-- Watch list for literal `f`: all watched clauses currently watching `f`. -/
@[expose] def watchList {n : ℕ} (ws : List (WatchedClause n)) (f : Literal (Fin n)) :
    List (WatchedClause n) :=
  ws.filter fun wc => decide (wc.w₁ = f ∨ wc.w₂ = f)

/-- A clause not on `watchList ws p.negate` remains `WatchSafe` when `p` is assigned true. -/
theorem watchSafe_assign_of_notMem_watchList {n : ℕ} {ws : List (WatchedClause n)}
    {wc : WatchedClause n} {A : PartialAssignment (Fin n)} {p : Literal (Fin n)}
    (hwc : wc ∈ ws) (hnot : wc ∉ watchList ws p.negate) (hsafe : WatchSafe wc A) :
    WatchSafe wc (fun v => if v = p.1 then some p.2 else A v) := by
  have hneq : wc.w₁ ≠ p.negate ∧ wc.w₂ ≠ p.negate := by
    simp only [watchList, List.mem_filter, decide_eq_true_eq, not_and, not_or] at hnot
    exact hnot hwc
  constructor
  · intro hf
    rw [litFalseUnder_iff] at hf
    split_ifs at hf with hv
    · exact hneq.1 (eq_negate_of_eq_some_not hv hf)
    · exact hsafe.1 (litFalseUnder_iff.mpr hf)
  · intro hf
    rw [litFalseUnder_iff] at hf
    split_ifs at hf with hv
    · exact hneq.2 (eq_negate_of_eq_some_not hv hf)
    · exact hsafe.2 (litFalseUnder_iff.mpr hf)

/-- Outcome of inspecting a watched clause `wc` when one of its watched literals becomes false. -/
inductive WatchInspectResult (n : ℕ) where
  /-- The other watched literal is already true; keep watches unchanged. -/
  | satisfied (wc : WatchedClause n) : WatchInspectResult n
  /-- A non-false replacement literal was found; move the watch to it. -/
  | moved (wc : WatchedClause n) : WatchInspectResult n
  /-- No replacement exists and the other watch `u` is unassigned; the clause is unit on `u`. -/
  | unit (wc : WatchedClause n) (u : Literal (Fin n)) : WatchInspectResult n
  /-- No replacement exists and the other watch is also false; the clause is conflicting. -/
  | conflict (wc : WatchedClause n) : WatchInspectResult n

/-- Search a list `L` of literals of `C` for a replacement literal `w ≠ other` that is not false
under `A`. -/
private def findReplacement {n : ℕ} (C : Finset (Literal (Fin n))) (A : PartialAssignment (Fin n))
    (other : Literal (Fin n)) :
    (L : List (Literal (Fin n))) → (∀ l ∈ L, l ∈ C) →
      Option { w' : Literal (Fin n) // w' ∈ C ∧ w' ≠ other ∧ ¬ LitFalseUnder A w' }
  | [], _ => none
  | w :: rest, hsub =>
    if h : w ≠ other ∧ ¬ LitFalseUnder A w then
      some ⟨w, hsub w List.mem_cons_self, h.1, h.2⟩
    else
      findReplacement C A other rest (fun l hl => hsub l (List.mem_cons_of_mem _ hl))

private theorem findReplacement_eq_none_spec {n : ℕ} (C : Finset (Literal (Fin n)))
    (A : PartialAssignment (Fin n)) (other : Literal (Fin n)) :
    ∀ (L : List (Literal (Fin n))) (hsub : ∀ l ∈ L, l ∈ C),
      findReplacement C A other L hsub = none →
      ∀ l ∈ L, l ≠ other → LitFalseUnder A l
  | [], _, _, _, hl, _ => nomatch hl
  | w :: rest, hsub, hnone, l, hl, hne => by
    unfold findReplacement at hnone
    split_ifs at hnone with hw
    rcases List.mem_cons.mp hl with rfl | hrest
    · by_contra hnf
      exact hw ⟨hne, hnf⟩
    · exact findReplacement_eq_none_spec C A other rest _ hnone l hrest hne

/-- Helper inspecting `wc` given its remaining watched literal `other ∈ wc.clause`. -/
private def inspectWatchWithOther {n : ℕ} (wc : WatchedClause n) (A : PartialAssignment (Fin n))
    (other : Literal (Fin n)) (hother : other ∈ wc.clause) : WatchInspectResult n :=
  if LitTrueUnder A other then
    .satisfied wc
  else
    match findReplacement wc.clause A other (clauseLits wc.clause)
        (fun _ h => mem_clauseLits.mp h) with
    | some ⟨w', hmem, hne, _⟩ =>
      .moved ⟨wc.clause, other, w', hother, hmem, hne.symm⟩
    | none =>
      if LitUnassignedUnder A other then
        .unit wc other
      else
        .conflict wc

/-- Inspect a watched clause `wc` watching a falsified literal `f` under partial assignment `A`
(Section 4.1, `main.tex`, L304–308). -/
def inspectWatch {n : ℕ} (wc : WatchedClause n) (A : PartialAssignment (Fin n))
    (f : Literal (Fin n)) : WatchInspectResult n :=
  if wc.w₁ = f then
    inspectWatchWithOther wc A wc.w₂ wc.w₂_mem
  else
    inspectWatchWithOther wc A wc.w₁ wc.w₁_mem

private theorem inspectWatchWithOther_spec {n : ℕ} (wc : WatchedClause n)
    (A : PartialAssignment (Fin n)) (other : Literal (Fin n)) (hother : other ∈ wc.clause) :
    match inspectWatchWithOther wc A other hother with
    | .satisfied wc' => wc' = wc ∧ ∃ l ∈ wc.clause, LitTrueUnder A l
    | .moved wc' =>
        wc'.clause = wc.clause ∧
        wc'.w₁ = other ∧
        ¬ LitFalseUnder A wc'.w₂
    | .unit wc' u => wc' = wc ∧ IsUnitUnder A wc.clause u
    | .conflict wc' => wc' = wc ∧ IsConflictUnder A wc.clause := by
  unfold inspectWatchWithOther
  split_ifs with htrue hunass
  · exact ⟨rfl, other, hother, htrue⟩
  · cases hfind : findReplacement wc.clause A other (clauseLits wc.clause)
        (fun _ h => mem_clauseLits.mp h) with
    | some w' =>
      exact ⟨rfl, rfl, w'.2.2.2⟩
    | none =>
      have hall_false : ∀ l ∈ wc.clause.erase other, LitFalseUnder A l := by
        intro l hl
        have ⟨hlne, hlC⟩ := Finset.mem_erase.mp hl
        exact findReplacement_eq_none_spec wc.clause A other (clauseLits wc.clause)
          (fun _ h => mem_clauseLits.mp h) hfind l (mem_clauseLits.mpr hlC) hlne
      exact ⟨rfl, ⟨hother, hunass, hall_false⟩⟩
  · cases hfind : findReplacement wc.clause A other (clauseLits wc.clause)
        (fun _ h => mem_clauseLits.mp h) with
    | some w' =>
      exact ⟨rfl, rfl, w'.2.2.2⟩
    | none =>
      have hall_false : ∀ l ∈ wc.clause.erase other, LitFalseUnder A l := by
        intro l hl
        have ⟨hlne, hlC⟩ := Finset.mem_erase.mp hl
        exact findReplacement_eq_none_spec wc.clause A other (clauseLits wc.clause)
          (fun _ h => mem_clauseLits.mp h) hfind l (mem_clauseLits.mpr hlC) hlne
      refine ⟨rfl, isConflictUnder_iff.mpr ?_⟩
      intro l hl
      by_cases hlo : l = other
      · subst hlo
        rw [litFalseUnder_iff]
        rw [litTrueUnder_iff] at htrue
        rw [litUnassignedUnder_iff] at hunass
        rcases l with ⟨v, b⟩
        cases hAv : A v with
        | none => exact absurd hAv hunass
        | some bv =>
          cases b <;> cases bv
          · exact absurd hAv htrue
          · rfl
          · rfl
          · exact absurd hAv htrue
      · exact hall_false l (Finset.mem_erase.mpr ⟨hlo, hl⟩)

/-- Complete correctness specification of `inspectWatch`. -/
theorem inspectWatch_spec {n : ℕ} (wc : WatchedClause n) (A : PartialAssignment (Fin n))
    (f : Literal (Fin n)) :
    match inspectWatch wc A f with
    | .satisfied wc' => wc' = wc ∧ ∃ l ∈ wc.clause, LitTrueUnder A l
    | .moved wc' =>
        wc'.clause = wc.clause ∧
        wc'.w₁ = (if wc.w₁ = f then wc.w₂ else wc.w₁) ∧
        ¬ LitFalseUnder A wc'.w₂
    | .unit wc' u => wc' = wc ∧ IsUnitUnder A wc.clause u
    | .conflict wc' => wc' = wc ∧ IsConflictUnder A wc.clause := by
  unfold inspectWatch
  by_cases h1 : wc.w₁ = f
  · simp only [h1, ↓reduceIte]
    exact inspectWatchWithOther_spec wc A wc.w₂ wc.w₂_mem
  · simp only [h1, ↓reduceIte]
    exact inspectWatchWithOther_spec wc A wc.w₁ wc.w₁_mem

/-- Helper creating a `WatchedClause` from a clause `C` and a duplicate-free list `L` of its
literals when `L` has at least two elements. -/
private def mkWatchOfList {n : ℕ} (C : Finset (Literal (Fin n))) :
    (L : List (Literal (Fin n))) → (∀ l ∈ L, l ∈ C) → L.Nodup → Option (WatchedClause n)
  | w₁ :: w₂ :: _, hsub, hnd =>
    some ⟨C, w₁, w₂, hsub w₁ List.mem_cons_self,
      hsub w₂ (List.mem_cons_of_mem _ List.mem_cons_self),
      fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self)⟩
  | _, _, _ => none

private theorem clause_eq_of_mkWatchOfList_eq_some {n : ℕ} (C : Finset (Literal (Fin n)))
    (L : List (Literal (Fin n))) (hsub : ∀ l ∈ L, l ∈ C) (hnd : L.Nodup) {wc : WatchedClause n}
    (h : mkWatchOfList C L hsub hnd = some wc) : wc.clause = C := by
  cases L with
  | nil => simp [mkWatchOfList] at h
  | cons w₁ rest =>
    cases rest with
    | nil => simp [mkWatchOfList] at h
    | cons w₂ rest' =>
      simp only [mkWatchOfList, Option.some.injEq] at h
      rw [← h]

private theorem exists_mkWatchOfList_of_length_ge_two {n : ℕ} (C : Finset (Literal (Fin n)))
    (L : List (Literal (Fin n))) (hsub : ∀ l ∈ L, l ∈ C) (hnd : L.Nodup) (hlen : 2 ≤ L.length) :
    ∃ wc, mkWatchOfList C L hsub hnd = some wc := by
  cases L with
  | nil => simp at hlen
  | cons w₁ rest =>
    cases rest with
    | nil => simp at hlen
    | cons w₂ rest' => exact ⟨_, rfl⟩

/-- Initialize a `WatchedClause` for `C` whenever `C` has at least two literals. -/
def initWatch? {n : ℕ} (C : Finset (Literal (Fin n))) : Option (WatchedClause n) :=
  mkWatchOfList C (clauseLits C) (fun _ h => mem_clauseLits.mp h) (nodup_clauseLits C)

/-- Initialize watched clauses from a list of clauses `cs`, recording two distinct watched literals
for every clause of cardinality at least 2. -/
def initWatches {n : ℕ} (cs : List (Finset (Literal (Fin n)))) : List (WatchedClause n) :=
  cs.filterMap initWatch?

/-- If `initWatch? C = some wc`, then `wc.clause = C`. -/
theorem clause_eq_of_initWatch?_eq_some {n : ℕ} {C : Finset (Literal (Fin n))}
    {wc : WatchedClause n} (h : initWatch? C = some wc) : wc.clause = C :=
  clause_eq_of_mkWatchOfList_eq_some C (clauseLits C) _ _ h

/-- Every clause in `initWatches cs` belongs to `cs`. -/
theorem mem_of_mem_initWatches {n : ℕ} {cs : List (Finset (Literal (Fin n)))}
    {wc : WatchedClause n} (h : wc ∈ initWatches cs) : wc.clause ∈ cs := by
  unfold initWatches at h
  rw [List.mem_filterMap] at h
  obtain ⟨C, hC, hsome⟩ := h
  rw [clause_eq_of_initWatch?_eq_some hsome]
  exact hC

/-- Every clause in `cs` of cardinality at least 2 appears in `initWatches cs`. -/
theorem exists_mem_initWatches_of_card_ge_two {n : ℕ} {cs : List (Finset (Literal (Fin n)))}
    {C : Finset (Literal (Fin n))} (hC : C ∈ cs) (hcard : 2 ≤ C.card) :
    ∃ wc ∈ initWatches cs, wc.clause = C := by
  have hlen : 2 ≤ (clauseLits C).length := by
    rw [length_clauseLits]
    exact hcard
  obtain ⟨wc, hwc⟩ := exists_mkWatchOfList_of_length_ge_two C (clauseLits C)
    (fun _ h => mem_clauseLits.mp h) (nodup_clauseLits C) hlen
  exact ⟨wc, List.mem_filterMap.mpr ⟨C, hC, hwc⟩, clause_eq_of_initWatch?_eq_some hwc⟩

end TwoWatchedLiterals

/-! ### Propagation Trail and Resolution-Based Explanation Builder -/

section TrailAndExplanation

/-- An entry on the prefix-propagation trail: either a prefix decision on variable `i` (assigning
`counterAssign n count i`), or a unit-propagated literal `u` with its reason clause `reason`. -/
inductive TrailEntry (n : ℕ) where
  /-- Prefix decision assigning variable `i` to $\alpha(b)(x_i)$. -/
  | decision (i : Fin n) : TrailEntry n
  /-- Unit propagation assigning literal `u` to true with reason clause `reason`. -/
  | propagated (u : Literal (Fin n)) (reason : Finset (Literal (Fin n))) : TrailEntry n

/-- The literal assigned to true by a trail entry under counter `count`. -/
@[expose] def TrailEntry.lit (n count : ℕ) : TrailEntry n → Literal (Fin n)
  | .decision i => (i, counterAssign n count i)
  | .propagated u _ => u

/-- Value of `TrailEntry.lit` on a decision entry. -/
@[simp] theorem TrailEntry.lit_decision (n count : ℕ) (i : Fin n) :
    (TrailEntry.decision i).lit n count = (i, counterAssign n count i) :=
  rfl

/-- Value of `TrailEntry.lit` on a propagated entry. -/
@[simp] theorem TrailEntry.lit_propagated (n count : ℕ) (u : Literal (Fin n))
    (reason : Finset (Literal (Fin n))) :
    (TrailEntry.propagated u reason).lit n count = u :=
  rfl

/-- Partial assignment induced by a newest-first propagation trail. -/
@[expose] def trailAssign (n count : ℕ) : List (TrailEntry n) → PartialAssignment (Fin n)
  | [] => PartialAssignment.empty
  | e :: back => fun v =>
      if v = (e.lit n count).1 then some (e.lit n count).2 else trailAssign n count back v

/-- Empty trail induces the empty partial assignment. -/
@[simp] theorem trailAssign_nil (n count : ℕ) :
    trailAssign n count ([] : List (TrailEntry n)) = PartialAssignment.empty := rfl

/-- Evaluation of `trailAssign` on a cons trail. -/
theorem trailAssign_cons (n count : ℕ) (e : TrailEntry n) (back : List (TrailEntry n))
    (v : Fin n) :
    trailAssign n count (e :: back) v =
      if v = (e.lit n count).1 then some (e.lit n count).2 else trailAssign n count back v :=
  rfl

/-- The head entry's literal is always true on `e :: back`. -/
theorem litTrueUnder_trailAssign_head (n count : ℕ) (e : TrailEntry n)
    (back : List (TrailEntry n)) :
    LitTrueUnder (trailAssign n count (e :: back)) (e.lit n count) := by
  simp [litTrueUnder_iff, trailAssign_cons]

/-- Characterization of `LitFalseUnder` on a cons trail `e :: back`. -/
theorem litFalseUnder_trailAssign_cons_iff {n count : ℕ} {e : TrailEntry n}
    {back : List (TrailEntry n)} {l : Literal (Fin n)} :
    LitFalseUnder (trailAssign n count (e :: back)) l ↔
      (l.1 = (e.lit n count).1 ∧ l = (e.lit n count).negate) ∨
        (l.1 ≠ (e.lit n count).1 ∧ LitFalseUnder (trailAssign n count back) l) := by
  rw [litFalseUnder_iff, trailAssign_cons, litFalseUnder_iff]
  by_cases hv : l.1 = (e.lit n count).1
  · simp only [hv, ↓reduceIte, ne_eq, not_true_eq_false, false_and, or_false, true_and]
    constructor
    · intro hb
      exact eq_negate_of_eq_some_not hv hb
    · intro hneg
      rw [hneg]
      rcases e.lit n count with ⟨v, b⟩
      simp [Std.Sat.Literal.negate]
  · simp only [hv, ↓reduceIte, ne_eq, not_false_eq_true, true_and, false_and, false_or]

/-- Variables appearing on the trail. -/
@[expose] def trailVars (n count : ℕ) (trail : List (TrailEntry n)) : List (Fin n) :=
  trail.map fun e => (e.lit n count).1

/-- A variable is unassigned under `trailAssign` iff it does not appear in `trailVars`. -/
theorem trailAssign_eq_none_iff {n count : ℕ} {trail : List (TrailEntry n)} {v : Fin n} :
    trailAssign n count trail v = none ↔ v ∉ trailVars n count trail := by
  induction trail with
  | nil => simp [trailAssign, trailVars, PartialAssignment.empty]
  | cons e back ih =>
    rw [trailAssign_cons, trailVars, List.map_cons, List.mem_cons, not_or]
    split_ifs with hv
    · simp [hv]
    · rw [ih]
      simp [trailVars, hv]

/-- Resolution of clause `C` (containing `u.negate`) with `reason` (containing `u`) on variable
`u.1`, keeping the argument order of `resolutionStep` aligned with `u.2`. -/
@[expose] def resolveOnLit {n : ℕ} (C reason : Finset (Literal (Fin n))) (u : Literal (Fin n)) :
    Finset (Literal (Fin n)) :=
  if u.2 then resolutionStep reason C u.1 else resolutionStep C reason u.1

/-- Membership in `resolveOnLit C reason u`. -/
theorem mem_resolveOnLit {n : ℕ} {C reason : Finset (Literal (Fin n))} {u l : Literal (Fin n)} :
    l ∈ resolveOnLit C reason u ↔ (l ∈ C ∧ l ≠ u.negate) ∨ (l ∈ reason ∧ l ≠ u) := by
  rcases u with ⟨v, b⟩
  cases b <;> simp [resolveOnLit, mem_resolutionStep, Std.Sat.Literal.negate, or_comm]

/-- Soundness of `resolveOnLit` with respect to resolution derivability. -/
theorem derives_resolveOnLit {n : ℕ} {S : ClauseSet (Fin n)} {C reason : Finset (Literal (Fin n))}
    {u : Literal (Fin n)} (hC : Derives S C) (hr : Derives S reason)
    (hu : u ∈ reason) (hneg : u.negate ∈ C) :
    Derives S (resolveOnLit C reason u) := by
  rcases u with ⟨v, b⟩
  cases b
  · exact Derives.resolve v hC hr hneg hu
  · exact Derives.resolve v hr hC hu hneg

/-- Resolution-based explanation builder (Section 4.1, `main.tex`, L296–298 & L423–428):
walks backward along the propagation trail, resolving away each propagated literal's negation
against its reason clause until only prefix-decision literals (and any target unit literal not on
the trail) remain. -/
def explainClause {n : ℕ} :
    List (TrailEntry n) → Finset (Literal (Fin n)) → Finset (Literal (Fin n))
  | [], C => C
  | .decision _ :: back, C => explainClause back C
  | .propagated u reason :: back, C =>
    if u.negate ∈ C then
      explainClause back (resolveOnLit C reason u)
    else
      explainClause back C

/-- Well-formedness invariant of a prefix-propagation trail at counter `count` and prefix level `k`:
every entry assigns a previously unassigned variable consistently with `counterAssign n count`,
every decision has variable index `< k`, and every propagated entry is justified by a unit reason
clause derivable from `S`. -/
inductive TrailInv {n : ℕ} (S : ClauseSet (Fin n)) (count k : ℕ) : List (TrailEntry n) → Prop
  /-- The empty trail is well-formed. -/
  | nil : TrailInv S count k []
  /-- Pushing a prefix decision `i` (`i < k`) on an unassigned variable preserves `TrailInv`. -/
  | decision {i : Fin n} {back : List (TrailEntry n)} (hlt : i.val < k)
      (hunass : trailAssign n count back i = none) (hback : TrailInv S count k back) :
      TrailInv S count k (.decision i :: back)
  /-- Pushing an irrelevant propagated literal `u` (agreeing with `counterAssign n count`) with a
  derivable unit reason clause preserves `TrailInv`. -/
  | propagated {u : Literal (Fin n)} {reason : Finset (Literal (Fin n))}
      {back : List (TrailEntry n)} (hagree : u.2 = counterAssign n count u.1)
      (hder : Derives S reason) (hunit : IsUnitUnder (trailAssign n count back) reason u)
      (hback : TrailInv S count k back) :
      TrailInv S count k (.propagated u reason :: back)

/-- Monotonicity of `TrailInv` in the prefix bound `k`. -/
theorem TrailInv.mono_level {n : ℕ} {S : ClauseSet (Fin n)} {count k k' : ℕ}
    {trail : List (TrailEntry n)} (hle : k ≤ k') (h : TrailInv S count k trail) :
    TrailInv S count k' trail := by
  induction h with
  | nil => exact .nil
  | decision hlt hunass _ ih => exact .decision (lt_of_lt_of_le hlt hle) hunass ih
  | propagated hagree hder hunit _ ih => exact .propagated hagree hder hunit ih

/-- Every variable assigned by a well-formed trail receives its `counterAssign n count` value. -/
theorem TrailInv.assign_eq_counterAssign {n : ℕ} {S : ClauseSet (Fin n)} {count k : ℕ}
    {trail : List (TrailEntry n)} (h : TrailInv S count k trail) {v : Fin n} {b : Bool}
    (hv : trailAssign n count trail v = some b) : b = counterAssign n count v := by
  induction h with
  | nil => simp [trailAssign, PartialAssignment.empty] at hv
  | @decision i back _ _ _ ih =>
    rw [trailAssign_cons, TrailEntry.lit] at hv
    split_ifs at hv with hvi
    · subst hvi
      exact (Option.some.inj hv).symm
    · exact ih hv
  | @propagated u reason back hagree _ _ _ ih =>
    rw [trailAssign_cons, TrailEntry.lit] at hv
    split_ifs at hv with hvu
    · subst hvu
      exact (Option.some.inj hv).symm.trans hagree
    · exact ih hv

/-- Every variable appearing on a well-formed trail is unique. -/
theorem TrailInv.nodup_vars {n : ℕ} {S : ClauseSet (Fin n)} {count k : ℕ}
    {trail : List (TrailEntry n)} (h : TrailInv S count k trail) :
    (trailVars n count trail).Nodup := by
  induction h with
  | nil => simp [trailVars]
  | @decision i back _ hunass _ ih =>
    rw [trailVars, List.map_cons, List.nodup_cons]
    exact ⟨trailAssign_eq_none_iff.mp hunass, ih⟩
  | @propagated u reason back _ _ hunit _ ih =>
    rw [trailVars, List.map_cons, List.nodup_cons]
    exact ⟨trailAssign_eq_none_iff.mp hunit.unassigned, ih⟩

/-- A well-formed trail over `Fin n` has length at most `n`. -/
theorem TrailInv.length_le {n : ℕ} {S : ClauseSet (Fin n)} {count k : ℕ}
    {trail : List (TrailEntry n)} (h : TrailInv S count k trail) : trail.length ≤ n := by
  have hnd := h.nodup_vars
  have hlen : (trailVars n count trail).length = trail.length := List.length_map _
  rw [← hlen]
  calc
    (trailVars n count trail).length = (trailVars n count trail).toFinset.card :=
      (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := Finset.card_fin n

/-- Extending a trail with an unassigned variable preserves truth of already-true literals. -/
theorem litTrueUnder_cons_of_unassigned {n count : ℕ} {e : TrailEntry n}
    {back : List (TrailEntry n)} (hunass : trailAssign n count back (e.lit n count).1 = none)
    {l : Literal (Fin n)} (ht : LitTrueUnder (trailAssign n count back) l) :
    LitTrueUnder (trailAssign n count (e :: back)) l := by
  rw [litTrueUnder_iff, trailAssign_cons]
  split_ifs with hv
  · rw [litTrueUnder_iff, hv, hunass] at ht
    exact nomatch ht
  · exact litTrueUnder_iff.mp ht

/-- Core invariant of `explainClause`: given a clause `C` derivable from `S` whose literals are
either the optional unassigned target literal `optTarget`, prefix-decision literals below `k`, or
literals falsified by `trail`, `explainClause trail C` is derivable from `S`, retains `optTarget`
if present, and has all remaining literals in `flc n count` with index `< k`. -/
theorem explainClause_spec {n : ℕ} {S : ClauseSet (Fin n)} {count k : ℕ}
    {trail : List (TrailEntry n)} (htrail : TrailInv S count k trail)
    (optTarget : Option (Literal (Fin n)))
    (ht_unass : ∀ t, optTarget = some t → LitUnassignedUnder (trailAssign n count trail) t)
    {C : Finset (Literal (Fin n))} (hder : Derives S C)
    (ht_mem : ∀ t, optTarget = some t → t ∈ C)
    (hlits : ∀ l ∈ C, optTarget = some l ∨ (l.1.val < k ∧ l ∈ flc n count) ∨
      LitFalseUnder (trailAssign n count trail) l) :
    Derives S (explainClause trail C) ∧
      (∀ t, optTarget = some t → t ∈ explainClause trail C) ∧
      (∀ l ∈ explainClause trail C, optTarget = some l ∨ (l.1.val < k ∧ l ∈ flc n count)) := by
  induction htrail generalizing C with
  | nil =>
    refine ⟨hder, ht_mem, ?_⟩
    intro l hl
    rcases hlits l hl with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd h3 (not_litFalseUnder_empty l)
  | @decision i back hlt hunass hback ih =>
    have ht_unass_back : ∀ t, optTarget = some t →
        LitUnassignedUnder (trailAssign n count back) t := by
      intro t ht
      have hu := litUnassignedUnder_iff.mp (ht_unass t ht)
      rw [trailAssign_cons, TrailEntry.lit_decision] at hu
      by_cases hti : t.1 = i
      · simp [hti] at hu
      · rw [litUnassignedUnder_iff]
        simpa [hti] using hu
    apply ih ht_unass_back hder ht_mem
    intro l hl
    rcases hlits l hl with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · rw [litFalseUnder_trailAssign_cons_iff, TrailEntry.lit_decision] at h3
      rcases h3 with ⟨hli, hneg⟩ | ⟨_, hf_back⟩
      · refine Or.inr (Or.inl ⟨hli ▸ hlt, ?_⟩)
        rw [hneg, mem_flc_iff, counterAssign_eq_not_counterBit]
        simp [Std.Sat.Literal.negate]
      · exact Or.inr (Or.inr hf_back)
  | @propagated u reason back hagree hder_r hunit hback ih =>
    have ht_unass_back : ∀ t, optTarget = some t →
        LitUnassignedUnder (trailAssign n count back) t := by
      intro t ht
      have hu := litUnassignedUnder_iff.mp (ht_unass t ht)
      rw [trailAssign_cons, TrailEntry.lit_propagated] at hu
      by_cases htu : t.1 = u.1
      · simp [htu] at hu
      · rw [litUnassignedUnder_iff]
        simpa [htu] using hu
    have ht_ne_neg : ∀ t, optTarget = some t → t ≠ u.negate := by
      intro t ht heq
      have hu := litUnassignedUnder_iff.mp (ht_unass t ht)
      rw [trailAssign_cons, TrailEntry.lit_propagated] at hu
      have htv : t.1 = u.1 := by
        rw [heq]
        rcases u with ⟨v, b⟩
        rfl
      simp [htv] at hu
    unfold explainClause
    split_ifs with hneg
    · refine ih ht_unass_back (derives_resolveOnLit hder hder_r hunit.mem hneg) ?_ ?_
      · intro t ht
        exact mem_resolveOnLit.mpr (Or.inl ⟨ht_mem t ht, ht_ne_neg t ht⟩)
      · intro l hl
        rcases mem_resolveOnLit.mp hl with ⟨hlC, hlne⟩ | ⟨hlr, hlne⟩
        · rcases hlits l hlC with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · rw [litFalseUnder_trailAssign_cons_iff, TrailEntry.lit_propagated] at h3
            rcases h3 with ⟨_, hl_eq⟩ | ⟨_, hf_back⟩
            · exact absurd hl_eq hlne
            · exact Or.inr (Or.inr hf_back)
        · exact Or.inr (Or.inr (hunit.rest_false l (Finset.mem_erase.mpr ⟨hlne, hlr⟩)))
    · refine ih ht_unass_back hder ht_mem ?_
      intro l hlC
      rcases hlits l hlC with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · rw [litFalseUnder_trailAssign_cons_iff, TrailEntry.lit_propagated] at h3
        rcases h3 with ⟨_, hl_eq⟩ | ⟨_, hf_back⟩
        · exact absurd (hl_eq ▸ hlC) hneg
        · exact Or.inr (Or.inr hf_back)

/-- Unit-explanation corollary: explaining a clause `C` that is unit under `trail` with unit
literal `u` (at level `u.1 ≥ k`) produces a derivable clause that is unit under
`prefixAssign n count u.1.val` with unit literal `u`, and hence prefix-valid at level `u.1`. -/
theorem explainClause_unit_spec {n : ℕ} {S : ClauseSet (Fin n)} {count k : ℕ}
    {trail : List (TrailEntry n)} (htrail : TrailInv S count k trail)
    {C : Finset (Literal (Fin n))} {u : Literal (Fin n)}
    (hder : Derives S C) (hunit : IsUnitUnder (trailAssign n count trail) C u)
    (hk : k ≤ u.1.val) :
    Derives S (explainClause trail C) ∧
      IsUnitUnder (prefixAssign n count u.1.val) (explainClause trail C) u ∧
      IsPrefixValid S count u.1 (explainClause trail C) u := by
  have hspec := explainClause_spec htrail (some u)
    (fun t ht => Option.some.inj ht ▸ hunit.unassigned) hder
    (fun t ht => Option.some.inj ht ▸ hunit.mem)
    (fun l hl => by
      by_cases hlu : l = u
      · exact Or.inl (congrArg some hlu.symm)
      · exact Or.inr (Or.inr (hunit.rest_false l (Finset.mem_erase.mpr ⟨hlu, hl⟩))))
  have hunit_pre : IsUnitUnder (prefixAssign n count u.1.val) (explainClause trail C) u := by
    refine ⟨hspec.2.1 u rfl, litUnassignedUnder_prefixAssign_iff.mpr le_rfl, ?_⟩
    intro l hl
    have ⟨hlne, hlD⟩ := Finset.mem_erase.mp hl
    rcases hspec.2.2 l hlD with heq | ⟨hlt, hflc⟩
    · exact absurd (Option.some.inj heq).symm hlne
    · exact litFalseUnder_prefixAssign_iff.mpr ⟨lt_of_lt_of_le hlt hk, hflc⟩
  exact ⟨hspec.1, hunit_pre, isPrefixValid_of_derives_isUnitUnder hspec.1 hunit_pre rfl⟩

/-- Conflict-explanation corollary: explaining a conflicting clause `C` under `trail` yields a
derivable clause `D ⊆ flc n count`. -/
theorem explainClause_conflict_spec {n : ℕ} {S : ClauseSet (Fin n)} {count k : ℕ}
    {trail : List (TrailEntry n)} (htrail : TrailInv S count k trail)
    {C : Finset (Literal (Fin n))} (hder : Derives S C)
    (hconf : IsConflictUnder (trailAssign n count trail) C) :
    Derives S (explainClause trail C) ∧ explainClause trail C ⊆ flc n count := by
  have hspec := explainClause_spec htrail none (fun _ h => nomatch h) hder
    (fun _ h => nomatch h)
    (fun l hl => Or.inr (Or.inr (isConflictUnder_iff.mp hconf l hl)))
  refine ⟨hspec.1, ?_⟩
  intro l hl
  rcases hspec.2.2 l hl with hnone | ⟨_, hflc⟩
  · exact nomatch hnone
  · exact hflc

/-- Early-conflict corollary: when the head of `trail` is `.propagated u reason` with `k ≤ u.1.val`
and a conflicting clause `C` contains `u.negate`, explaining `reason` and `C` along `back` produces
two opposite prefix-valid causes at level `u.1`. -/
theorem explainClause_earlyConflict_spec {n : ℕ} {S : ClauseSet (Fin n)} {count k : ℕ}
    {u : Literal (Fin n)} {reason : Finset (Literal (Fin n))} {back : List (TrailEntry n)}
    (htrail : TrailInv S count k (.propagated u reason :: back))
    {C : Finset (Literal (Fin n))} (hderC : Derives S C)
    (hconf : IsConflictUnder (trailAssign n count (.propagated u reason :: back)) C)
    (hneg : u.negate ∈ C) (hk : k ≤ u.1.val) :
    IsPrefixValid S count u.1 (explainClause back reason) u ∧
      IsPrefixValid S count u.1 (explainClause back C) u.negate := by
  cases htrail with
  | propagated _ hder_r hunit_r hback =>
    have h1 := (explainClause_unit_spec hback hder_r hunit_r hk).2.2
    have hunitC : IsUnitUnder (trailAssign n count back) C u.negate := by
      refine ⟨hneg, ?_, ?_⟩
      · rcases u with ⟨v, b⟩
        exact hunit_r.unassigned
      · intro l hl
        have ⟨hlne, hlC⟩ := Finset.mem_erase.mp hl
        have hf := isConflictUnder_iff.mp hconf l hlC
        rw [litFalseUnder_trailAssign_cons_iff, TrailEntry.lit_propagated] at hf
        rcases hf with ⟨_, hl_eq⟩ | ⟨_, hf_back⟩
        · exact absurd hl_eq hlne
        · exact hf_back
    have hneg_var : u.negate.1 = u.1 := by
      rcases u with ⟨v, b⟩
      rfl
    have h2 := (explainClause_unit_spec hback hderC hunitC (hneg_var ▸ hk)).2.2
    exact ⟨h1, hneg_var ▸ h2⟩

end TrailAndExplanation

end Papers.arxiv_2608_24255
