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

public import Papers.arxiv_2608_24255.WatchedClause
import Mathlib.Data.Finset.Card

/-!
# Concrete Watched-Literal Prefix Propagator and Intended-Domain Witnesses

This module builds the executable two-watched-literal prefix propagator `wlPropagateList` /
`wlPropagate` on top of `Papers.arxiv_2608_24255.WatchedClause`, proves that it satisfies
`ValidPrefixPropagator`, instantiates Theorem 2 (`thm:wl-sound-complete`) to obtain the concrete
sound and complete SAT solver `csflocWLSolveList` / `csflocWLSolve`, and proves non-degenerate
intended-domain witnesses exercising Theorem 1, Corollary 2, Algorithm 1, and Algorithm 2.

## Main definitions

* `PropState`, `ScanResult`, `makeConflictEvent`, `scanWatchesAux`, `propagateQueue`,
  `processInitialUnits`, `prefixLoop`: executable watched-literal prefix propagation engine.
* `wlPropagateList`, `wlPropagate`: concrete watched-literal prefix propagator.
* `csflocWLSolveList`, `csflocWLSolve`: concrete instantiated CSFLOC-WL SAT solver.

## Main results

* `validPrefixPropagator_wlPropagateList`, `validPrefixPropagator_wlPropagate`: soundness and
  completeness of the concrete watched-literal prefix propagator.
* `csflocWLSolveList_sound_and_complete`, `csflocWLSolve_sound_and_complete`,
  `csflocWLSolve_cnf_satisfiable_iff`: concrete soundness and completeness of CSFLOC-WL.
* `early_conflict_witness`, `sat_solver_witness`, `unsat_solver_witness`: non-degenerate
  intended-domain witnesses.
-/

public section

namespace Papers.arxiv_2608_24255

open Cslib.Logic.PL
open Cslib.BitString

/-! ### Concrete Watched-Literal Prefix Propagator -/

section ConcretePropagator

/-- State of watched-literal prefix propagation at a fixed counter value `count`. -/
structure PropState (n : ℕ) where
  /-- Current propagation trail (newest first). -/
  trail : List (TrailEntry n)
  /-- Current two-watched-literal clause list. -/
  watches : List (WatchedClause n)
  /-- Queue of assigned literals whose negations await watch-list inspection. -/
  queue : List (Literal (Fin n))

/-- Result of scanning `watches` for a single falsified literal `f`. -/
inductive ScanResult (n : ℕ) where
  /-- Scan finished cleanly with updated state `st`. -/
  | ok (st : PropState n) : ScanResult n
  /-- Scan terminated early with a CSFLOC-WL propagation event (a), (b), or (c). -/
  | event (ev : PropagationEvent n) : ScanResult n

/-- Build either an early-conflict event (c) or a conflict event (b) from a conflicting clause `C`
on `trail` at prefix level `k`. -/
def makeConflictEvent {n : ℕ} (k : ℕ) (trail : List (TrailEntry n))
    (C : Finset (Literal (Fin n))) : PropagationEvent n :=
  match trail with
  | .propagated u reason :: back =>
    if u.negate ∈ C ∧ k ≤ u.1.val then
      let E₁ := explainClause back reason
      let E₂ := explainClause back C
      if u.2 then .earlyConflict u.1 E₁ E₂ else .earlyConflict u.1 E₂ E₁
    else
      .conflict (explainClause trail C)
  | _ => .conflict (explainClause trail C)

/-- Scan a list of watched clauses `ws` for the falsified literal `f`, accumulating updated
watched clauses into `acc` while updating `trail` and `queue` when irrelevant units are derived. -/
def scanWatchesAux {n : ℕ} (count k : ℕ) (f : Literal (Fin n))
    (trail : List (TrailEntry n)) (queue : List (Literal (Fin n)))
    (acc : List (WatchedClause n)) : List (WatchedClause n) → ScanResult n
  | [] => .ok ⟨trail, acc.reverse, queue⟩
  | wc :: rest =>
    if wc.w₁ = f ∨ wc.w₂ = f then
      match inspectWatch wc (trailAssign n count trail) f with
      | .satisfied wc' =>
        scanWatchesAux count k f trail queue (wc' :: acc) rest
      | .moved wc' =>
        scanWatchesAux count k f trail queue (wc' :: acc) rest
      | .unit wc' u =>
        if u ∈ flc n count then
          .event (.relevantUnit u (explainClause trail wc'.clause))
        else
          scanWatchesAux count k f (.propagated u wc'.clause :: trail) (queue ++ [u])
            (wc' :: acc) rest
      | .conflict wc' =>
        .event (makeConflictEvent k trail wc'.clause)
    else
      scanWatchesAux count k f trail queue (wc :: acc) rest

/-- Run watched-literal unit propagation until `queue` is empty or an event (a)–(c) occurs,
bounded by explicit `fuel`. -/
def propagateQueue {n : ℕ} (count k : ℕ) : ℕ → PropState n → ScanResult n
  | 0, st => .ok st
  | fuel + 1, st =>
    match st.queue with
    | [] => .ok st
    | p :: qrest =>
      match scanWatchesAux count k p.negate st.trail qrest [] st.watches with
      | .event ev => .event ev
      | .ok st' => propagateQueue count k fuel st'

/-- Process initial 1-literal clauses `{u} ∈ cs` before prefix decisions begin. -/
def processInitialUnits {n : ℕ} (count : ℕ) (watches : List (WatchedClause n))
    (trail : List (TrailEntry n)) (queue : List (Literal (Fin n))) :
    List (Finset (Literal (Fin n))) → ScanResult n
  | [] => .ok ⟨trail, watches, queue⟩
  | C :: rest =>
    match clauseLits C with
    | [u] =>
      if u ∈ flc n count then
        .event (.relevantUnit u C)
      else
        match trailAssign n count trail u.1 with
        | none =>
          processInitialUnits count watches (.propagated u C :: trail) (queue ++ [u]) rest
        | some _ =>
          processInitialUnits count watches trail queue rest
    | _ => processInitialUnits count watches trail queue rest

/-- Main prefix loop stepping `k` from `0` to `n`: at each level `k`, if variable `k` is not yet
assigned, assign it as a prefix decision to `counterAssign n count ⟨k, _⟩` and propagate via
watched literals. -/
def prefixLoop {n : ℕ} (count k : ℕ) (st : PropState n) : PropagationEvent n :=
  if hlt : k < n then
    let i : Fin n := ⟨k, hlt⟩
    let stNext : ScanResult n :=
      match trailAssign n count st.trail i with
      | none =>
        let lit : Literal (Fin n) := (i, counterAssign n count i)
        propagateQueue count (k + 1) (2 * n + 1)
          ⟨.decision i :: st.trail, st.watches, [lit]⟩
      | some _ => .ok st
    match stNext with
    | .event ev => ev
    | .ok st' => prefixLoop count (k + 1) st'
  else
    .finished
termination_by n - k

/-- Concrete, executable watched-literal prefix propagator for a clause list `cs` at counter
value `count`. -/
def wlPropagateList {n : ℕ} (cs : List (Finset (Literal (Fin n)))) (count : ℕ) :
    PropagationEvent n :=
  if ∅ ∈ cs then
    .conflict ∅
  else
    let watches := initWatches cs
    match processInitialUnits count watches [] [] cs with
    | .event ev => ev
    | .ok st₀ =>
      match propagateQueue count 0 (2 * n + 1) st₀ with
      | .event ev => ev
      | .ok st₁ => prefixLoop count 0 st₁

/-- Concrete watched-literal prefix propagator for a `ClauseSet (Fin n)`. -/
noncomputable def wlPropagate {n : ℕ} (S : ClauseSet (Fin n)) (count : ℕ) :
    PropagationEvent n :=
  wlPropagateList S.toList count

/-- Concrete, executable CSFLOC-WL SAT solver on a clause list `cs`. -/
def csflocWLSolveList {n : ℕ} (cs : List (Finset (Literal (Fin n)))) : Option (Fin n → Bool) :=
  csflocWL (wlPropagateList cs)

/-- Concrete CSFLOC-WL SAT solver on a `ClauseSet (Fin n)`. -/
noncomputable def csflocWLSolve {n : ℕ} (S : ClauseSet (Fin n)) : Option (Fin n → Bool) :=
  csflocWL (wlPropagate S)

/-! ### Invariants and Correctness Proof for `wlPropagateList` -/

/-- Processed-watch invariant for a single watched clause relative to `(trail, queue)`. -/
private def ClauseWatchInv {n : ℕ} (count : ℕ) (trail : List (TrailEntry n))
    (queue : List (Literal (Fin n))) (wc : WatchedClause n) : Prop :=
  (LitFalseUnder (trailAssign n count trail) wc.w₁ → wc.w₁.negate ∉ queue →
    ∃ l ∈ wc.clause, LitTrueUnder (trailAssign n count trail) l) ∧
  (LitFalseUnder (trailAssign n count trail) wc.w₂ → wc.w₂.negate ∉ queue →
    ∃ l ∈ wc.clause, LitTrueUnder (trailAssign n count trail) l)

/-- Soundness predicate for a single returned event (a), (b), or (c) at counter `count`. -/
private def EventSound {n : ℕ} (S : ClauseSet (Fin n)) (count : ℕ) :
    PropagationEvent n → Prop
  | .relevantUnit u D =>
      IsRelevantLit (flc n count) u ∧ Derives S D ∧
        ∃ i : Fin n, u.1 = i ∧ IsUnitUnder (prefixAssign n count i.val) D u
  | .conflict D => Derives S D ∧ D ⊆ flc n count
  | .earlyConflict i P N => OppositePrefixValid S count i P N
  | .finished => False

/-- Invariant for `PropState` at prefix level `k`. -/
private structure StateInv {n : ℕ} (S : ClauseSet (Fin n)) (count k : ℕ)
    (st : PropState n) : Prop where
  trail_inv : TrailInv S count k st.trail
  prefix_assigned : ∀ j : Fin n, j.val < k → trailAssign n count st.trail j ≠ none
  clauses_mem : ∀ wc ∈ st.watches, wc.clause ∈ S
  clauses_cover : ∀ C ∈ S, 2 ≤ C.card → ∃ wc ∈ st.watches, wc.clause = C
  units_sat : ∀ C ∈ S, ∀ u, C = {u} → LitTrueUnder (trailAssign n count st.trail) u
  watch_inv : ∀ wc ∈ st.watches, ClauseWatchInv count st.trail st.queue wc

private theorem ge_of_unassigned {n count k : ℕ} {trail : List (TrailEntry n)}
    (hpref : ∀ j : Fin n, j.val < k → trailAssign n count trail j ≠ none)
    {v : Fin n} (hunass : trailAssign n count trail v = none) : k ≤ v.val := by
  by_contra hlt
  exact hpref v (Nat.lt_of_not_ge hlt) hunass

private theorem makeConflictEvent_sound {n : ℕ} {S : ClauseSet (Fin n)} {count k : ℕ}
    {trail : List (TrailEntry n)} (htrail : TrailInv S count k trail)
    {C : Finset (Literal (Fin n))} (hderC : Derives S C)
    (hconf : IsConflictUnder (trailAssign n count trail) C) :
    EventSound S count (makeConflictEvent k trail C) := by
  unfold makeConflictEvent
  cases trail with
  | nil =>
    exact explainClause_conflict_spec htrail hderC hconf
  | cons e back =>
    cases e with
    | decision i =>
      exact explainClause_conflict_spec htrail hderC hconf
    | propagated u reason =>
      dsimp only
      split_ifs with hcond hpol
      · obtain ⟨hP, hN⟩ := explainClause_earlyConflict_spec htrail hderC hconf hcond.1 hcond.2
        rcases u with ⟨v, b⟩
        simp only at hpol
        subst hpol
        exact ⟨hP, hN⟩
      · obtain ⟨hN, hP⟩ := explainClause_earlyConflict_spec htrail hderC hconf hcond.1 hcond.2
        rcases u with ⟨v, b⟩
        simp only [Bool.not_eq_true] at hpol
        subst hpol
        exact ⟨hP, hN⟩
      · exact explainClause_conflict_spec htrail hderC hconf

private theorem clauseWatchInv_push_entry {n count : ℕ} {e : TrailEntry n}
    {trail : List (TrailEntry n)} {queue : List (Literal (Fin n))} {wc : WatchedClause n}
    (hunass : trailAssign n count trail (e.lit n count).1 = none)
    (hinv : ClauseWatchInv count trail queue wc) :
    ClauseWatchInv count (e :: trail) (queue ++ [e.lit n count]) wc := by
  have step : ∀ w,
      (LitFalseUnder (trailAssign n count trail) w → w.negate ∉ queue →
        ∃ l ∈ wc.clause, LitTrueUnder (trailAssign n count trail) l) →
      LitFalseUnder (trailAssign n count (e :: trail)) w →
      w.negate ∉ queue ++ [e.lit n count] →
      ∃ l ∈ wc.clause, LitTrueUnder (trailAssign n count (e :: trail)) l := by
    intro w hw hf hnq
    simp only [List.mem_append, List.mem_singleton, not_or] at hnq
    rw [litFalseUnder_trailAssign_cons_iff] at hf
    rcases hf with ⟨_, hw_eq⟩ | ⟨_, hf_back⟩
    · exact absurd (by rw [hw_eq, negate_negate]) hnq.2
    · obtain ⟨l, hl, hlt⟩ := hw hf_back hnq.1
      exact ⟨l, hl, litTrueUnder_cons_of_unassigned hunass hlt⟩
  exact ⟨step wc.w₁ hinv.1, step wc.w₂ hinv.2⟩

private theorem scanWatchesAux_spec {n : ℕ} {S : ClauseSet (Fin n)} {count k : ℕ}
    (f : Literal (Fin n)) (trail : List (TrailEntry n)) (queue : List (Literal (Fin n)))
    (acc rest : List (WatchedClause n))
    (htrail : TrailInv S count k trail)
    (hpref : ∀ j : Fin n, j.val < k → trailAssign n count trail j ≠ none)
    (hacc_mem : ∀ wc ∈ acc, wc.clause ∈ S)
    (hrest_mem : ∀ wc ∈ rest, wc.clause ∈ S)
    (hacc_inv : ∀ wc ∈ acc, ClauseWatchInv count trail queue wc)
    (hrest_inv : ∀ wc ∈ rest, ClauseWatchInv count trail (f.negate :: queue) wc)
    (hunits : ∀ C ∈ S, ∀ u, C = {u} → LitTrueUnder (trailAssign n count trail) u) :
    match scanWatchesAux count k f trail queue acc rest with
    | .event ev => EventSound S count ev
    | .ok st' =>
        TrailInv S count k st'.trail ∧
        (∀ j : Fin n, j.val < k → trailAssign n count st'.trail j ≠ none) ∧
        (∀ wc ∈ st'.watches, wc.clause ∈ S) ∧
        (∀ C, (∃ wc ∈ acc ++ rest, wc.clause = C) → ∃ wc ∈ st'.watches, wc.clause = C) ∧
        (∀ wc ∈ st'.watches, ClauseWatchInv count st'.trail st'.queue wc) ∧
        (∀ C ∈ S, ∀ u, C = {u} → LitTrueUnder (trailAssign n count st'.trail) u) ∧
        ∃ m : ℕ, st'.trail.length = trail.length + m ∧ st'.queue.length = queue.length + m := by
  induction rest generalizing trail queue acc with
  | nil =>
    unfold scanWatchesAux
    refine ⟨htrail, hpref, ?_, ?_, ?_, hunits, 0, by simp, by simp⟩
    · intro wc hwc
      exact hacc_mem wc (List.mem_reverse.mp hwc)
    · intro C ⟨wc, hwc, hcl⟩
      rw [List.append_nil] at hwc
      exact ⟨wc, List.mem_reverse.mpr hwc, hcl⟩
    · intro wc hwc
      exact hacc_inv wc (List.mem_reverse.mp hwc)
  | cons wc rest ih =>
    unfold scanWatchesAux
    have hwc_mem : wc.clause ∈ S := hrest_mem wc List.mem_cons_self
    have hwc_inv : ClauseWatchInv count trail (f.negate :: queue) wc :=
      hrest_inv wc List.mem_cons_self
    have hrest_mem' : ∀ w ∈ rest, w.clause ∈ S := fun w hw =>
      hrest_mem w (List.mem_cons_of_mem _ hw)
    have hrest_inv' : ∀ w ∈ rest, ClauseWatchInv count trail (f.negate :: queue) w := fun w hw =>
      hrest_inv w (List.mem_cons_of_mem _ hw)
    have hcover_step : ∀ (wc' : WatchedClause n), wc'.clause = wc.clause →
        ∀ C, (∃ w ∈ acc ++ wc :: rest, w.clause = C) →
          ∃ w ∈ (wc' :: acc) ++ rest, w.clause = C := by
      intro wc' hcl C ⟨w, hw, hwC⟩
      rw [List.mem_append, List.mem_cons] at hw
      rcases hw with hwa | rfl | hwr
      · exact ⟨w, List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ hwa)), hwC⟩
      · exact ⟨wc', List.mem_append.mpr (Or.inl List.mem_cons_self), hcl.trans hwC⟩
      · exact ⟨w, List.mem_append.mpr (Or.inr hwr), hwC⟩
    split_ifs with hwatch
    · have hspec := inspectWatch_spec wc (trailAssign n count trail) f
      cases hins : inspectWatch wc (trailAssign n count trail) f with
      | satisfied wc' =>
        dsimp only
        rw [hins] at hspec
        obtain ⟨hwc_eq, l₀, hl₀, hl₀t⟩ := hspec
        subst wc'
        have hwc'_inv : ClauseWatchInv count trail queue wc :=
          ⟨fun _ _ => ⟨l₀, hl₀, hl₀t⟩, fun _ _ => ⟨l₀, hl₀, hl₀t⟩⟩
        have hrec := ih trail queue (wc :: acc) htrail hpref
          (fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hwc_mem) (hacc_mem w))
          hrest_mem'
          (fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hwc'_inv) (hacc_inv w))
          hrest_inv' hunits
        cases hres : scanWatchesAux count k f trail queue (wc :: acc) rest with
        | event ev => simpa [hres] using hrec
        | ok st' =>
          simp only [hres] at hrec ⊢
          exact ⟨hrec.1, hrec.2.1, hrec.2.2.1,
            fun C hC => hrec.2.2.2.1 C (hcover_step wc rfl C hC),
            hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2⟩
      | moved wc' =>
        dsimp only
        rw [hins] at hspec
        obtain ⟨hcl, hw₁_eq, hw₂_nf⟩ := hspec
        have hw₁_inv : LitFalseUnder (trailAssign n count trail) wc'.w₁ → wc'.w₁.negate ∉ queue →
            ∃ l ∈ wc'.clause, LitTrueUnder (trailAssign n count trail) l := by
          intro hf hnq
          rw [hcl]
          rw [hw₁_eq] at hf hnq
          split_ifs at hf hnq with h1
          · have hne : wc.w₂.negate ≠ f.negate := fun heq => by
              have : wc.w₂ = f := by
                have := congrArg Std.Sat.Literal.negate heq
                simpa using this
              exact wc.w₁_ne_w₂ (h1.trans this.symm)
            exact hwc_inv.2 hf (by simp [hne, hnq])
          · have hne : wc.w₁.negate ≠ f.negate := fun heq => by
              have : wc.w₁ = f := by
                have := congrArg Std.Sat.Literal.negate heq
                simpa using this
              exact h1 this
            exact hwc_inv.1 hf (by simp [hne, hnq])
        have hwc'_inv : ClauseWatchInv count trail queue wc' :=
          ⟨hw₁_inv, fun hf _ => absurd hf hw₂_nf⟩
        have hrec := ih trail queue (wc' :: acc) htrail hpref
          (fun w hw => by
            rcases List.mem_cons.mp hw with rfl | h
            · exact hcl ▸ hwc_mem
            · exact hacc_mem w h)
          hrest_mem'
          (fun w hw => by
            rcases List.mem_cons.mp hw with rfl | h
            · exact hwc'_inv
            · exact hacc_inv w h)
          hrest_inv' hunits
        cases hres : scanWatchesAux count k f trail queue (wc' :: acc) rest with
        | event ev => simpa [hres] using hrec
        | ok st' =>
          simp only [hres] at hrec ⊢
          exact ⟨hrec.1, hrec.2.1, hrec.2.2.1,
            fun C hC => hrec.2.2.2.1 C (hcover_step wc' hcl C hC),
            hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2⟩
      | unit wc' u =>
        dsimp only
        rw [hins] at hspec
        obtain ⟨hwc_eq, hunit⟩ := hspec
        subst wc'
        split_ifs with hrel
        · have hk_le : k ≤ u.1.val := ge_of_unassigned hpref hunit.unassigned
          have hexp := explainClause_unit_spec htrail (Derives.mem hwc_mem) hunit hk_le
          exact ⟨hrel, hexp.1, u.1, rfl, hexp.2.1⟩
        · have hagree : u.2 = counterAssign n count u.1 :=
            notMem_flc_iff_eq_counterAssign.mp hrel
          have htrail' : TrailInv S count k (.propagated u wc.clause :: trail) :=
            .propagated hagree (Derives.mem hwc_mem) hunit htrail
          have hpref' : ∀ j : Fin n, j.val < k →
              trailAssign n count (.propagated u wc.clause :: trail) j ≠ none := by
            intro j hj
            rw [trailAssign_cons, TrailEntry.lit_propagated]
            split_ifs
            · simp
            · exact hpref j hj
          have hu_true : LitTrueUnder (trailAssign n count (.propagated u wc.clause :: trail)) u :=
            litTrueUnder_trailAssign_head n count (.propagated u wc.clause) trail
          have hwc'_inv :
              ClauseWatchInv count (.propagated u wc.clause :: trail) (queue ++ [u]) wc :=
            ⟨fun _ _ => ⟨u, hunit.mem, hu_true⟩, fun _ _ => ⟨u, hunit.mem, hu_true⟩⟩
          have hacc_inv' : ∀ w ∈ wc :: acc,
              ClauseWatchInv count (.propagated u wc.clause :: trail) (queue ++ [u]) w := by
            intro w hw
            rcases List.mem_cons.mp hw with rfl | h
            · exact hwc'_inv
            · exact clauseWatchInv_push_entry (e := .propagated u wc.clause)
                hunit.unassigned (hacc_inv w h)
          have hrest_inv'' : ∀ w ∈ rest,
              ClauseWatchInv count (.propagated u wc.clause :: trail)
                (f.negate :: (queue ++ [u])) w := by
            intro w hw
            have hpush := clauseWatchInv_push_entry (e := .propagated u wc.clause)
              hunit.unassigned (hrest_inv' w hw)
            simpa [List.cons_append] using hpush
          have hunits' : ∀ C ∈ S, ∀ v, C = {v} →
              LitTrueUnder (trailAssign n count (.propagated u wc.clause :: trail)) v :=
            fun C hC v hv => litTrueUnder_cons_of_unassigned
              (e := .propagated u wc.clause) hunit.unassigned (hunits C hC v hv)
          have hrec := ih (.propagated u wc.clause :: trail) (queue ++ [u]) (wc :: acc) htrail'
            hpref'
            (fun w hw => by
              rcases List.mem_cons.mp hw with rfl | h
              · exact hwc_mem
              · exact hacc_mem w h)
            hrest_mem' hacc_inv' hrest_inv'' hunits'
          cases hres : scanWatchesAux count k f (.propagated u wc.clause :: trail)
              (queue ++ [u]) (wc :: acc) rest with
          | event ev => simpa [hres] using hrec
          | ok st' =>
            simp only [hres] at hrec ⊢
            obtain ⟨m, hm1, hm2⟩ := hrec.2.2.2.2.2.2
            refine ⟨hrec.1, hrec.2.1, hrec.2.2.1,
              fun C hC => hrec.2.2.2.1 C (hcover_step wc rfl C hC),
              hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, m + 1, ?_, ?_⟩
            · simp only [List.length_cons] at hm1
              omega
            · simp only [List.length_append, List.length_singleton] at hm2
              omega
      | conflict wc' =>
        dsimp only
        rw [hins] at hspec
        obtain ⟨hwc_eq, hconf⟩ := hspec
        subst hwc_eq
        exact makeConflictEvent_sound htrail (Derives.mem hwc_mem) hconf
    · push Not at hwatch
      have hwc_inv' : ClauseWatchInv count trail queue wc := by
        constructor
        · intro hf hnq
          have hne : wc.w₁.negate ≠ f.negate := fun heq => by
            have := congrArg Std.Sat.Literal.negate heq
            exact hwatch.1 (by simpa using this)
          exact hwc_inv.1 hf (by simp [hne, hnq])
        · intro hf hnq
          have hne : wc.w₂.negate ≠ f.negate := fun heq => by
            have := congrArg Std.Sat.Literal.negate heq
            exact hwatch.2 (by simpa using this)
          exact hwc_inv.2 hf (by simp [hne, hnq])
      have hrec := ih trail queue (wc :: acc) htrail hpref
        (fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hwc_mem) (hacc_mem w))
        hrest_mem'
        (fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hwc_inv') (hacc_inv w))
        hrest_inv' hunits
      cases hres : scanWatchesAux count k f trail queue (wc :: acc) rest with
      | event ev => simpa [hres] using hrec
      | ok st' =>
        simp only [hres] at hrec ⊢
        exact ⟨hrec.1, hrec.2.1, hrec.2.2.1,
          fun C hC => hrec.2.2.2.1 C (hcover_step wc rfl C hC),
          hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2⟩

private theorem propagateQueue_spec {n : ℕ} {S : ClauseSet (Fin n)} {count k fuel : ℕ}
    {st : PropState n} (hinv : StateInv S count k st)
    (hfuel : 2 * (n - st.trail.length) + st.queue.length ≤ fuel) :
    match propagateQueue count k fuel st with
    | .event ev => EventSound S count ev
    | .ok st' => StateInv S count k st' ∧ st'.queue = [] := by
  induction fuel generalizing st with
  | zero =>
    unfold propagateQueue
    have hq : st.queue = [] := by
      have : st.queue.length = 0 := by omega
      exact List.eq_nil_of_length_eq_zero this
    exact ⟨hinv, hq⟩
  | succ fuel ih =>
    unfold propagateQueue
    cases hq : st.queue with
    | nil => exact ⟨hinv, hq⟩
    | cons p qrest =>
      have hrest_inv : ∀ wc ∈ st.watches,
          ClauseWatchInv count st.trail (p.negate.negate :: qrest) wc := by
        intro wc hwc
        simpa [hq] using hinv.watch_inv wc hwc
      have hscan := scanWatchesAux_spec p.negate st.trail qrest [] st.watches
        hinv.trail_inv hinv.prefix_assigned (by simp) hinv.clauses_mem (by simp) hrest_inv
        hinv.units_sat
      cases hs : scanWatchesAux count k p.negate st.trail qrest [] st.watches with
      | event ev => simpa [hs] using hscan
      | ok st' =>
        simp only [hs] at hscan ⊢
        obtain ⟨htrail', hpref', hmem', hcover', hwatch', hunits', m, hm1, hm2⟩ := hscan
        have hinv' : StateInv S count k st' := by
          refine ⟨htrail', hpref', hmem', ?_, hunits', hwatch'⟩
          intro C hC hcard
          exact hcover' C (by simpa using hinv.clauses_cover C hC hcard)
        have hlen_le : st'.trail.length ≤ n := htrail'.length_le
        have hlen_st : st.trail.length ≤ n := hinv.trail_inv.length_le
        have hfuel' : 2 * (n - st'.trail.length) + st'.queue.length ≤ fuel := by
          simp only [hq, List.length_cons] at hfuel
          omega
        exact ih hinv' hfuel'

private theorem processInitialUnits_spec {n : ℕ} {S : ClauseSet (Fin n)} {count : ℕ}
    (watches : List (WatchedClause n)) (trail : List (TrailEntry n))
    (queue : List (Literal (Fin n))) (done rest : List (Finset (Literal (Fin n))))
    (htrail : TrailInv S count 0 trail)
    (hmem : ∀ wc ∈ watches, wc.clause ∈ S)
    (hcover : ∀ C ∈ S, 2 ≤ C.card → ∃ wc ∈ watches, wc.clause = C)
    (hrest_sub : ∀ C ∈ rest, C ∈ S)
    (hwatch : ∀ wc ∈ watches, ClauseWatchInv count trail queue wc)
    (hdone : ∀ C ∈ done, ∀ u, C = {u} → LitTrueUnder (trailAssign n count trail) u)
    (hqlen : queue.length = trail.length) :
    match processInitialUnits count watches trail queue rest with
    | .event ev => EventSound S count ev
    | .ok st' =>
        TrailInv S count 0 st'.trail ∧
        (∀ wc ∈ st'.watches, wc.clause ∈ S) ∧
        (∀ C ∈ S, 2 ≤ C.card → ∃ wc ∈ st'.watches, wc.clause = C) ∧
        (∀ wc ∈ st'.watches, ClauseWatchInv count st'.trail st'.queue wc) ∧
        (∀ C ∈ done ++ rest, ∀ u, C = {u} → LitTrueUnder (trailAssign n count st'.trail) u) ∧
        st'.queue.length = st'.trail.length := by
  induction rest generalizing trail queue done with
  | nil =>
    unfold processInitialUnits
    exact ⟨htrail, hmem, hcover, hwatch, by simpa using hdone, hqlen⟩
  | cons C rest ih =>
    unfold processInitialUnits
    have hCS : C ∈ S := hrest_sub C List.mem_cons_self
    have hrest_sub' : ∀ D ∈ rest, D ∈ S := fun D hD => hrest_sub D (List.mem_cons_of_mem _ hD)
    cases hl : clauseLits C with
    | cons u tail =>
      cases tail with
      | nil =>
        dsimp only
        have hC_eq : C = {u} := by
          ext l
          rw [← mem_clauseLits, hl]
          simp
        split_ifs with hrel
        · refine ⟨hrel, Derives.mem hCS, u.1, rfl, ?_⟩
          refine ⟨hC_eq ▸ Finset.mem_singleton_self u,
            litUnassignedUnder_prefixAssign_iff.mpr le_rfl, ?_⟩
          intro l hl'
          rw [hC_eq, Finset.erase_singleton] at hl'
          exact absurd hl' (Finset.notMem_empty l)
        · have hagree : u.2 = counterAssign n count u.1 :=
            notMem_flc_iff_eq_counterAssign.mp hrel
          cases htu : trailAssign n count trail u.1 with
          | none =>
            dsimp only
            have hunit : IsUnitUnder (trailAssign n count trail) C u := by
              refine ⟨hC_eq ▸ Finset.mem_singleton_self u, htu, ?_⟩
              intro l hl'
              rw [hC_eq, Finset.erase_singleton] at hl'
              exact absurd hl' (Finset.notMem_empty l)
            have htrail' : TrailInv S count 0 (.propagated u C :: trail) :=
              .propagated hagree (Derives.mem hCS) hunit htrail
            have hwatch' : ∀ wc ∈ watches,
                ClauseWatchInv count (.propagated u C :: trail) (queue ++ [u]) wc :=
              fun wc hwc => clauseWatchInv_push_entry (e := .propagated u C) htu (hwatch wc hwc)
            have hdone' : ∀ D ∈ C :: done, ∀ v, D = {v} →
                LitTrueUnder (trailAssign n count (.propagated u C :: trail)) v := by
              intro D hD v hv
              rcases List.mem_cons.mp hD with rfl | hDd
              · have huv : v = u := Finset.singleton_injective (hv.symm.trans hC_eq)
                subst huv
                exact litTrueUnder_trailAssign_head n count (.propagated v _) trail
              · exact litTrueUnder_cons_of_unassigned (e := .propagated u C) htu (hdone D hDd v hv)
            have hqlen' : (queue ++ [u]).length = (.propagated u C :: trail).length := by
              simp [hqlen]
            have hrec := ih (.propagated u C :: trail) (queue ++ [u]) (C :: done)
              htrail' hrest_sub' hwatch' hdone' hqlen'
            cases hres : processInitialUnits count watches (.propagated u C :: trail)
                (queue ++ [u]) rest with
            | event ev => simpa [hres] using hrec
            | ok st' =>
              simp only [hres] at hrec ⊢
              refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_, hrec.2.2.2.2.2⟩
              intro D hD v hv
              have hD' : D ∈ (C :: done) ++ rest := by
                simp only [List.mem_append, List.mem_cons] at hD ⊢
                tauto
              exact hrec.2.2.2.2.1 D hD' v hv
          | some b =>
            dsimp only
            have hb_eq : b = u.2 := (htrail.assign_eq_counterAssign htu).trans hagree.symm
            have hu_true : LitTrueUnder (trailAssign n count trail) u :=
              litTrueUnder_iff.mpr (hb_eq ▸ htu)
            have hdone' : ∀ D ∈ C :: done, ∀ v, D = {v} →
                LitTrueUnder (trailAssign n count trail) v := by
              intro D hD v hv
              rcases List.mem_cons.mp hD with rfl | hDd
              · have huv : v = u := Finset.singleton_injective (hv.symm.trans hC_eq)
                exact huv ▸ hu_true
              · exact hdone D hDd v hv
            have hrec := ih trail queue (C :: done) htrail hrest_sub' hwatch hdone' hqlen
            cases hres : processInitialUnits count watches trail queue rest with
            | event ev => simpa [hres] using hrec
            | ok st' =>
              simp only [hres] at hrec ⊢
              refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_, hrec.2.2.2.2.2⟩
              intro D hD v hv
              have hD' : D ∈ (C :: done) ++ rest := by
                simp only [List.mem_append, List.mem_cons] at hD ⊢
                tauto
              exact hrec.2.2.2.2.1 D hD' v hv
      | cons w₂ restL =>
        dsimp only
        have hC_ne : ∀ v, C ≠ {v} := by
          intro v hv
          have hlen := length_clauseLits C
          rw [hl, hv, Finset.card_singleton] at hlen
          simp at hlen
        have hdone' : ∀ D ∈ C :: done, ∀ v, D = {v} →
            LitTrueUnder (trailAssign n count trail) v := by
          intro D hD v hv
          rcases List.mem_cons.mp hD with rfl | hDd
          · exact absurd hv (hC_ne v)
          · exact hdone D hDd v hv
        have hrec := ih trail queue (C :: done) htrail hrest_sub' hwatch hdone' hqlen
        cases hres : processInitialUnits count watches trail queue rest with
        | event ev => simpa [hres] using hrec
        | ok st' =>
          simp only [hres] at hrec ⊢
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_, hrec.2.2.2.2.2⟩
          intro D hD v hv
          have hD' : D ∈ (C :: done) ++ rest := by
            simp only [List.mem_append, List.mem_cons] at hD ⊢
            tauto
          exact hrec.2.2.2.2.1 D hD' v hv
    | nil =>
      dsimp only
      have hC_ne : ∀ v, C ≠ {v} := by
        intro v hv
        have hlen := length_clauseLits C
        rw [hl, hv, Finset.card_singleton] at hlen
        simp at hlen
      have hdone' : ∀ D ∈ C :: done, ∀ v, D = {v} →
          LitTrueUnder (trailAssign n count trail) v := by
        intro D hD v hv
        rcases List.mem_cons.mp hD with rfl | hDd
        · exact absurd hv (hC_ne v)
        · exact hdone D hDd v hv
      have hrec := ih trail queue (C :: done) htrail hrest_sub' hwatch hdone' hqlen
      cases hres : processInitialUnits count watches trail queue rest with
      | event ev => simpa [hres] using hrec
      | ok st' =>
        simp only [hres] at hrec ⊢
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_, hrec.2.2.2.2.2⟩
        intro D hD v hv
        have hD' : D ∈ (C :: done) ++ rest := by
          simp only [List.mem_append, List.mem_cons] at hD ⊢
          tauto
        exact hrec.2.2.2.2.1 D hD' v hv

private theorem finished_spec_of_stateInv {n count : ℕ} {S : ClauseSet (Fin n)}
    {st : PropState n} (hempty : ∅ ∉ S) (hinv : StateInv S count n st)
    (hq : st.queue = []) :
    ∀ E ∈ S, ∀ i : Fin n, ∀ u ∈ flc n count,
      ¬ IsUnitUnder (prefixAssign n count i.val) E u := by
  have htotal : ∀ j : Fin n, trailAssign n count st.trail j = some (counterAssign n count j) := by
    intro j
    have hne := hinv.prefix_assigned j j.isLt
    cases h : trailAssign n count st.trail j with
    | none => exact absurd h hne
    | some b => rw [hinv.trail_inv.assign_eq_counterAssign h]
  intro E hES i u hu hunit
  have hE_all_false : ∀ l ∈ E, LitFalseUnder (trailAssign n count st.trail) l := by
    intro l hlE
    have hl_flc : l ∈ flc n count := by
      by_cases hlu : l = u
      · exact hlu ▸ hu
      · exact (litFalseUnder_prefixAssign_iff.mp
          (hunit.rest_false l (Finset.mem_erase.mpr ⟨hlu, hlE⟩))).2
    rw [litFalseUnder_iff, htotal l.1, counterAssign_eq_not_counterBit, Option.some.injEq]
    have hbit := mem_flc_iff.mp hl_flc
    rw [hbit]
  by_cases hcard : 2 ≤ E.card
  · obtain ⟨wc, hwc, hcl⟩ := hinv.clauses_cover E hES hcard
    have hw_inv := hinv.watch_inv wc hwc
    have hf1 : LitFalseUnder (trailAssign n count st.trail) wc.w₁ :=
      hE_all_false wc.w₁ (hcl ▸ wc.w₁_mem)
    obtain ⟨l, hl, hlt⟩ := hw_inv.1 hf1 (by simp [hq])
    exact not_litFalseUnder_of_litTrueUnder hlt (hE_all_false l (hcl ▸ hl))
  · have hEne : E.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      exact hempty (h0 ▸ hES)
    have hcard1 : E.card = 1 := by
      have hpos : 0 < E.card := Finset.Nonempty.card_pos hEne
      omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
    have hvt := hinv.units_sat E hES v hv
    exact not_litFalseUnder_of_litTrueUnder hvt (hE_all_false v (hv ▸ Finset.mem_singleton_self v))

private theorem prefixLoop_spec {n count : ℕ} {S : ClauseSet (Fin n)} (hempty : ∅ ∉ S)
    (k : ℕ) (hk : k ≤ n) (st : PropState n)
    (hinv : StateInv S count k st) (hq : st.queue = []) :
    match prefixLoop count k st with
    | .finished =>
        ∀ E ∈ S, ∀ i : Fin n, ∀ u ∈ flc n count,
          ¬ IsUnitUnder (prefixAssign n count i.val) E u
    | ev => EventSound S count ev := by
  rw [prefixLoop]
  split_ifs with hlt
  · dsimp only
    let i : Fin n := ⟨k, hlt⟩
    cases hi : trailAssign n count st.trail i with
    | none =>
      dsimp only
      let lit : Literal (Fin n) := (i, counterAssign n count i)
      have htrail' : TrailInv S count (k + 1) (.decision i :: st.trail) :=
        .decision (by simp [i]) hi (hinv.trail_inv.mono_level (Nat.le_succ k))
      have hpref' : ∀ j : Fin n, j.val < k + 1 →
          trailAssign n count (.decision i :: st.trail) j ≠ none := by
        intro j hj
        rw [trailAssign_cons, TrailEntry.lit_decision]
        split_ifs with hji
        · simp
        · have hjlt : j.val < k := by
            have : j.val ≠ k := fun h => hji (Fin.ext h)
            omega
          exact hinv.prefix_assigned j hjlt
      have hwatch' : ∀ wc ∈ st.watches,
          ClauseWatchInv count (.decision i :: st.trail) [lit] wc := by
        intro wc hwc
        have hpush := clauseWatchInv_push_entry (e := .decision i) hi (hinv.watch_inv wc hwc)
        simpa [hq, TrailEntry.lit_decision, lit] using hpush
      have hunits' : ∀ C ∈ S, ∀ u, C = {u} →
          LitTrueUnder (trailAssign n count (.decision i :: st.trail)) u :=
        fun C hC u hu => litTrueUnder_cons_of_unassigned (e := .decision i) hi
          (hinv.units_sat C hC u hu)
      have hinv' : StateInv S count (k + 1) ⟨.decision i :: st.trail, st.watches, [lit]⟩ :=
        ⟨htrail', hpref', hinv.clauses_mem, hinv.clauses_cover, hunits', hwatch'⟩
      have hfuel : 2 * (n - (.decision i :: st.trail).length) + ([lit] : List _).length ≤
          2 * n + 1 := by
        simp only [List.length_cons, List.length_nil]
        omega
      have hprop := propagateQueue_spec hinv' hfuel
      cases hp : propagateQueue count (k + 1) (2 * n + 1)
          ⟨.decision i :: st.trail, st.watches, [lit]⟩ with
      | event ev =>
        simp only [hp] at hprop ⊢
        cases ev with
        | finished => exact False.elim hprop
        | relevantUnit _ _ => exact hprop
        | conflict _ => exact hprop
        | earlyConflict _ _ _ => exact hprop
      | ok st' =>
        simp only [hp] at hprop ⊢
        exact prefixLoop_spec hempty (k + 1) hlt st' hprop.1 hprop.2
    | some _ =>
      dsimp only
      have hpref' : ∀ j : Fin n, j.val < k + 1 → trailAssign n count st.trail j ≠ none := by
        intro j hj
        by_cases hjk : j.val < k
        · exact hinv.prefix_assigned j hjk
        · have hjeq : j = i := Fin.ext (by simp [i]; omega)
          rw [hjeq, hi]
          simp
      have hinv' : StateInv S count (k + 1) st :=
        ⟨hinv.trail_inv.mono_level (Nat.le_succ k), hpref', hinv.clauses_mem,
          hinv.clauses_cover, hinv.units_sat, hinv.watch_inv⟩
      exact prefixLoop_spec hempty (k + 1) hlt st hinv' hq
  · have hkn : k = n := by omega
    rw [hkn] at hinv
    exact finished_spec_of_stateInv hempty hinv hq
termination_by n - k

/-- Soundness and completeness of `wlPropagateList`: the concrete two-watched-literal prefix
propagator satisfies `ValidPrefixPropagator cs.toFinset (wlPropagateList cs)`. -/
theorem validPrefixPropagator_wlPropagateList {n : ℕ} (cs : List (Finset (Literal (Fin n)))) :
    ValidPrefixPropagator cs.toFinset (wlPropagateList cs) := by
  have hmain : ∀ count < 2 ^ n,
      match wlPropagateList cs count with
      | .finished =>
          ∅ ∉ cs.toFinset ∧ ∀ E ∈ cs.toFinset, ∀ i : Fin n, ∀ u ∈ flc n count,
            ¬ IsUnitUnder (prefixAssign n count i.val) E u
      | ev => EventSound cs.toFinset count ev := by
    intro count _
    unfold wlPropagateList
    split_ifs with hempty
    · exact ⟨Derives.mem (List.mem_toFinset.mpr hempty), Finset.empty_subset _⟩
    · have hemptyS : ∅ ∉ cs.toFinset := by
        simpa [List.mem_toFinset] using hempty
      have hinit_mem : ∀ wc ∈ initWatches cs, wc.clause ∈ cs.toFinset := fun wc hwc =>
        List.mem_toFinset.mpr (mem_of_mem_initWatches hwc)
      have hinit_cover : ∀ C ∈ cs.toFinset, 2 ≤ C.card →
          ∃ wc ∈ initWatches cs, wc.clause = C := fun C hC hcard =>
        exists_mem_initWatches_of_card_ge_two (List.mem_toFinset.mp hC) hcard
      have hinit_watch : ∀ wc ∈ initWatches cs, ClauseWatchInv count [] [] wc := fun wc _ =>
        ⟨fun hf _ => absurd hf (not_litFalseUnder_empty wc.w₁),
         fun hf _ => absurd hf (not_litFalseUnder_empty wc.w₂)⟩
      have hu := processInitialUnits_spec (S := cs.toFinset) (initWatches cs) [] [] [] cs
        .nil hinit_mem hinit_cover (fun C hC => List.mem_toFinset.mpr hC) hinit_watch
        (by simp) rfl
      cases hpu : processInitialUnits count (initWatches cs) [] [] cs with
      | event ev =>
        simp only [hpu] at hu ⊢
        cases ev with
        | finished => exact False.elim hu
        | relevantUnit _ _ => exact hu
        | conflict _ => exact hu
        | earlyConflict _ _ _ => exact hu
      | ok st₀ =>
        simp only [hpu] at hu ⊢
        obtain ⟨htrail₀, hmem₀, hcover₀, hwatch₀, hunits₀, hqlen₀⟩ := hu
        have hinv₀ : StateInv cs.toFinset count 0 st₀ :=
          ⟨htrail₀, fun j hj => absurd hj (Nat.not_lt_zero _), hmem₀, hcover₀,
            fun C hC u hu => hunits₀ C (by simpa [List.mem_toFinset] using hC) u hu, hwatch₀⟩
        have hfuel₀ : 2 * (n - st₀.trail.length) + st₀.queue.length ≤ 2 * n + 1 := by
          have := htrail₀.length_le
          omega
        have hp₀ := propagateQueue_spec hinv₀ hfuel₀
        cases hq₀ : propagateQueue count 0 (2 * n + 1) st₀ with
        | event ev =>
          simp only [hq₀] at hp₀ ⊢
          cases ev with
          | finished => exact False.elim hp₀
          | relevantUnit _ _ => exact hp₀
          | conflict _ => exact hp₀
          | earlyConflict _ _ _ => exact hp₀
        | ok st₁ =>
          simp only [hq₀] at hp₀ ⊢
          have hpl := prefixLoop_spec hemptyS 0 (Nat.zero_le n) st₁ hp₀.1 hp₀.2
          cases hres : prefixLoop count 0 st₁ with
          | finished =>
            simp only [hres] at hpl ⊢
            exact ⟨hemptyS, hpl⟩
          | relevantUnit _ _ => simpa [hres] using hpl
          | conflict _ => simpa [hres] using hpl
          | earlyConflict _ _ _ => simpa [hres] using hpl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro count hlt u D hev
    have hm := hmain count hlt
    rw [hev] at hm
    exact hm
  · intro count hlt D hev
    have hm := hmain count hlt
    rw [hev] at hm
    exact hm
  · intro count hlt i P N hev
    have hm := hmain count hlt
    rw [hev] at hm
    exact hm
  · intro count hlt hev
    have hm := hmain count hlt
    rw [hev] at hm
    exact hm

/-- The concrete watched-literal prefix propagator `wlPropagate S` satisfies
`ValidPrefixPropagator S (wlPropagate S)` for every `ClauseSet (Fin n)`. -/
theorem validPrefixPropagator_wlPropagate {n : ℕ} (S : ClauseSet (Fin n)) :
    ValidPrefixPropagator S (wlPropagate S) := by
  have heq : S.toList.toFinset = S := by
    ext C
    simp
  have h := validPrefixPropagator_wlPropagateList S.toList
  rw [heq] at h
  exact h

/-- Concrete soundness and completeness of the executable CSFLOC-WL solver `csflocWLSolveList`. -/
theorem csflocWLSolveList_sound_and_complete {n : ℕ} (cs : List (Finset (Literal (Fin n)))) :
    ((∃ α, csflocWLSolveList cs = some α) ↔ ClauseSet.Satisfiable cs.toFinset) ∧
      (∀ α, csflocWLSolveList cs = some α → ClauseSet.Sat cs.toFinset α) ∧
      (csflocWLSolveList cs = none ↔ ¬ ClauseSet.Satisfiable cs.toFinset) :=
  csflocWL_sound_and_complete (validPrefixPropagator_wlPropagateList cs)

/-- Concrete soundness and completeness of `csflocWLSolve` on any `ClauseSet (Fin n)`. -/
theorem csflocWLSolve_sound_and_complete {n : ℕ} (S : ClauseSet (Fin n)) :
    ((∃ α, csflocWLSolve S = some α) ↔ S.Satisfiable) ∧
      (∀ α, csflocWLSolve S = some α → S.Sat α) ∧
      (csflocWLSolve S = none ↔ ¬ S.Satisfiable) :=
  csflocWL_sound_and_complete (validPrefixPropagator_wlPropagate S)

/-- Bridge to upstream `Cslib.Logic.PL.CNF.Satisfiable`: `csflocWLSolve` decides satisfiability of
any list-based CNF formula `φ : CNF (Fin n)`. -/
theorem csflocWLSolve_cnf_satisfiable_iff {n : ℕ} (φ : CNF (Fin n)) :
    (∃ α, csflocWLSolve φ.toClauseSet = some α) ↔ φ.Satisfiable := by
  rw [(csflocWLSolve_sound_and_complete φ.toClauseSet).1, CNF.satisfiable_toClauseSet_iff]

end ConcretePropagator

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section IntendedDomainWitnesses

/-- Concrete 4-variable early-conflict witness for Theorem 1 (`thm:early-conflict-detection`) and
Corollary 2 (`cor:early-jump`): at counter $b = 2 = (0010)_2$, the opposite prefix-valid causes
$P = \{\bar{x}_0, x_3\}$ and $N = \{\bar{x}_0, \bar{x}_3\}$ at level $i = 3$ resolve to
$D = \{\bar{x}_0\}$ with $\mathsf{last}(D) = 0 < 2 = \mathsf{lastpos}(\mathsf{FLC}(2)) < 3$,
yielding a strictly larger jump increment $6 > 2$ than the ordinary CSFLOC start level. -/
theorem early_conflict_witness :
    let P : Finset (Literal (Fin 4)) := {(0, false), (3, true)}
    let N : Finset (Literal (Fin 4)) := {(0, false), (3, false)}
    let S : ClauseSet (Fin 4) := {P, N, {(0, true), (1, false), (2, true)}}
    OppositePrefixValid S 2 3 P N ∧
      (∃ hD : (resolvent N P 3).Nonempty,
        lastVar (resolvent N P 3) hD = 0 ∧
        lastVar (resolvent N P 3) hD < lastPos (by decide) (flc 4 2) ∧
        blockSize 4 (lastPos (by decide) (flc 4 2)) <
          jumpIncrement 4 2 (lastVar (resolvent N P 3) hD)) := by
  intro P N S
  have hP : IsPrefixValid S 2 3 P (3, true) := by
    refine ⟨entails_of_mem (by simp [S]), rfl, by simp [P], by decide, ?_, ?_⟩
    · intro l hl
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> decide
    · intro l hl
      have : l = (0, false) := by
        simp only [P, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl.2 with rfl | rfl
        · rfl
        · exact absurd rfl hl.1
      subst this
      decide
  have hN : IsPrefixValid S 2 3 N (3, false) := by
    refine ⟨entails_of_mem (by simp [S]), rfl, by simp [N], by decide, ?_, ?_⟩
    · intro l hl
      simp only [N, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> decide
    · intro l hl
      have : l = (0, false) := by
        simp only [N, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl.2 with rfl | rfl
        · rfl
        · exact absurd rfl hl.1
      subst this
      decide
  refine ⟨⟨hP, hN⟩, ?_⟩
  have hres : resolvent N P 3 = {(0, false)} := by decide
  have hD : (resolvent N P 3).Nonempty := hres ▸ Finset.singleton_nonempty _
  have h0 : lastVar (resolvent N P 3) hD = 0 := by
    refine lastVar_eq_of_mem_of_le hD (l := (0, false))
      (hres ▸ Finset.mem_singleton_self _) rfl ?_
    intro l hl
    rw [hres, Finset.mem_singleton] at hl
    subst hl
    exact le_rfl
  refine ⟨hD, h0, ?_, ?_⟩
  · rw [h0]
    decide
  · rw [h0]
    exact early_jump_strict_increment_of_zero_bit (by decide) (j := 0) (m := 1)
      (by decide) (by decide) (by decide)

/-- Non-degenerate 3-variable satisfiable witness jointly verifying Algorithm 1 (`csfloc`) and
Algorithm 2 (`csflocWLSolveList`). -/
theorem sat_solver_witness :
    let cs : List (Finset (Literal (Fin 3))) :=
      [{(0, true), (1, false)}, {(1, true), (2, false)}, {(0, false), (2, true)}]
    ClauseSet.Satisfiable cs.toFinset ∧
      (∃ α, csfloc (by decide) cs.toFinset = some α ∧ ClauseSet.Sat cs.toFinset α) ∧
      (∃ α, csflocWLSolveList cs = some α ∧ ClauseSet.Sat cs.toFinset α) := by
  intro cs
  have hsat : ClauseSet.Satisfiable cs.toFinset := by
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    simp only [cs, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl
    · exact ⟨(0, true), by simp, rfl⟩
    · exact ⟨(1, true), by simp, rfl⟩
    · exact ⟨(2, true), by simp, rfl⟩
  have hne : ∀ D ∈ cs.toFinset, D.Nonempty := by
    intro D hD
    simp only [cs, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl | rfl <;> exact ⟨_, Finset.mem_insert_self _ _⟩
  obtain ⟨α₁, hα₁⟩ := (csfloc_complete (by decide) hne).mpr hsat
  obtain ⟨α₂, hα₂⟩ := (csflocWLSolveList_sound_and_complete cs).1.mpr hsat
  exact ⟨hsat, ⟨α₁, hα₁, csfloc_sound (by decide) hne hα₁⟩,
    ⟨α₂, hα₂, (csflocWLSolveList_sound_and_complete cs).2.1 α₂ hα₂⟩⟩

/-- Non-degenerate 3-variable unsatisfiable witness jointly verifying Corollary 1, Algorithm 1
(`csfloc`), and Algorithm 2 (`csflocWLSolveList`). -/
theorem unsat_solver_witness :
    let cs : List (Finset (Literal (Fin 3))) :=
      [{(0, false), (1, false)}, {(0, false), (1, true)},
       {(0, true), (2, false)}, {(0, true), (2, true)}]
    ¬ ClauseSet.Satisfiable cs.toFinset ∧
      csfloc (by decide) cs.toFinset = none ∧
      csflocWLSolveList cs = none := by
  intro cs
  have hunsat : ¬ ClauseSet.Satisfiable cs.toFinset := by
    rintro ⟨α, hα⟩
    cases h0 : α 0
    · cases h2 : α 2
      · obtain ⟨l, hl, hval⟩ := hα {(0, true), (2, true)} (by simp [cs])
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> simp_all
      · obtain ⟨l, hl, hval⟩ := hα {(0, true), (2, false)} (by simp [cs])
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> simp_all
    · cases h1 : α 1
      · obtain ⟨l, hl, hval⟩ := hα {(0, false), (1, true)} (by simp [cs])
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> simp_all
      · obtain ⟨l, hl, hval⟩ := hα {(0, false), (1, false)} (by simp [cs])
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> simp_all
  have hne : ∀ D ∈ cs.toFinset, D.Nonempty := by
    intro D hD
    simp only [cs, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl | rfl | rfl <;> exact ⟨_, Finset.mem_insert_self _ _⟩
  exact ⟨hunsat, (csfloc_unsat_iff (by decide) hne).mpr hunsat,
    (csflocWLSolveList_sound_and_complete cs).2.2.mpr hunsat⟩

end IntendedDomainWitnesses

end Papers.arxiv_2608_24255
